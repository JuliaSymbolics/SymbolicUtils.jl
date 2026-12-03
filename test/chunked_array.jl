using Test, SymbolicUtils
using SymbolicUtils.Code
using SymbolicUtils: Const, Sym, SymReal
using SparseArrays
using RuntimeGeneratedFunctions
using ChainRulesCore, Zygote
RuntimeGeneratedFunctions.init(@__MODULE__)

const NV = 12
xs = [Sym{SymReal}(Symbol(:chunk_x, i); type = Real) for i in 1:NV]
zero_lit(v) = Const{SymReal}(v)

# A banded NV x NV matrix with literal zeros elsewhere. Neighbouring entries share
# subexpressions so that `cse` introduces temporaries.
function banded(; zero_elem = zero_lit(0))
    M = Matrix{SymbolicUtils.BasicSymbolic{SymReal}}(undef, NV, NV)
    for j in 1:NV, i in 1:NV
        M[i, j] = abs(i - j) > 1 ? zero_elem :
            (xs[i] + xs[mod1(i + 1, NV)])^2 - 2 * xs[j] + 3
    end
    return M
end

# Numbers with nothing but a constructor and no `zero` or promotion rules.
struct RawNumber <: Real
    v::Int
    RawNumber(v, ::Val{:raw}) = new(v)
end

# Promotion that is not associative: `Source + Int -> First`, `First + Int -> Final`.
struct SourceAmount <: Real
    v::Int
end
struct FirstAmount <: Real
    v::Int
end
struct FinalAmount <: Real
    v::Int
end
FirstAmount(x::SourceAmount) = FirstAmount(x.v)
FinalAmount(x::SourceAmount) = FinalAmount(x.v)
Base.promote_rule(::Type{SourceAmount}, ::Type{Int}) = FirstAmount
Base.promote_rule(::Type{FirstAmount}, ::Type{Int}) = FinalAmount
Base.promote_rule(::Type{FinalAmount}, ::Type{Int}) = FinalAmount

# Arrays with their own axes starting at `F`, so that no package is needed for offset or
# custom axes.
struct AxisFrom{F} <: AbstractUnitRange{Int}
    n::Int
end
Base.first(::AxisFrom{F}) where {F} = F
Base.last(r::AxisFrom{F}) where {F} = F + r.n - 1
Base.axes(r::AxisFrom) = (r,)
Base.getindex(::AxisFrom, i::Int) = i
struct AxesFrom{F, T, N} <: AbstractArray{T, N}
    data::Array{T, N}
end
AxesFrom{F}(data::Array{T, N}) where {F, T, N} = AxesFrom{F, T, N}(data)
Base.size(a::AxesFrom) = size(a.data)
Base.axes(a::AxesFrom{F}) where {F} = map(AxisFrom{F}, size(a.data))
Base.getindex(a::AxesFrom{F, T, N}, i::Vararg{Int, N}) where {F, T, N} = a.data[(i .+ (1 - F))...]
Base.setindex!(a::AxesFrom{F, T, N}, v, i::Vararg{Int, N}) where {F, T, N} = a.data[(i .+ (1 - F))...] = v
function Base.similar(::Type{<:Array{T}}, ax::Tuple{AxisFrom{F}, Vararg{AxisFrom{F}}}) where {T, F}
    return AxesFrom{F}(Array{T}(undef, map(r -> r.n, ax)))
end
# For a comprehension whose element type widens.
Base.similar(a::AxesFrom, ::Type{T}) where {T} = similar(Array{T}, axes(a))

# A package's number type with `create_array` methods for its own array targets.
struct ReviewNumber <: Real
    v::Float64
end
const REVIEW_CALLS = Ref(0)
function Code.create_array(::Type{Vector{ReviewNumber}}, ::Nothing, ::Val{1}, ::Val{(64,)}, elems...)
    REVIEW_CALLS[] += 1
    return ReviewNumber[ReviewNumber(e) for e in elems]
end
function Code.create_array(::Type{<:Matrix{ReviewNumber}}, ::Nothing, ::Val{2}, ::Val{dims}, elems...) where {dims}
    REVIEW_CALLS[] += 1
    return reshape(ReviewNumber[ReviewNumber(e) for e in elems], dims)
end

# A package's number type whose `create_array` methods are defined only after code generation.
struct LateNumber <: Real
    v::Float64
end
const LATE_CALLS = Ref(0)

# A lazy vector that counts the reads of each element.
struct CountedVector <: AbstractVector{Int}
    reads::Vector{Int}
end
Base.size(a::CountedVector) = size(a.reads)
Base.getindex(a::CountedVector, i::Int) = (a.reads[i] += 1; i)

# A lazy vector that returns the same object from every read, holding the index last read.
struct SharedElement
    index::Base.RefValue{Int}
end
struct SharedVector <: AbstractVector{SharedElement}
    element::SharedElement
    n::Int
end
Base.size(a::SharedVector) = (a.n,)
Base.getindex(a::SharedVector, i::Int) = (a.element.index[] = i; a.element)
Code.toexpr(x::SharedElement, st) = x.index[]

# Code generated while a generated function is compiled, when the method table cannot be read.
@generated generated_fill(::Val{n}) where {n} = toexpr(MakeArray(fill(1, n), Array))

function compile(body, proto = nothing)
    args = Any[DestructuredArgs(xs, :arg; create_bindings = false)]
    proto === nothing || push!(args, :proto)
    return eval(toexpr(Func(args, [], body)))
end

# `similarto` given as a runtime value keeps the unchunked `create_array` call, which is the reference.
function reference(elems, proto; cse = false)
    body = MakeArray(elems, :proto)
    f = compile(cse ? Code.cse(body) : body, proto)
    return x -> f(x, proto)
end
chunked(elems, similarto; cse = false) = compile(cse ? Code.cse(MakeArray(elems, similarto)) : MakeArray(elems, similarto))

# The generated function of `elems` and its unchunked reference, with the first element
# supplied at run time.
function with_runtime_element(elems)
    p = Sym{SymReal}(:chunk_p; type = Real)
    elems = reshape([p; vec(elems)[2:end]], size(elems))
    f = eval(toexpr(Func([p], [], MakeArray(elems, Array))))
    ref = eval(toexpr(Func([p, :proto], [], MakeArray(elems, :proto))))
    return f, x -> ref(x, Array{Any}(undef, ntuple(_ -> 0, ndims(elems))))
end

same(a, b) = typeof(a) == typeof(b) && size(a) == size(b) && isequal(a, b)

# The most arguments of any call, not counting the `create_array` fallback of chunked code,
# which is the call with an inferred element type.
function max_call_args(ex)
    ex isa Expr || return 0
    fallback = ex.head === :call && ex.args[1] === Code.create_array && ex.args[3] in (nothing, :nothing)
    here = ex.head === :call && !fallback ? length(ex.args) : 0
    return max(here, maximum(max_call_args, ex.args; init = 0))
end
is_chunked(ex) = occursin(r"_(undef|filled)_array", string(ex))

inputs = (
    rand(NV), rand(Float32, NV), rand(1:5, NV), rand(ComplexF64, NV),
    Rational{Int}[i // 3 for i in 1:NV], big.(rand(NV)),
)

@testset "chunked MakeArray" begin
    @test Code.CHUNKED_ARRAY_MIN_ELEMS <= NV^2
    @testset "dense matrix, $(cse ? "cse" : "no cse")" for cse in (false, true)
        elems = banded()
        ref = reference(elems, Matrix{Float64}(undef, 0, 0); cse)
        f = chunked(elems, Array; cse)
        for x in inputs
            @test same(@invokelatest(f(x)), @invokelatest(ref(x)))
        end
    end

    @testset "sparse-style vector of non-zeros, $(cse ? "cse" : "no cse")" for cse in (false, true)
        elems = [(xs[mod1(i, NV)] + xs[mod1(i + 1, NV)])^2 + sin(xs[mod1(i + 2, NV)]) for i in 1:200]
        ref = reference(elems, Vector{Float64}(undef, 0); cse)
        f = chunked(elems, Vector{Float64}; cse)
        for x in inputs
            @test same(@invokelatest(f(x)), @invokelatest(ref(x)))
        end
    end

    @testset "inferred element type" begin
        f = chunked(banded(), Array)
        for x in inputs
            @test eval(:(@inferred $f($x))) isa Matrix
        end
    end

    @testset "the cse case has temporaries" begin
        body = Code.cse(MakeArray(banded(), Array))
        @test body isa Let && !isempty(body.pairs)
    end

    @testset "literal zeros" begin
        # A literal `0.0` widens the element type exactly as in the unchunked call.
        elems = banded(zero_elem = zero_lit(0.0))
        ref = reference(elems, Matrix{Float64}(undef, 0, 0))
        f = chunked(elems, Array)
        for x in inputs
            @test same(@invokelatest(f(x)), @invokelatest(ref(x)))
        end
        @test eltype(@invokelatest(f(inputs[3]))) == Float64

        # `-0.0` is not `isequal` to `0.0`, so it is kept with its sign.
        elems = banded()
        elems[1, 5] = zero_lit(-0.0)
        ref = reference(elems, Matrix{Float64}(undef, 0, 0))
        f = chunked(elems, Array)
        for x in inputs
            @test same(@invokelatest(f(x)), @invokelatest(ref(x)))
        end
        @test @invokelatest(f(inputs[1]))[1, 5] === -0.0
        @test @invokelatest(f(inputs[3]))[1, 5] === -0.0

        # An array of only literals.
        allzero = fill(zero_lit(0), NV, NV)
        fz = chunked(allzero, Array)
        @test same(@invokelatest(fz(inputs[1])), zeros(Int, NV, NV))
    end

    @testset "element type is promoted from all the elements" begin
        # A chunk holding only `-1` and `UInt(1)` would be a `Vector{UInt}` on its own.
        elems = Number[-1, UInt(1), fill(1, 61)..., 0.0]
        ref = reference(elems, Vector{Float64}(undef, 0))
        f = chunked(elems, Vector{Float64})
        @test same(@invokelatest(f(inputs[1])), @invokelatest(ref(inputs[1])))
        @test @invokelatest(f(inputs[1]))[1] === -1.0

        # Int and Float32 in one chunk, Float64 elsewhere: no intermediate rounding.
        big = typemax(Int) - 1
        elems = Number[big, 1.5f0, fill(1, 98)..., 2.5, fill(3, 61)...]
        ref = reference(elems, Vector{Float64}(undef, 0))
        f = chunked(elems, Vector{Float64})
        @test same(@invokelatest(f(inputs[1])), @invokelatest(ref(inputs[1])))
    end

    @testset "per-value state of literal zeros is kept" begin
        precise = zero_lit(BigFloat(0; precision = 80))
        elems = fill(precise, NV, NV)
        f = chunked(elems, Array)
        res = @invokelatest f(inputs[1])
        @test eltype(res) == BigFloat
        @test all(z -> precision(z) == 80, res)

        # Zeros that are filled in are not aliased when the element type is mutable.
        res = @invokelatest chunked(banded(), Array)(inputs[6])
        @test eltype(res) == BigFloat
        @test res[1, NV] !== res[2, NV]
    end

    @testset "user-defined numbers" begin
        raw = RawNumber(1, Val(:raw))
        for elems in (Number[fill(raw, 64)...], Number[0.0, fill(raw, 63)...])
            ref = reference(elems, Vector{Any}(undef, 0))
            f = chunked(elems, Vector{Any})
            res = @invokelatest f(inputs[1])
            @test same(res, @invokelatest(ref(inputs[1])))
            @test res[1] === elems[1]
        end
    end

    @testset "caller bindings named like the names used by the generated code" begin
        v = [Sym{SymReal}(n; type = Real) for n in (:undef, :__values, :__array_chunk_1)]
        body = MakeTuple([MakeArray(fill(sum(v), 64), Array), v...])
        f = eval(toexpr(Func(v, [], body)))
        res = @invokelatest f(1.0, 2.0, 3.0)
        @test res[1] == fill(6.0, 64)
        @test res[2:4] == (1.0, 2.0, 3.0)
    end

    @testset "a few literal zeros are emitted, not filled" begin
        elems = [xs[mod1(i, NV)] + i for i in 1:(NV^2)]
        elems[7] = zero_lit(0)
        ex = string(toexpr(MakeArray(elems, Array)))
        @test !occursin("_filled_array", ex)
        ref = reference(elems, Vector{Float64}(undef, 0))
        f = chunked(elems, Vector{Float64})
        for x in inputs
            @test same(@invokelatest(f(x)), @invokelatest(ref(x)))
        end
    end

    @testset "no local functions, so closure-free compilation works" begin
        function has_closure(ex)
            ex isa Expr || return false
            ex.head in (:function, :->) && return true
            return any(has_closure, ex.args)
        end
        ex = toexpr(Func([DestructuredArgs(xs, :arg; create_bindings = false)], [], MakeArray(banded(), Array)))
        @test !has_closure(toexpr(MakeArray(banded(), Array)))
        f = RuntimeGeneratedFunction(@__MODULE__, @__MODULE__, ex; opaque_closures = false)
        @test same(@invokelatest(f(inputs[1])), @invokelatest(chunked(banded(), Array)(inputs[1])))
    end

    @testset "an irrational literal keeps the single call" begin
        elems = Number[1, pi, fill(1.0f0, 62)...]
        @test !is_chunked(toexpr(MakeArray(elems, Array)))
        ref = reference(elems, Vector{Float64}(undef, 0))
        f = chunked(elems, Vector)
        @test same(@invokelatest(f(inputs[1])), @invokelatest(ref(inputs[1])))
    end

    @testset "an irrational supplied at run time, $dims" for dims in ((64,), (8, 8))
        elems = reshape([zero_lit(1); zero_lit(1); fill(zero_lit(1.0f0), 62)], dims)
        f, ref = with_runtime_element(elems)
        res = @invokelatest f(pi)
        @test same(res, @invokelatest(ref(pi)))
        # Julia 1.10 promotes from the right, later versions from the left.
        @test eltype(res) == (VERSION < v"1.11" ? Float32 : Float64)
        @test same(@invokelatest(f(2)), @invokelatest(ref(2)))
    end

    @testset "non-associative promotion and literal zeros, $dims" for dims in ((64,), (8, 8))
        f, ref = with_runtime_element(fill(zero_lit(0), dims))
        res = @invokelatest f(SourceAmount(7))
        @test same(res, @invokelatest(ref(SourceAmount(7))))
        @test eltype(res) == (VERSION < v"1.11" ? FirstAmount : FinalAmount)
        @test res[1].v == 7
    end

    @testset "promotion is associative over the chunked types" begin
        ints = [
            Bool, Int8, Int16, Int32, Int64, Int128, UInt8, UInt16, UInt32, UInt64,
            UInt128, BigInt,
        ]
        reals = Any[ints; Float16; Float32; Float64; BigFloat; [Rational{T} for T in ints]]
        types = Any[reals; [Complex{T} for T in reals]]
        @test Union{types...} == Code._FoldableNumber
        # Closed, associative and idempotent: any grouping gives the same element type.
        @test all(promote_type(a, b) in types for a in types, b in types)
        @test all(promote_type(a, a) === a for a in types)
        grouped(a, b, c) = promote_type(promote_type(a, b), c) === promote_type(a, promote_type(b, c))
        @test all(grouped(a, b, c) for a in types, b in types, c in types)
    end

    @testset "offset axes of the elements, $dims" for dims in ((64,), (8, 8))
        elems = AxesFrom{0}([zero_lit(i % 3) for i in reshape(1:64, dims)])
        f = chunked(elems, Array)
        res = @invokelatest f(inputs[1])
        @test same(res, reshape([i % 3 for i in 1:64], dims))
    end

    @testset "reverse mode, $dims" for dims in ((64,), (8, 8))
        x = Sym{SymReal}(:chunk_p; type = Real)
        f = eval(toexpr(Func([x], [], MakeArray(fill(x, dims), Array))))
        @test @invokelatest(Zygote.gradient(v -> sum(f(v)), 1.0)) == (64.0,)
    end

    @testset "reverse mode with literal zeros, $(cse ? "cse" : "no cse")" for cse in (false, true)
        # Small, because Zygote is slow to compile either construction.
        M = banded()[1:8, 1:8]
        for (elems, proto) in ((M, Matrix{Float64}(undef, 0, 0)), (vec(M), Vector{Float64}(undef, 0)))
            ref = reference(elems, proto; cse)
            f = chunked(elems, Array; cse)
            @test is_chunked(toexpr(MakeArray(elems, Array)))
            weights = reshape(1.0:length(elems), size(elems))
            y, back = @invokelatest Zygote.pullback(f, inputs[1])
            yref, backref = @invokelatest Zygote.pullback(ref, inputs[1])
            @test same(y, yref)
            @test isequal(@invokelatest(back(weights)), @invokelatest(backref(weights)))
        end
    end

    @testset "higher-order reverse mode, $dims" for dims in ((64,), (8, 8))
        # Linear elements, because Zygote is slow to compile second derivatives.
        x = Sym{SymReal}(:chunk_p; type = Real)
        # One of each way of filling the array, because each takes about a minute to compile.
        for coefs in (length(dims) == 1 ? (1:64,) : ([isodd(i) ? i : 0 for i in 1:64],))
            elems = reshape([c == 0 ? zero_lit(0) : c * x for c in coefs], dims)
            f = eval(toexpr(Func([x], [], MakeArray(elems, Array))))
            @test is_chunked(toexpr(MakeArray(elems, Array)))
            g(v) = sum(abs2, f(v))
            @test vec(@invokelatest(Zygote.jacobian(f, 0.7))[1]) == coefs
            @test @invokelatest(Zygote.hessian_reverse(g, 0.7)) == 2 * sum(abs2, coefs)
            @test @invokelatest(Zygote.hessian(v -> g(v[1]), [0.7])) == fill(2.0 * sum(abs2, coefs), 1, 1)
        end
    end

    @testset "rrule of the stores" begin
        arr = zeros(2, 2)
        y, back = rrule(Code._store_chunk, arr, [2, 3], 0, 5.0, 7)
        @test y === arr && y == [0.0 7.0; 5.0 0.0]
        dy = [1.0 3.0; 2.0 4.0]
        cotangents = @inferred back(dy)
        @test cotangents == (NoTangent(), dy, NoTangent(), NoTangent(), 2.0, 3.0)
        @test dy == [1.0 3.0; 2.0 4.0]

        # An output with no contribution to the derivative gives zero cotangents.
        @test back(ZeroTangent()) == (NoTangent(), ZeroTangent(), NoTangent(), NoTangent(), ZeroTangent(), ZeroTangent())
    end

    @testset "reverse mode over several stores, $name" for (name, banded) in (("dense", false), ("zeros", true))
        x = Sym{SymReal}(:chunk_p; type = Real)
        coefs = [banded && iseven(i) ? 0 : i for i in 1:96]
        elems = [c == 0 ? zero_lit(0) : c * x for c in coefs]
        f = eval(toexpr(Func([x], [], MakeArray(elems, Array))))
        weights = collect(96.0:-1:1)
        y, back = @invokelatest Zygote.pullback(f, 0.5)
        @test y == 0.5 .* coefs
        @test @invokelatest(back(weights)) == (sum(weights .* coefs),)
        # The pullback leaves the cotangent it is given unchanged, and can be called again.
        @test weights == 96:-1:1
        @test @invokelatest(back(weights)) == (sum(weights .* coefs),)
    end

    @testset "the limit on elements computed at run time" begin
        x = Sym{SymReal}(:chunk_p; type = Real)
        n = Code.CHUNKED_ARRAY_MAX_RUNTIME_ELEMS
        @test is_chunked(toexpr(MakeArray(fill(x, n), Array)))
        @test !is_chunked(toexpr(MakeArray(fill(x, n + 1), Array)))
        # Number literals do not count.
        @test is_chunked(toexpr(MakeArray([fill(x, n); fill(zero_lit(2), n)], Array)))
        @test is_chunked(toexpr(MakeArray(fill(zero_lit(2), 2n), Array)))
    end

    @testset "runtime generated function of a large array" begin
        vars = [Sym{SymReal}(Symbol(:chunk_v, i); type = Real) for i in 1:128]
        ex = toexpr(Func([DestructuredArgs(vars, :arg)], [], MakeArray(vars, Array)))
        f = RuntimeGeneratedFunction(@__MODULE__, @__MODULE__, ex)
        v = collect(1.0:128)
        @test same(@invokelatest(f(v)), v)
        allocations(g, x) = (g(x); @allocated g(x))
        @test @invokelatest(allocations(f, v)) <= @invokelatest(allocations(copy, v))
    end

    @testset "abstract component types keep the single call, $dims" for dims in ((64,), (8, 8))
        T = Union{Int8, Int16}
        for x in (Complex{T}(Int8(1), Int8(0)), Complex{T}(Int8(0), Int8(0)))
            elems = fill(x, dims)
            @test !is_chunked(toexpr(MakeArray(elems, Array)))
            f = chunked(elems, Array)
            @test same(@invokelatest(f(inputs[1])), elems)
        end
    end

    @testset "abstractly typed inputs" begin
        # Mostly zeros, because Zygote does not finish compiling 64 elements like these.
        inband(i, j) = abs(i - j) <= 1
        elems = [inband(i, j) ? xs[i] * xs[j] + xs[i] : zero_lit(0) for i in 1:8, j in 1:8]
        @test is_chunked(toexpr(MakeArray(elems, Array)))
        ref = reference(elems, Array{Any}(undef, 0, 0))
        f = chunked(elems, Array)
        v = Vector{Real}(collect(1.0:NV))
        expected = [inband(i, j) ? i * j + i : 0.0 for i in 1.0:8, j in 1.0:8]
        @test same(@invokelatest(f(v)), expected)
        @test same(@invokelatest(ref(v)), expected)

        allocations(g, x) = (g(x); @allocated g(x))
        @test @invokelatest(allocations(f, v)) <= @invokelatest(allocations(ref, v))

        weights = reshape(1.0:64, 8, 8)
        w(i, j) = i <= 8 && j <= 8 && inband(i, j) ? weights[i, j] : 0.0
        grad = [sum(w(k, j) * (j + 1) + w(j, k) * j for j in 1:8) for k in 1:NV]
        @test @invokelatest(Zygote.gradient(u -> sum(weights .* f(u)), v))[1] == grad
    end

    @testset "allocations of dense output, $n" for n in (64, 256, 1024)
        vars = [Sym{SymReal}(Symbol(:chunk_v, i); type = Real) for i in 1:n]
        body(similarto) = Func([DestructuredArgs(vars, :arg), :proto], [], MakeArray(vars, similarto))
        @test is_chunked(toexpr(body(Array))) == (n <= Code.CHUNKED_ARRAY_MAX_RUNTIME_ELEMS)
        f = eval(toexpr(body(Array)))
        ref = eval(toexpr(body(:proto)))
        proto = Float64[]
        allocations(g, x, p) = (g(x, p); @allocated g(x, p))
        mixed = Real[(1, 2.0f0, 3.0)[mod1(i, 3)] for i in 1:n]
        # `Float64`s, which take the chunked path, and values that take the single call, from
        # abstract and from concrete containers. Only the last element of `Real[...; 1]` is not
        # a `Float64`.
        for v in (
                Vector{Real}(collect(1.0:n)), mixed, Vector{Real}(fill(1.5f0, n)),
                Vector{Real}(collect(1:n)), Real[collect(1.0:(n - 1)); 1],
                collect(1.0:n), fill(1.5f0, n), collect(1:n),
            )
            @test same(@invokelatest(f(v, proto)), @invokelatest(ref(v, proto)))
            @test @invokelatest(allocations(f, v, proto)) <= @invokelatest(allocations(ref, v, proto))
        end
    end

    @testset "each element is read once, $n" for n in (63, 64)
        elems = CountedVector(zeros(Int, n))
        ex = toexpr(MakeArray(elems, Array))
        @test elems.reads == ones(Int, n)
        @test is_chunked(ex) == (n >= Code.CHUNKED_ARRAY_MIN_ELEMS)
        @test same(Core.eval(Module(), ex), collect(1:n))
    end

    @testset "each element is lowered before the next is read, $n" for n in (3, 64)
        ex = toexpr(MakeArray(SharedVector(SharedElement(Ref(0)), n), Array))
        @test same(Core.eval(Module(), ex), collect(1:n))
    end

    @testset "fresh array on every call" begin
        f = chunked(banded(), Array)
        x = inputs[1]
        a = @invokelatest f(x)
        expected = copy(a)
        fill!(a, 0.0)
        @test @invokelatest(f(x)) == expected
        @test @invokelatest(f(x)) !== @invokelatest(f(x))
    end

    @testset "no call with an argument per element" begin
        elems = banded()
        ex = toexpr(MakeArray(elems, Array))
        @test is_chunked(ex)
        @test max_call_args(ex) <= Code.ARRAY_CHUNK_SIZE + 8
        # Below the threshold, the call is unchanged.
        small = toexpr(MakeArray(elems[1:4, 1:4], Array))
        @test !is_chunked(small)
        # Other array types and fixed element types keep the single call.
        @test !is_chunked(toexpr(MakeArray(elems, Array, Float64)))
        @test !is_chunked(toexpr(MakeArray(elems, :proto)))
    end

    @testset "a package's create_array method for the target is called" begin
        x = Sym{SymReal}(:chunk_p; type = Real)
        REVIEW_CALLS[] = 0
        f = eval(toexpr(Func([x], [], MakeArray(fill(x, 64), Vector{ReviewNumber}))))
        res = @invokelatest f(3.0)
        @test REVIEW_CALLS[] == 1
        @test res isa Vector{ReviewNumber} && length(res) == 64 && all(r -> r.v === 3.0, res)

        g = eval(toexpr(Func([x], [], MakeArray(fill(x, 8, 8), Matrix{ReviewNumber}))))
        res = @invokelatest g(3.0)
        @test REVIEW_CALLS[] == 2
        @test res isa Matrix{ReviewNumber} && size(res) == (8, 8) && all(r -> r.v === 3.0, res)
        # Other targets are still chunked.
        @test is_chunked(toexpr(MakeArray(fill(x, 64), Vector{Float64})))
    end

    @testset "a package's method loaded after code generation is called" begin
        x = Sym{SymReal}(:chunk_p; type = Real)
        vec_body = MakeArray(fill(x, 64), Vector{LateNumber})
        mat_body = MakeArray(fill(x, 8, 8), Matrix{LateNumber})
        @test !is_chunked(toexpr(vec_body)) && !is_chunked(toexpr(mat_body))
        fv = eval(toexpr(Func([x], [], vec_body)))
        fm = eval(toexpr(Func([x], [], mat_body)))
        @test @invokelatest(fv(2.0)) == fill(2.0, 64)
        @test @invokelatest(fm(2.0)) == fill(2.0, 8, 8)

        @eval function Code.create_array(::Type{Vector{LateNumber}}, ::Nothing, ::Val{1}, ::Val{(64,)}, elems...)
            LATE_CALLS[] += 1
            return LateNumber[LateNumber(10e) for e in elems]
        end
        @eval function Code.create_array(::Type{Matrix{LateNumber}}, ::Nothing, ::Val{2}, ::Val{(8, 8)}, elems...)
            LATE_CALLS[] += 1
            return reshape(LateNumber[LateNumber(10e) for e in elems], 8, 8)
        end
        LATE_CALLS[] = 0
        res = @invokelatest fv(2.0)
        @test LATE_CALLS[] == 1
        @test typeof(res) == Vector{LateNumber} && length(res) == 64 && all(r -> r.v === 20.0, res)
        res = @invokelatest fm(2.0)
        @test LATE_CALLS[] == 2
        @test typeof(res) == Matrix{LateNumber} && size(res) == (8, 8) && all(r -> r.v === 20.0, res)
    end

    @testset "targets that a later method can only claim by type piracy" begin
        for T in (
                Array, Vector, Matrix, Vector{Float64}, Matrix{Real}, Vector{<:Real},
                Vector{Union{Int, Float64}}, Vector{ComplexF64}, Vector{BigFloat}, Vector{DataType},
            )
            @test Code._is_builtin_type(T)
        end
        for T in (
                Vector{LateNumber}, Matrix{LateNumber}, Vector{Complex{LateNumber}},
                Vector{Union{Float64, LateNumber}}, Vector{<:LateNumber}, Array{T} where {T <: LateNumber},
            )
            @test !Code._is_builtin_type(T)
        end
    end

    @testset "a one-based matrix indexed by CartesianIndex" begin
        expected = [i == j ? 3i : 0 for i in 1:8, j in 1:8]
        elems = AxesFrom{1}(expected)
        @test IndexStyle(elems) == IndexCartesian()
        # A comprehension over the elements keeps their axes, and `eachindex` is Cartesian.
        @test [e for e in elems] isa AxesFrom{1}
        @test is_chunked(toexpr(MakeArray(elems, Array)))
        f = chunked(elems, Array)
        @test same(@invokelatest(f(inputs[1])), expected)
    end

    @testset "element bindings stay in the caller's scope, $(cse ? "cse" : "no cse"), $n" for cse in (false, true), n in (63, 64)
        x = Sym{SymReal}(:chunk_x; type = Real)
        e = Sym{SymReal}(:chunk_e; type = Real)
        st = Code.LazyState()
        evaluations = Ref(0)
        counted(v) = (evaluations[] += 1; v)
        st.rewrites[e] = :(
            begin
                review_local = $counted(chunk_x + 1); review_local
            end
        )
        body = MakeTuple([MakeArray([e; fill(x, n - 1)], Array), :review_local])
        f = eval(toexpr(Func([x], [], cse ? Code.cse(body) : body), st))
        @test @invokelatest(f(3.0)) == ([4.0; fill(3.0, n - 1)], 4.0)
        @test evaluations[] == 1
    end

    @testset "an argument named like a name in the generated code, $name" for name in (:nothing, :Val, :isa, :typeassert, :Float64)
        p = Sym{SymReal}(name; type = Real)
        elems = Any[zero_lit(-1); fill(zero_lit(UInt(1)), 31); p; fill(zero_lit(1.0), 31)]
        @test is_chunked(toexpr(MakeArray(elems, Array)))
        f = eval(toexpr(Func([p], [], MakeArray(elems, Array))))
        # `pi` takes the single call, `2.0` the chunks.
        res = @invokelatest f(pi)
        @test typeof(res) == Vector{Float64} && res[1] === -1.0 && res[33] === Float64(pi)
        @test same(@invokelatest(f(2.0)), [-1.0; fill(1.0, 31); 2.0; fill(1.0, 31)])
    end

    @testset "code generated inside a generated function, $n" for n in (63, 64)
        @test same(generated_fill(Val(n)), fill(1, n))
    end

    @testset "a splatted element, $n" for n in (63, 64)
        x = Sym{SymReal}(:chunk_x; type = Real)
        e = Sym{SymReal}(:chunk_e; type = Real)
        st = Code.LazyState()
        st.rewrites[e] = :((chunk_x,)...)
        f = eval(toexpr(Func([x], [], MakeArray([e; fill(x, n - 1)], Array)), st))
        @test @invokelatest(f(3.0)) == fill(3.0, n)
    end

    @testset "an array literal inside an element" begin
        x = Sym{SymReal}(:chunk_x; type = Real)
        el = SymbolicUtils.term(sum, SymbolicUtils.array_literal((2,), x, sin(x)); type = Real)
        body = MakeArray(fill(el, 64), Array)
        @test is_chunked(toexpr(body))
        f = eval(toexpr(Func([x], [], body)))
        @test same(@invokelatest(f(1.5)), fill(1.5 + sin(1.5), 64))
    end

    @testset "no bindings are added at module scope" begin
        ex = toexpr(MakeArray(fill(big"1.5", 64), Array))
        @test is_chunked(ex)
        m = Module()
        before = names(m; all = true)
        @test Core.eval(m, ex) == fill(big"1.5", 64)
        @test names(m; all = true) == before
    end

    @testset "a method for an element type, which the single call does not reach" begin
        body = MakeArray(fill(zero_lit(Float16(1)), 64), Array)
        @eval function Code.create_array(::Type{Array}, ::Type{Float16}, ::Val{1}, ::Val{(32,)}, elems::Float16...)
            Float16[10e for e in elems]
        end
        @test is_chunked(toexpr(body))
        f = eval(toexpr(Func([], [], body)))
        @test same(@invokelatest(f()), fill(Float16(1), 64))
    end
end
