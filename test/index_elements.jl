using SymbolicUtils, SymbolicUtils.Code, LinearAlgebra, Test
using StaticArrays

struct DispatchVector <: AbstractVector{Float64}
    data::Vector{Float64}
end
Base.size(v::DispatchVector) = size(v.data)
Base.getindex(v::DispatchVector, i::Int) = v.data[i]
LinearAlgebra.dot(x::SVector, y::DispatchVector) = 3sum(x .* y.data)
LinearAlgebra.dot(x::Vector, y::DispatchVector) = 2sum(x .* y.data)
LinearAlgebra.dot(y::DispatchVector, x::SVector) = 3sum(y.data .* x)
LinearAlgebra.dot(y::DispatchVector, x::Vector) = 2sum(y.data .* x)
Base.:+(x::SVector, y::DispatchVector) = 3 .* (x + y.data)

struct DispatchMatrix <: AbstractMatrix{Float64}
    data::Matrix{Float64}
end
Base.size(A::DispatchMatrix) = size(A.data)
Base.getindex(A::DispatchMatrix, i::Int, j::Int) = A.data[i, j]
Base.:*(A::DispatchMatrix, x::SVector) = 3 .* (A.data * x)

# Scalar arithmetic works without a common concrete promotion with Float64.
struct NonPromotingReal <: Real
    value::Float64
end
Base.:*(a::Float64, q::NonPromotingReal) = NonPromotingReal(a * q.value + 1000)
Base.:*(q::NonPromotingReal, a::Float64) = NonPromotingReal(q.value * a + 1000)
Base.:*(p::NonPromotingReal, q::NonPromotingReal) = NonPromotingReal(p.value * q.value)
Base.:+(p::NonPromotingReal, q::NonPromotingReal) = NonPromotingReal(p.value + q.value)
Base.zero(::Type{NonPromotingReal}) = NonPromotingReal(0.0)
Base.isfinite(q::NonPromotingReal) = isfinite(q.value)

# Specialize on both the function and argument tuple for allocation measurements.
function allocated(f::F, args::Vararg{Any, N}) where {F, N}
    return @allocated begin
        f(args...)
        nothing
    end
end

# This matrix is also the standalone dispatch/allocation probe. Positional tuples
# retain every input type; generated functions report the types they receive.
@testset "operand provenance matrix" begin
    @syms x[1:3] z[1:3] w[1:3] y[1:3] A[1:3, 1:3] a
    L = SymbolicUtils.Const{SymReal}([a, a + 1, a + 2])
    operands = (
        a * x, x + z, x - z, a * x + z, x + a * z, 2x - 3z, x .+ z, x .* z,
        (x + z) + w, A * x, A * (a * x), L, L + z, L .+ z, a * L + x, L - x, L + A * x,
    )
    representations(v) = (
        collect(v), SVector{3}(v), MVector{3}(v),
        SizedVector{3}(collect(v)), view([0.0, v..., 0.0], 2:4), DispatchVector(collect(v)),
    )
    xs, zs, ws = representations((1.0, 2.0, 4.0)), representations((0.5, 1.0, 1.5)), representations((2.0, 1.0, 3.0))
    matrices = (ones(3, 3), SMatrix{3, 3}(ones(3, 3)), MMatrix{3, 3}(ones(3, 3)), DispatchMatrix(ones(3, 3)))
    cases = Tuple[]
    # Cross every vector representation with every operator, in either role.
    for i in eachindex(xs)
        push!(cases, (xs[i], zs[1], ws[1], matrices[1]))
        push!(cases, (xs[1], zs[i], ws[1], matrices[1]))
    end
    # Cross all dense mixed pairs, including nested sum and literal inputs.
    for xv in (xs[1], xs[2], xs[5]), zv in (zs[1], zs[2], zs[5])
        push!(cases, (xv, zv, ws[1], matrices[1]))
    end
    for wv in (ws[2], ws[5], ws[6])
        push!(cases, (xs[1], zs[2], wv, matrices[1]))
    end
    for matrix in matrices, xv in xs[1:2]
        push!(cases, (xv, zs[1], ws[1], matrix))
    end
    # Avoid recompiling identical signatures solely for different object identities.
    unique!(c -> typeof(c), cases)
    dispatch_checks = dense_checks = 0
    for operand in operands, context in (:left, :right, :index)
        expr = context === :left ? dot(operand, y) : context === :right ? dot(y, operand) : operand[2]
        generate(enabled) = eval(
            :(
                (x, z, w, y, A, a) -> (
                    $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => enabled))),
                    typeof((x, z, w, y, A, a)),
                )
            )
        )
        fast, eager = generate(true), generate(false)
        for (xv, zv, wv, matrix) in cases
            for yv in (ones(3), DispatchVector(fill(2.0, 3)))
                args = (xv, zv, wv, yv, matrix, 2.0)
                actual = Base.invokelatest(fast, args...)
                expected = Base.invokelatest(eager, args...)
                @test actual[2] === expected[2] === typeof(args)
                @test actual[1] == expected[1]
                dispatch_checks += 1
                dense = all(Code.known_operand_storage, (xv, zv, wv, yv, matrix))
                if dense
                    Base.invokelatest(allocated, fast, args...)
                    bytes = Base.invokelatest(allocated, fast, args...)
                    bytes == 0 || println("allocation: ", operand, " ", context, " ", typeof(args), " bytes=", bytes)
                    @test bytes == 0
                    dense_checks += 1
                end
            end
        end
    end
    println("provenance probe: ", dispatch_checks, " value/type comparisons; ", dense_checks, " dense allocation checks")
    matrix = SMatrix{3, 3}(ones(3, 3))
    result = Code.static_matvec(Val((3, 3)), Val((3,)), matrix, ones(3))
    @test result isa SVector
    @test result == matrix * ones(3)
    custom_matrix, vector = DispatchMatrix(ones(3, 3)), SVector(1.0, 1.0, 1.0)
    fallback = Code.static_matvec(Val((3, 3)), Val((3,)), custom_matrix, vector)
    @test fallback isa Vector
    @test fallback == custom_matrix * vector
end
# End provenance matrix

using ForwardDiff
const COEFFICIENT_CALLS = Ref(0)
counted_coefficient(a) = (COEFFICIENT_CALLS[] += 1; a + COEFFICIENT_CALLS[])
const ALLOCATION_CALLS = Ref(0)
counted_allocator(sz...) = (ALLOCATION_CALLS[] += 1; zeros(Float32, sz...))
@testset "mixed matvec requires concrete promotion" begin
    @syms A[1:3, 1:3] x[1:3] z[1:3] y[1:3]
    @test !isconcretetype(promote_type(Float64, NonPromotingReal))
    args = (ones(3, 3), NonPromotingReal.([1.0, 2.0, 4.0]), NonPromotingReal.([0.5, 1.0, 1.5]), NonPromotingReal.(ones(3)))
    for expr in ((A * x)[2], (A * (x + z))[2], dot(A * x, y))
        gen(enabled) = eval(:((A, x, z, y) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => enabled)))))
        actual = Base.invokelatest(gen(true), args...)
        expected = Base.invokelatest(gen(false), args...)
        @test actual isa NonPromotingReal
        @test actual.value == expected.value
    end
end
@testset "untaken branch does not evaluate scalar coefficient" begin
    @syms x[1:3] z[1:3] y[1:3] a
    @syms b::Bool
    c = SymbolicUtils.Term{SymReal}(counted_coefficient, [a]; type = Real)
    expr = SymbolicUtils.ifelse_branching(b, dot(c * x + z, y), 0.0)
    for enabled in (true, false)
        f = eval(:((x, z, y, a, b) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => enabled)))))
        COEFFICIENT_CALLS[] = 0
        @test Base.invokelatest(f, ones(3), ones(3), ones(3), 2.0, false) == 0.0
        @test COEFFICIENT_CALLS[] == 0
        @test Base.invokelatest(f, ones(3), ones(3), ones(3), 2.0, true) == 12.0
        @test COEFFICIENT_CALLS[] == 1
    end
end
@testset "shared scalar coefficients and explicit allocators" begin
    @syms x[1:3] z[1:3] y[1:3] p[1:2] a
    c = SymbolicUtils.Term{SymReal}(counted_coefficient, [a]; type = Real)
    for expressions in ([dot(c * x + z, y), c], [dot(c * x + z, y), dot(c * z + x, y), c]), enabled in (true, false)
        f = eval(:((x, z, y, a) -> $(Code.fast_toexpr(expressions, Code.IRStructure{SymReal}(), Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => enabled)))))
        COEFFICIENT_CALLS[] = 0
        values = Base.invokelatest(f, [1.0, 2.0, 4.0], [0.5, 1.0, 1.5], ones(3), 2.0)
        @test values[1] == 24.0
        @test values[end] == 3.0
        @test COEFFICIENT_CALLS[] == 1
    end
    for P in ([3.0, 5.0], DispatchVector([3.0, 5.0]), view([3.0, 5.0], [1, 2])), context in (:left, :right, :index)
        operand = p[1] * x + z
        expr = context === :left ? dot(operand, y) : context === :right ? dot(y, operand) : operand[2]
        gen(enabled) = eval(:((x, z, y, p) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => enabled)))))
        f, e = gen(true), gen(false)
        args = ([1.0, 2.0, 4.0], [0.5, 1.0, 1.5], ones(3), P)
        @test Base.invokelatest(f, args...) == Base.invokelatest(e, args...)
        Base.invokelatest(allocated, f, args...)
        @test Base.invokelatest(allocated, f, args...) == 0
    end
    L = SymbolicUtils.Const{SymReal}([a, a + 1, a + 2])
    for expr in ((L + z)[2], dot(L + z, y)), zv in (ones(3), DispatchVector(ones(3)))
        gen(enabled) = eval(:((z, y, a) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => enabled, Code.ALLOCATOR_REWRITES_KEY => counted_allocator)))))
        f, e = gen(true), gen(false)
        ALLOCATION_CALLS[] = 0
        actual = Base.invokelatest(f, zv, ones(3), 0.1)
        calls = ALLOCATION_CALLS[]
        ALLOCATION_CALLS[] = 0
        @test actual === Base.invokelatest(e, zv, ones(3), 0.1)
        @test calls == ALLOCATION_CALLS[] > 0
    end
end
@testset "scalar coefficient and Dual provenance matrix" begin
    @syms x[1:3] z[1:3] w[1:3] y[1:3] p[1:2] a
    D(v) = ForwardDiff.Dual{Nothing}(v, 1.0)
    @syms A[1:3, 1:3]
    product = (A * (x + z))[2]
    f = eval(:((A, x, z) -> $(Code.fast_toexpr(product, Dict{Any, Any}()))))
    args = (MMatrix{3, 3}(ones(3, 3)), MVector{3}(D.([1.0, 2.0, 4.0])), MVector{3}(D.([0.5, 1.0, 1.5])))
    @test Base.invokelatest(f, args...) == (args[1] * (args[2] + args[3]))[2]
    Base.invokelatest(allocated, f, args...)
    @test Base.invokelatest(allocated, f, args...) == 0
    operands = (p[1] * x + z, dot(x, w) * z + w, a * x + z, x .+ z, x .* z)
    checks = 0
    for operand in operands, context in (:left, :right, :index)
        expr = context === :left ? dot(operand, y) : context === :right ? dot(y, operand) : operand[2]
        generate(enabled) = eval(:((x, z, w, y, p, a) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => enabled)))))
        fast, eager = generate(true), generate(false)
        for convert in (identity, D), scalar in (2.0, D(2.0)), storage in (collect, SVector{3})
            args = (
                storage(convert.([1.0, 2.0, 4.0])), storage(convert.([0.5, 1.0, 1.5])),
                storage(convert.([2.0, 1.0, 3.0])), storage(convert.(ones(3))), convert.([3.0, 5.0]), scalar,
            )
            @test Base.invokelatest(fast, args...) == Base.invokelatest(eager, args...)
            Base.invokelatest(allocated, fast, args...)
            @test Base.invokelatest(allocated, fast, args...) == 0
            checks += 1
        end
    end
    println("scalar/Dual probe: ", checks, " comparisons and zero-byte checks")
    for expr in (dot(a * x, y), dot(y, a * x))
        f = eval(:((x, y, a) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
        @test Base.invokelatest(f, SVector(1.0, 1.0, 1.0), DispatchVector(fill(2.0, 3)), 2.0) == 36.0
    end
    @syms A[1:3, 1:3]
    for expr in ((A * (a .* x))[1], ((a * x) + y)[1])
        generate(enabled) = eval(:((A, x, y, a) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => enabled)))))
        f, e = generate(true), generate(false)
        args = (DispatchMatrix(ones(3, 3)), SVector(1.0, 1.0, 1.0), DispatchVector(ones(3)), 2.0)
        @test Base.invokelatest(f, args...) == Base.invokelatest(e, args...)
    end
end

function opaque_mutating_vector(x)
    x[1] = 100.0
    return ones(3)
end

@testset "opaque operands keep eager evaluation order" begin
    @syms A[1:3, 1:3] x[1:3]
    y = SymbolicUtils.Term{SymReal}(
        opaque_mutating_vector, [x];
        type = Vector{Real}, shape = SymbolicUtils.shape(x)
    )
    for (expr, expected) in ((dot(A * x, y), 9.0), (dot(y, A * x), 306.0)), enabled in (true, false)
        f = eval(:((A, x) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => enabled)))))
        @test Base.invokelatest(f, ones(3, 3), ones(3)) == expected
    end
end

@testset "scalar results of small array expressions" begin
    @syms x[1:3] y[1:3] a
    xv, yv, av = [0.1, 0.2, 0.3], [1.5, -2.0, 3.25], 0.7
    for (expr, val) in (((a * (x - y))[2], (av * (xv - yv))[2]), (dot(a * x, y), dot(av * xv, yv)))
        f = eval(:((x, y, a) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
        @test Base.invokelatest(f, xv, yv, av) ≈ val
        Base.invokelatest(allocated, f, xv, yv, av)
        @test Base.invokelatest(allocated, f, xv, yv, av) == 0
    end
end

has_call(ex, f) = ex isa Expr && ((Meta.isexpr(ex, :call) && ex.args[1] === f) || any(x -> has_call(x, f), ex.args))

@testset "static product paths and opt-out" begin
    @syms A[1:3, 1:3] x[1:3] a
    Av, xv, av = [1.0 2 3; 4 5 6; 7 8 10], [0.1, 0.2, 0.3], 0.7
    literal = SymbolicUtils.Const{SymReal}([a, a + 1, a + 2])
    literal_index = SymbolicUtils.Term{SymReal}(getindex, [literal, SymbolicUtils.Const{SymReal}(2)]; type = Real)
    for (expr, expected) in (
            ((A * x)[2], (Av * xv)[2]),
            ((x / a)[2], (xv / av)[2]), (literal_index, av + 1),
        )
        for enabled in (true, false)
            ex = Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => enabled))
            if !enabled
                @test !has_call(ex, Code.element_at)
                @test !has_call(ex, Code.fill_sarr)
                @test !has_call(ex, Code.broadcast_sarray)
            elseif expr === literal_index
                @test has_call(ex, Code.fill_sarr)
            end
            f = eval(:((A, x, a) -> $ex))
            @test Base.invokelatest(f, Av, xv, av) ≈ expected
            Base.invokelatest(allocated, f, Av, xv, av)
            bytes = Base.invokelatest(allocated, f, Av, xv, av)
            if enabled
                @test bytes == 0
            end
        end
    end
end

@testset "dot with an unknown-shape materialized operand" begin
    @syms y[1:3] a
    z = SymbolicUtils.Sym{SymReal}(:z; type = Vector{Real}, shape = SymbolicUtils.Unknown(1))
    zv, yv, av = [1.0, 2.0, 3.0], [0.1, 0.2, 0.3], 0.7
    expr = dot(z, a * y)
    f = eval(:((z, y, a) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
    @test Base.invokelatest(f, zv, yv, av) ≈ dot(zv, av * yv)
    Base.invokelatest(allocated, f, zv, yv, av)
    @test Base.invokelatest(allocated, f, zv, yv, av) == 0
end

@testset "small rank-3 literal indexing" begin
    @syms a
    literal = SymbolicUtils.Const{SymReal}(reshape([a + i for i in 0:7], 2, 2, 2))
    expr = SymbolicUtils.Term{SymReal}(
        getindex,
        [literal, SymbolicUtils.Const{SymReal}(1), SymbolicUtils.Const{SymReal}(2), SymbolicUtils.Const{SymReal}(2)]; type = Real
    )
    ex = Code.fast_toexpr(expr, Dict{Any, Any}())
    @test has_call(ex, Code.fill_sarr)
    f = eval(:(a -> $ex))
    @test Base.invokelatest(f, 0.7) ≈ 6.7
    Base.invokelatest(allocated, f, 0.7)
    @test Base.invokelatest(allocated, f, 0.7) == 0
end

@testset "dot fallback leaves no static broadcast declaration" begin
    @syms y[1:3] B[1:3, 1:6] w[1:6] a
    ex = Code.fast_toexpr(dot(a * y, B * w), Dict{Any, Any}())
    @test !has_call(ex, Code.broadcast_sarray)
    f = eval(:((y, B, w, a) -> $ex))
    yv, Bv, wv, av = [0.1, 0.2, 0.3], reshape(collect(1.0:18.0), 3, 6), collect(0.1:0.1:0.6), 0.7
    @test Base.invokelatest(f, yv, Bv, wv, av) ≈ dot(av * yv, Bv * wv)
end

@testset "fast path operand safety" begin
    @syms A[1:3, 1:3] B[1:3, 1:6] x[1:3] y[1:3] w[1:6] a
    Av, xv, yv = reshape(collect(1.0:9.0), 3, 3), [1.0, 2.0, 3.0], [4.0, 5.0, 6.0]
    for expr in ((A * x)[2], dot(x, a * y), dot(A * x, y))
        vals = []
        for enabled in (true, false)
            ex = Code.fast_toexpr(expr, Dict{Any, Any}(x => y, Code.INDEX_ELEMENTS_KEY => enabled))
            f = eval(:((A, x, y, a) -> $ex))
            push!(vals, Base.invokelatest(f, Av, xv, yv, 2.0))
        end
        @test vals[1] == vals[2]
    end
    for input in (1:3, Real[UInt(2), -1, UInt(3)]), expr in ((2 .* x)[2], dot(2 .* x, y))
        vals = []
        for enabled in (true, false)
            ex = Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => enabled))
            f = eval(:((x, y) -> $ex))
            push!(vals, Base.invokelatest(f, input, yv))
        end
        @test vals[1] == vals[2]
    end
    ex = Code.fast_toexpr(dot(A * x, B * w), Dict{Any, Any}())
    @test !has_call(ex, Code.broadcast_sarray)
    @test !occursin("SArray", string(ex))
    @test_throws InexactError Code.SArray{Tuple{3}}((UInt(2), -1, UInt(3)))
    bc = Base.Broadcast.broadcasted(identity, Real[UInt(2), -1, UInt(3)])
    @test collect(Code.broadcast_sarray(bc, Val(3))) == collect(Base.materialize(bc))
    @test eltype(Code.broadcast_sarray(bc, Val(3))) == eltype(Base.materialize(bc))
    bool_index = SymbolicUtils.Term{SymReal}(getindex, [2 .* x, SymbolicUtils.Const{SymReal}(true)]; type = Real)
    bool_f = eval(:(x -> $(Code.fast_toexpr(bool_index, Dict{Any, Any}()))))
    @test_throws ArgumentError Base.invokelatest(bool_f, xv)
end

@testset "local rewrites and runtime operand types" begin
    @syms A[1:3, 1:3] x[1:3] y[1:3] a b c i::Integer
    xv, yv = [0.1, 0.2, 0.3], [1.0, 2.0, 3.0]
    ex = Code.fast_toexpr((a * x)[i], Dict{Any, Any}(b => c))
    f = eval(:((x, a, i) -> $ex))
    @test Base.invokelatest(f, xv, 2.0, Int32(2)) == 0.4
    Base.invokelatest(allocated, f, xv, 2.0, Int32(2))
    @test Base.invokelatest(allocated, f, xv, 2.0, Int32(2)) == 0
    fixed = eval(:((x, a) -> $(Code.fast_toexpr((a * x)[2], Dict{Any, Any}(b => c)))))
    Base.invokelatest(allocated, fixed, xv, 2.0)
    @test Base.invokelatest(allocated, fixed, xv, 2.0) == 0
    for expr in ((A * x)[2], dot(A * x, y))
        f = eval(:((A, x, y) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
        eager = eval(:((A, x, y) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => false)))))
        for input in (Integer[UInt(2), -1, UInt(3)], [UInt(2), UInt(1), UInt(3)])
            @test Base.invokelatest(f, Matrix{Int}(I, 3, 3), input, yv) ==
                Base.invokelatest(eager, Matrix{Int}(I, 3, 3), input, yv)
        end
        for matrix in (Matrix{Float64}(I, 3, 3), Matrix{Float32}(I, 3, 3), Matrix{Int}(I, 3, 3))
            Base.invokelatest(allocated, f, matrix, xv, yv)
            @test Base.invokelatest(allocated, f, matrix, xv, yv) == 0
        end
    end
end

@testset "codegen with many symbolic bindings" begin
    function binding_case(n)
        vars = [SymbolicUtils.Sym{SymReal}(Symbol(:binding_, k); type = Real) for k in 1:n]
        @syms y[1:n]
        # Index each output to exercise the fast path's rewrite checks.
        Func(
            [DestructuredArgs(vars, :state, create_bindings = false), y], [],
            MakeArray([sin(v) * y[k] for (k, v) in enumerate(vars)], Array)
        )
    end
    # Inspect the large expression without compiling thousands of scalar bindings.
    large = Code.fast_toexpr(binding_case(8000), IRStructure{SymReal}(), Dict{Any, Any}())
    references(ex, target) = isequal(ex, target) ||
        (ex isa Expr && any(arg -> references(arg, target), ex.args))
    @test references(large, :(state[1]))
    @test references(large, :(state[8000]))
    n = 200
    f = eval(Code.fast_toexpr(binding_case(n), IRStructure{SymReal}(), Dict{Any, Any}()))
    values = collect(range(0.1, 0.9; length = n))
    result = Base.invokelatest(f, values, ones(n))
    @test result[1] == sin(values[1])
    @test result[end] == sin(values[end])
end

@testset "runtime static operand guards" begin
    using SparseArrays
    @syms A[1:3, 1:3] x[1:3] y[1:3] a
    f = eval(:((A, x) -> $(Code.fast_toexpr((A * x)[2], Dict{Any, Any}()))))
    for matrix in (Diagonal([1.0, 2.0, 3.0]), sparse(Diagonal([1.0, 2.0, 3.0])))
        @test Base.invokelatest(f, matrix, [NaN, 2.0, 3.0]) === 4.0
    end
    d = eval(:((x, y, a) -> $(Code.fast_toexpr(dot(a * x, y), Dict{Any, Any}()))))
    @test Base.invokelatest(d, sparsevec([2], [2.0], 3), [NaN, 3.0, NaN], 2.0) === 12.0
    cm = fill(Complex{UInt}(1), 3, 3)
    @test Base.invokelatest(f, cm, Complex{Int}[2 - im, -1, 3 + 2im]) === Complex{UInt}(4, 1)
    @test Base.invokelatest(f, Matrix{Int}(I, 3, 3), [1, 2, 3]) === 2
    @test Code.static_matvec(Val((3, 3)), Val((3,)), Matrix{Int}(I, 3, 3), [1, 2, 3]) isa Code.SArray
    plus = eval(:((x, y) -> $(Code.fast_toexpr((x + y)[2], Dict{Any, Any}()))))
    dotted_index = SymbolicUtils.Term{SymReal}(
        getindex,
        [x .+ y, SymbolicUtils.Const{SymReal}(2)]; type = Real
    )
    dotted = eval(:((x, y) -> $(Code.fast_toexpr(dotted_index, Dict{Any, Any}()))))
    @test_throws DimensionMismatch Base.invokelatest(plus, [10], [100, 200, 300])
    @test Base.invokelatest(dotted, [10], [100, 200, 300]) == 210
    alloc = (f, args...) -> @allocated f(args...)
    Base.invokelatest(alloc, plus, [1, 2, 3], [4, 5, 6])
    @test Base.invokelatest(alloc, plus, [1, 2, 3], [4, 5, 6]) == 0
end

@testset "nested product codegen scaling" begin
    @syms A[1:3, 1:3] x[1:3]
    function nested(n)
        product = foldl(1:n; init = x) do v, _
            SymbolicUtils.Term{SymReal}(*, [A, v]; type = Vector{Real}, shape = SymbolicUtils.shape(x))
        end
        return SymbolicUtils.Term{SymReal}(
            getindex,
            [product, SymbolicUtils.Const{SymReal}(2)]; type = Real
        )
    end
    generate(e) = Code.fast_toexpr(e, Dict{Any, Any}())
    small, large = nested(100), nested(200)
    generate(small); generate(large)
    bytes(e) = minimum(@allocated(generate(e)) for _ in 1:3)
    sb, lb = bytes(small), bytes(large)
    @info "nested codegen bytes" depth100 = sb depth200 = lb
    @test lb < 3sb
    f = eval(:((A, x) -> $(generate(large))))
    matrix, vector = [1.0 0.001 0; 0 1 0.001; 0 0 1], [1.0, 2.0, 3.0]
    eager = foldl((v, _) -> matrix * v, 1:200; init = vector)[2]
    @test Base.invokelatest(f, matrix, vector) ≈ eager
end

@testset "static literals with sparse operands and literal powers" begin
    using SparseArrays
    @syms x[1:3] y[1:3] a
    L = SymbolicUtils.Const{SymReal}([a 1 1; 1 1 1; 1 1 1])
    f = eval(:((a, x) -> $(Code.fast_toexpr((L * x)[1], Dict{Any, Any}()))))
    @test Base.invokelatest(f, NaN, sparsevec([2], [2.0], 3)) === 2.0

    power_dot = eval(:((x, y) -> $(Code.fast_toexpr(dot(x .^ 2, y), Dict{Any, Any}()))))
    xv, yv = [0.1, 0.2, 0.3], [1.5, -2.0, 3.25]
    @test Base.invokelatest(power_dot, xv, yv) ≈ dot(xv .^ 2, yv)
    Base.invokelatest(allocated, power_dot, xv, yv)
    @test Base.invokelatest(allocated, power_dot, xv, yv) == 0
end

@testset "structured element operations preserve eager dispatch" begin
    using SparseArrays
    @syms A[1:3, 1:3] B[1:3, 1:3] x[1:3] y[1:3] a
    xv = sparsevec([2], [3.0], 3)
    for (expr, expected) in (
            ((a * x)[1], 0.0), ((a .* x)[1], -0.0),
            ((1 ./ (a * x))[1], Inf), (dot(1 ./ (a * x), y), Inf),
            ((x / a)[1], 0.0),
        )
        f = eval(:((x, y, a) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
        @test Base.invokelatest(f, xv, ones(3), -2.0) === expected
    end
    for expr in ((a * A)[1, 2], (A + B)[1, 2])
        f = eval(:((A, B, a) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
        @test Base.invokelatest(f, Diagonal([-0.0, 2.0, 3.0]), Diagonal([-0.0, 2.0, 3.0]), -2.0) === 0.0
    end
    for (expr, expected) in (((A * x)[2], 2.0), (dot(A * x, y), 6.0))
        f = eval(:((A, x, y) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
        @test Base.invokelatest(f, I, [1.0, 2.0, 3.0], ones(3)) === expected
    end
    expr = dot(1 .* x, y)
    f = eval(:((x, y) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
    input = Real[UInt(2), -1, UInt(3)]
    @test Base.invokelatest(f, input, ones(Int, 3)) === dot(1 .* input, ones(Int, 3)) === UInt(4)
end

@testset "static product promotion preserves nonfinite arithmetic" begin
    @syms A[1:3, 1:3] x[1:3]
    for i in 1:3
        expr = (A * x)[i]
        f = eval(:((A, x) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
        eager = eval(:((A, x) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => false)))))
        for matrix in (
                    Bool[1 0 1; 0 1 0; 1 1 1], ones(3, 3),
                    [Inf 0 1; 0 NaN 0; 1 1 1],
                ),
                vector in ([Inf, 2.0, 3.0], [NaN, 2.0, 3.0], Bool[1, 0, 1])
            expected = Base.invokelatest(eager, matrix, vector)
            actual = Base.invokelatest(f, matrix, vector)
            @test isequal(actual, expected)
            @test typeof(actual) === typeof(expected)
        end
        for T in (Int, Float32, Float64), vector in (
                    ComplexF64[Inf + 1im, 2, 3], ComplexF64[complex(1, Inf), 2, 3],
                )
            matrix = ones(T, 3, 3)
            expected = Base.invokelatest(eager, matrix, vector)
            actual = Base.invokelatest(f, matrix, vector)
            @test isequal(actual, expected)
            @test typeof(actual) === typeof(expected)
            if T === Int || T === Float64
                Base.invokelatest(allocated, f, matrix, vector)
                @test Base.invokelatest(allocated, f, matrix, vector) == 0
            end
        end
    end
end

@testset "complex matrix multiplication follows eager dispatch" begin
    using StaticArrays
    @syms A[1:3, 1:3] x[1:3]
    for i in 1:3
        f = eval(:((A, x) -> $(Code.fast_toexpr((A * x)[i], Dict{Any, Any}()))))
        eager = eval(:((A, x) -> $(Code.fast_toexpr((A * x)[i], Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => false)))))
        for T in (ComplexF32, ComplexF64, Complex{Float16}),
                Tx in (Float16, Float32, Float64, Int)
            matrix = ones(T, 3, 3)
            for entry in (T(1 + Inf * im), T(complex(1, Inf)), T(complex(Inf, 1)), T(complex(NaN, 1)))
                matrix[1, 1] = entry
                for wrap in (identity, transpose, adjoint)
                    Av = wrap(matrix)
                    xv = Tx[0, 1, 1]
                    actual = Base.invokelatest(f, Av, xv)
                    expected = Base.invokelatest(eager, Av, xv)
                    @test isequal(actual, expected)
                    @test typeof(actual) === typeof(expected)
                end
            end
            matrix = ones(T, 3, 3)
            xv = Tx[1, 2, 3]
            expected = Base.invokelatest(eager, matrix, xv)
            @test isequal(Base.invokelatest(f, matrix, xv), expected)
            if T in (ComplexF32, ComplexF64) && Tx !== Int
                Base.invokelatest(allocated, f, matrix, xv)
                @test Base.invokelatest(allocated, f, matrix, xv) == 0
            end
        end
        for T in (ComplexF32, ComplexF64), entry in (complex(Inf, 1), complex(1, Inf), complex(NaN, 0))
            matrix = ones(T, 3, 3)
            matrix[1, 1] = T(entry)
            xv = T[0, 1, 1]
            @test isequal(Base.invokelatest(f, matrix, xv), Base.invokelatest(eager, matrix, xv))
        end
    end
end

@testset "finite complex products that overflow preserve eager results" begin
    @syms A[1:2, 1:2] x[1:2]
    for T in (Float32, Float64)
        b = T === Float64 ? T(2.68e154) : T(2.0e19)
        matrix = Complex{T}[1 + 1im -2 + b * im; 1 1]
        vector = T[-b, b]
        @test all(isfinite, matrix) && all(isfinite, vector)
        for i in 1:2
            f = eval(:((A, x) -> $(Code.fast_toexpr((A * x)[i], Dict{Any, Any}()))))
            eager = eval(:((A, x) -> $(Code.fast_toexpr((A * x)[i], Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => false)))))
            actual = Base.invokelatest(f, matrix, vector)
            expected = Base.invokelatest(eager, matrix, vector)
            @test isequal(actual, expected)
            @test typeof(actual) === typeof(expected)
        end
    end
end

@testset "static addition requires identical sizes" begin
    using StaticArrays
    @syms x[1:3] y[1:3] a
    f = eval(:((x, y, a) -> $(Code.fast_toexpr((a * (x + y))[1], Dict{Any, Any}()))))
    eager = eval(:((x, y, a) -> $(Code.fast_toexpr((a * (x + y))[1], Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => false)))))
    sv = SVector(1.0, 1.0, 1.0)
    sm = SMatrix{3, 1}(1.0, 1.0, 1.0)
    for (xv, yv) in ((ones(3), sm), (sv, ones(3, 1)), (sv, sm), (MVector(sv), ones(3, 1)))
        @test_throws DimensionMismatch Base.invokelatest(eager, xv, yv, 2.0)
        @test_throws DimensionMismatch Base.invokelatest(f, xv, yv, 2.0)
    end
    for (xv, yv) in (
            (Base.Broadcast.broadcasted(identity, sv), ones(3, 1)),
            (ones(3), Base.Broadcast.broadcasted(identity, sm)),
        )
        @test_throws DimensionMismatch +(Base.materialize(xv), Base.materialize(yv))
        @test_throws DimensionMismatch Code.element_add(xv, yv)
    end
    @test Base.invokelatest(f, sv, sv, 2.0) === 4.0
end

@testset "mixed static broadcasts retain static axes" begin
    using StaticArrays
    @syms x[1:3] y[1:3] z[1:3] a
    expr = (a * ((x .+ y) + z))[1]
    f = eval(:((x, y, z, a) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
    eager = eval(:((x, y, z, a) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => false)))))
    sv = SVector(1.0, 1.0, 1.0)
    for (xv, yv) in ((sv, ones(3)), (ones(3), sv))
        @test_throws DimensionMismatch Base.invokelatest(eager, xv, yv, ones(3, 1), 2.0)
        @test_throws DimensionMismatch Base.invokelatest(f, xv, yv, ones(3, 1), 2.0)
        @test Base.invokelatest(f, xv, yv, ones(3), 2.0) === 6.0
    end
    @test Base.invokelatest(f, ones(3), ones(3), ones(3, 1), 2.0) === 6.0
end

@testset "mixed broadcast axes permit dynamic addition" begin
    using StaticArrays
    @syms x[1:3] y[1:3] z[1:3]
    expr = (z + (x .+ y))[1]
    f = eval(:((x, y, z) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
    eager = eval(:((x, y, z) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => false)))))
    for xv in (SVector(1.0, 1.0, 1.0), MVector(1.0, 1.0, 1.0), SMatrix{3, 1}(1.0, 1.0, 1.0))
        yv, zv = fill(2.0, 3, 1), fill(3.0, 3)
        @test Base.invokelatest(eager, xv, yv, zv) === 6.0
        @test Base.invokelatest(f, xv, yv, zv) === 6.0
    end
end

@testset "strided views with noncanonical axes preserve eager addition" begin
    @syms x[1:3] y[1:3]
    expr = (x + y)[1]
    f = eval(:((x, y) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
    eager = eval(:((x, y) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => false)))))
    # OffsetArrays can make these axes materializable; preserve either the eager
    # value or its error, depending on which optional packages have been loaded.
    function addition_outcome(g, xv, yv)
        try
            value = Base.invokelatest(g, xv, yv)
            return (:value, typeof(value), value)
        catch err
            return (:error, typeof(err))
        end
    end
    for index in (Base.IdentityUnitRange(1:3), Base.Slice(1:3)), yv in (ones(3), ones(3, 1))
        xv = view(ones(3), index)
        @test isequal(addition_outcome(f, xv, yv), addition_outcome(eager, xv, yv))
    end
    for yv in (ones(3), ones(3, 1))
        xv = view(ones(3), 1:3)
        @test Base.invokelatest(f, xv, yv) === Base.invokelatest(eager, xv, yv) === 2.0
    end
end

@testset "nested dense addition mismatches preserve eager errors" begin
    @syms x[1:3] y[1:3] a
    f = eval(:((x, y, a) -> $(Code.fast_toexpr((a * (x + y))[1], Dict{Any, Any}()))))
    @test_throws DimensionMismatch Base.invokelatest(f, ones(3), ones(2), 2.0)
    for (xv, yv) in ((ones(3), ones(3, 1)), (ones(3, 1), ones(3, 1, 1)), (fill(1.0), ones(1)))
        @test Base.invokelatest(f, xv, yv, 2.0) === (2.0 * (xv + yv))[1]
    end
    @test_throws MethodError Base.invokelatest(f, ones(1), 2.0, 2.0)
    scalar = Base.Broadcast.broadcasted(+, 1.0, 2.0)
    @test_throws MethodError Code.element_add(scalar, ones(1))
    # Materialize nested operations first, preserving their error precedence.
    bad = Base.Broadcast.broadcasted(sqrt, [-1.0, 2.0, 3.0])
    @test_throws DomainError Code.element_add(bad, ones(2))
end

@testset "static product provenance and signed zeros" begin
    using StaticArrays
    @syms A[1:3, 1:3] x[1:3] y[1:3]
    index = eval(:((A, x) -> $(Code.fast_toexpr((A * x)[2], Dict{Any, Any}()))))
    reciprocal = eval(:((A, x) -> $(Code.fast_toexpr(1 / (A * x)[2], Dict{Any, Any}()))))
    for T in (Float64, Float32, Float16, BigFloat, ComplexF64)
        @test isequal(Base.invokelatest(index, -ones(T, 3, 3), zeros(T, 3)), zero(T))
    end
    @test Base.invokelatest(reciprocal, -ones(3, 3), zeros(3)) === Inf
    @test Base.invokelatest(index, SMatrix{3, 3}(-ones(3, 3)), SVector(0.0, 0.0, 0.0)) === -0.0
    unsigned = SMatrix{3, 3}(UInt[1 2 3; 4 5 6; 7 8 9])
    signed = SVector(-1, 2, -3)
    @test_throws InexactError Base.invokelatest(index, unsigned, signed)
    d = eval(:((A, x, y) -> $(Code.fast_toexpr(dot(A * x, y), Dict{Any, Any}()))))
    @test_throws InexactError Base.invokelatest(d, unsigned, signed, ones(3))
end

@testset "element fallback runtime shapes and indices" begin
    @syms A[1:3, 1:3] B[1:3, 1:3] x[1:3] y[1:3] a i::Integer
    for (expr, av, bv, expected) in (
            ((A + B)[1, 2], I, -ones(3, 3), -1.0),
            ((A - B)[2, 2], I, ones(3, 3), 0.0),
        )
        f = eval(:((A, B) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
        @test Base.invokelatest(f, av, bv) === expected
    end
    f = eval(:((x, a, i) -> $(Code.fast_toexpr((a * x)[i], Dict{Any, Any}()))))
    @test Base.invokelatest(f, [1.0, 2.0, 3.0], 2.0, CartesianIndex(2)) === 4.0
    @test_throws ArgumentError Base.invokelatest(f, [1.0, 2.0, 3.0], 2.0, 2.0)
    d = eval(:((x, y) -> $(Code.fast_toexpr(dot(2 .* x, y), Dict{Any, Any}()))))
    for input in (fill(2.0), reshape([1.0, 2.0, 3.0], 3, 1))
        @test Base.invokelatest(d, input, ones(size(input))) === dot(2 .* input, ones(size(input)))
    end
    @syms h(::Number)::Number
    counted = eval(:((h, x, y) -> $(Code.fast_toexpr(dot(h.(x), y), Dict{Any, Any}()))))
    calls = Ref(0)
    counter(v) = (calls[] += 1; v)
    @test Base.invokelatest(counted, counter, Real[UInt(2), -1, UInt(3)], ones(Int, 3)) === UInt(4)
    @test calls[] == 3
end

@testset "block matrix static products" begin
    @syms A[1:3, 1:3] x[1:3] y[1:3]
    Ab = [fill(Float64(i + j), 2, 2) for i in 1:3, j in 1:3]
    xb = [fill(1.0, 2, 2) for _ in 1:3]
    for expr in ((A * x)[2], dot(A * x, y))
        f = eval(:((A, x, y) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
        g = eval(:((A, x, y) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => false)))))
        @test isequal(Base.invokelatest(f, Ab, xb, xb), Base.invokelatest(g, Ab, xb, xb))
    end
end

@testset "shared element subexpressions" begin
    @syms x[1:3] y[1:3]
    function shared(d)
        z = x
        for _ in 1:d
            # Undotted addition keeps indexing on the element codegen path.
            z = sin.(z) + cos.(z)
        end
        return z
    end
    ast_size(ex) = ex isa Expr ? 1 + sum(ast_size, ex.args; init = 0) : 1
    for root in (z -> z[2], z -> dot(z, y))
        sizes = Int[]
        for d in (4, 8)
            expr = root(shared(d))
            ex = Code.fast_toexpr(expr, Dict{Any, Any}())
            @test has_call(ex, Code.element_at) || has_call(ex, Code.broadcast_sarray)
            push!(sizes, ast_size(ex))
            f = eval(:((x, y) -> $ex))
            eager = eval(:((x, y) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => false)))))
            @test Base.invokelatest(f, [0.1, 0.2, 0.3], ones(3)) ≈ Base.invokelatest(eager, [0.1, 0.2, 0.3], ones(3))
        end
        @info "shared element AST sizes" depth4 = sizes[1] depth8 = sizes[2]
        @test sizes[2] < 3sizes[1]
    end
end

# Models a number whose zero needs information stored in the value.
struct ValueZeroNumber <: Number
    value::Float64
end
Base.zero(::Type{ValueZeroNumber}) = error("zero requires a value")
Base.zero(x::ValueZeroNumber) = ValueZeroNumber(zero(x.value))
Base.:+(x::ValueZeroNumber, y::ValueZeroNumber) = ValueZeroNumber(x.value + y.value)
Base.:*(x::ValueZeroNumber, y::ValueZeroNumber) = ValueZeroNumber(x.value * y.value)
Base.conj(x::ValueZeroNumber) = x
Base.:(==)(x::ValueZeroNumber, y::ValueZeroNumber) = x.value == y.value

@testset "value zero, tuple operands, and runtime shapes" begin
    @syms A[1:3, 1:3] x[1:3] y[1:3]
    for expr in ((A * x)[2], dot(A * x, y))
        f = eval(:((A, x, y) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
        eager = eval(:((A, x, y) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => false)))))
        matrix = ValueZeroNumber.(ones(3, 3))
        vector = ValueZeroNumber.([1.0, 2.0, 3.0])
        @test Base.invokelatest(f, matrix, vector, vector) == Base.invokelatest(eager, matrix, vector, vector)
        @test_throws DimensionMismatch Base.invokelatest(eager, ones(9, 1), ones(3), ones(3))
        @test_throws DimensionMismatch Base.invokelatest(f, ones(9, 1), ones(3), ones(3))
        @test Base.invokelatest(f, ones(4, 4), ones(4), ones(4)) == Base.invokelatest(eager, ones(4, 4), ones(4), ones(4))
    end
    expr = dot(2 .* x, y)
    f = eval(:((x, y) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
    eager = eval(:((x, y) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => false)))))
    @test Base.invokelatest(f, (1.0, 2.0, 3.0), ones(3)) == Base.invokelatest(eager, (1.0, 2.0, 3.0), ones(3)) == 12.0
    @test Code.static_array_operand(Val((3,)), ones(4)) == ones(4)
end

@testset "dense scalar allocation spot checks" begin
    @syms A[1:3, 1:3] x[1:3] y[1:3] a
    Av, xv, yv, av = ones(3, 3), [0.1, 0.2, 0.3], ones(3), 0.7
    for expr in ((A * x)[2], dot(A * x, y), dot(x, a * y), (x / a)[2], dot(x .^ 2, y), (x + y)[2])
        f = eval(:((A, x, y, a) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
        Base.invokelatest(allocated, f, Av, xv, yv, av)
        bytes = Base.invokelatest(allocated, f, Av, xv, yv, av)
        @info "dense scalar allocation" expression = expr bytes
        @test bytes == 0
    end
    expr = dot(A * (x + y), x + y)
    f = eval(:((A, x, y) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
    eager = eval(:((A, x, y) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => false)))))
    @test Base.invokelatest(f, Av, xv, yv) ≈ Base.invokelatest(eager, Av, xv, yv)
    Base.invokelatest(allocated, f, Av, xv, yv)
    bytes = Base.invokelatest(allocated, f, Av, xv, yv)
    @info "shared matvec operand allocation" bytes
    # Runtime shape fallback gives static_matvec a Union result, so this may allocate.
    @test bytes <= 64
end

@testset "shared small literal allocation" begin
    @syms x[1:3] a
    L = SymbolicUtils.Const{SymReal}([a, a + 1, a + 2])
    expr = (L .* L + x)[2]
    f = eval(:((x, a) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
    eager = eval(:((x, a) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => false)))))
    xv, av = [0.1, 0.2, 0.3], 0.7
    @test Base.invokelatest(f, xv, av) ≈ Base.invokelatest(eager, xv, av)
    Base.invokelatest(allocated, f, xv, av)
    bytes = Base.invokelatest(allocated, f, xv, av)
    @info "shared small literal allocation" bytes
    @test bytes == 0
end

struct DotVector <: AbstractVector{Float64}
    data::Vector{Float64}
end
Base.size(v::DotVector) = size(v.data)
Base.getindex(v::DotVector, i::Int) = v.data[i]
LinearAlgebra.dot(x::Vector{Float64}, y::DotVector) = 2dot(x, y.data)
LinearAlgebra.dot(x::DotVector, y::Vector{Float64}) = 2dot(x.data, y)

@testset "review dispatch, callback and fallback regressions" begin
    @syms A[1:3, 1:3] x[1:3] y[1:3] a
    L = SymbolicUtils.Const{SymReal}([a, 2a, 3a])
    for operand in (a * x, a .* x, L, A * x), expr in (dot(operand, y), dot(y, operand))
        for rewrites in (Dict{Any, Any}(), Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => false))
            f = eval(:((A, x, y, a) -> $(Code.fast_toexpr(expr, rewrites))))
            @test Base.invokelatest(f, 2Matrix{Float64}(I, 3, 3), [1.0, 2.0, 3.0], DotVector(ones(3)), 2.0) == 24.0
        end
    end
    @syms h(::Number)::Number
    for (expr, expected) in (((h.(x) + y)[2], 3), (dot(h.(x), y), 6))
        f = eval(:((h, x, y) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
        calls = Ref(0)
        value = Base.invokelatest(f, v -> (calls[] += 1), ones(3), ones(Int, 3))
        @test value == expected
        @test calls[] == 3
    end
    for expr in ((A * x)[2], dot(A * x, y))
        f = eval(:((A, x, y) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
        eager = eval(:((A, x, y) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => false)))))
        for (matrix, vector) in (
                (view(ones(4, 3), Base.IdentityUnitRange(2:4), :), ones(3)),
                (ones(3, 3), view(ones(4), Base.IdentityUnitRange(2:4))),
            )
            @test_throws ArgumentError Base.invokelatest(eager, matrix, vector, ones(3))
            @test_throws ArgumentError Base.invokelatest(f, matrix, vector, ones(3))
        end
        matrix, vector, other = Bool[1 0 1; 0 1 0; 1 1 1], [1.0, 2.0, 3.0], ones(3)
        @test Base.invokelatest(f, matrix, vector, other) == Base.invokelatest(eager, matrix, vector, other)
        for g in (f, eager)
            Base.invokelatest(allocated, g, matrix, vector, other)
        end
        @test Base.invokelatest(allocated, f, matrix, vector, other) == Base.invokelatest(allocated, eager, matrix, vector, other)
    end
end

@testset "pending literal allocator" begin
    @syms a
    calls = Ref(0)
    allocator(sz...) = (calls[] += 1; zeros(Float32, sz...))
    L = SymbolicUtils.Const{SymReal}([a, a + 1, a + 2])
    indexed = SymbolicUtils.Term{SymReal}(getindex, [L, SymbolicUtils.Const{SymReal}(1)]; type = Real)
    f = eval(:((a) -> $(Code.fast_toexpr(indexed, Dict{Any, Any}(Code.ALLOCATOR_REWRITES_KEY => allocator)))))
    @test Base.invokelatest(f, 0.1) === Float32(0.1)
    @test calls[] == 1
end

@testset "complex dot nonfinite reduction follows eager dispatch" begin
    @syms x[1:3] y[1:3] a
    for expr in (dot(a * x, y), dot(y, a * x))
        f = eval(:((x, y, a) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
        eager = eval(:((x, y, a) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => false)))))
        for T in (ComplexF32, ComplexF64), value in (1, floatmax(real(T)) / 2)
            xv = T[value, 1, value]
            yv = ComplexF64[1, Inf, Inf]
            @test isequal(Base.invokelatest(f, xv, yv, 2.0), Base.invokelatest(eager, xv, yv, 2.0))
        end
    end
end

@testset "real nonfinite reductions follow eager dispatch" begin
    @syms A[1:3, 1:3] x[1:3] y[1:3] a
    b = floatmax(Float64) / 2
    for expr in ((A * x)[2], dot(A * x, y), dot(y, A * x), dot(a * x, y), dot(y, a * x))
        f = eval(:((A, x, y, a) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
        eager = eval(:((A, x, y, a) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => false)))))
        for (Av, xv, yv) in (
                ([b -2 b; NaN b b; 0 0 -2], [b, Inf, -2.0], Bool[1, 0, 0]),
                (ones(3, 3), [b, 0.0, -2.0], [Inf, b, b]),
                (
                    Float32[Inf -2 -2; Inf floatmax(Float32) / 2 0; NaN 0 Inf],
                    ComplexF32[-2, floatmax(Float32) / 2, 0], ones(3),
                ),
            )
            @test isequal(Base.invokelatest(f, Av, xv, yv, 2.0), Base.invokelatest(eager, Av, xv, yv, 2.0))
        end
    end
end

struct MyDense <: DenseVector{Float64}
    data::Vector{Float64}
end
Base.size(v::MyDense) = size(v.data)
Base.getindex(v::MyDense, i::Int) = v.data[i]
Base.IndexStyle(::Type{MyDense}) = IndexLinear()
LinearAlgebra.dot(x::Vector{Float64}, y::MyDense) = 2dot(x, y.data)
LinearAlgebra.dot(x::MyDense, y::Vector{Float64}) = 2dot(x.data, y)
Base.:*(A::Matrix{Float64}, x::MyDense) = 2(A * x.data)

struct MyDenseMat <: DenseMatrix{Float64}
    data::Matrix{Float64}
end
Base.size(A::MyDenseMat) = size(A.data)
Base.getindex(A::MyDenseMat, i::Int, j::Int) = A.data[i, j]
Base.:*(A::MyDenseMat, x::Vector{Float64}) = 2(A.data * x)

@testset "user dense storage preserves arithmetic dispatch" begin
    @syms A[1:3, 1:3] x[1:3] y[1:3] a
    @test MyDense(ones(3)) isa StridedVector
    @test MyDenseMat(ones(3, 3)) isa StridedMatrix
    L = SymbolicUtils.Const{SymReal}([a, 2a, 3a])
    for operand in (a * x, a .* x, L, A * x), expr in (dot(operand, y), dot(y, operand))
        for enabled in (true, false)
            f = eval(:((A, x, y, a) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => enabled)))))
            @test Base.invokelatest(f, 2Matrix{Float64}(I, 3, 3), [1.0, 2.0, 3.0], MyDense(ones(3)), 2.0) == 24.0
        end
    end
    for (expr, expected) in (((A * x)[2], 6.0), (dot(A * x, y), 18.0), (dot(y, A * x), 18.0))
        for enabled in (true, false)
            f = eval(:((A, x, y) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => enabled)))))
            @test Base.invokelatest(f, MyDenseMat(ones(3, 3)), ones(3), ones(3)) == expected
            @test Base.invokelatest(f, ones(3, 3), MyDense(ones(3)), ones(3)) == expected
        end
    end
    v = MyDense(ones(3))
    @test Code.static_array_operand(Val((3,)), v) === v
    @test !Code.dense_broadcast_arg(v)
end

@testset "constant Base callbacks retain allocation-free scalar codegen" begin
    @syms A[1:3, 1:3] x[1:3] y[1:3]
    Av, xv, yv = ones(3, 3), [0.1, 0.2, 0.3], ones(3)
    for operand in (tanh.(x), max.(x, y), inv.(x), cosh.(x), log1p.(x))
        for expr in (operand[2], dot(operand, y), (A * operand)[2])
            f = eval(:((A, x, y) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
            eager = eval(:((A, x, y) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => false)))))
            @test Base.invokelatest(f, Av, xv, yv) ≈ Base.invokelatest(eager, Av, xv, yv)
            Base.invokelatest(allocated, f, Av, xv, yv)
            @test Base.invokelatest(allocated, f, Av, xv, yv) == 0
        end
    end
end

@testset "static operand validation precedes emission" begin
    @syms A[1:3, 1:3] B[1:3, 1:3]
    ir = IRStructure{SymReal}()
    idx = SymbolicUtils.populate_ir!(ir, A .+ B)
    block = Expr(:block)
    cs = Code.CodegenState(block, block, ir, Dict{Any, Any}())
    @test !Code.accepts_static_operand(cs, idx)
    @test Code.static_operand_expr(cs, idx) === nothing
    @test isempty(block.args)
end

@testset "constant callable wrappers preserve broadcast callback counts" begin
    @syms x[1:3] y[1:3]
    wrappers = (
        cb -> cb ∘ identity,
        cb -> Base.Fix1(+, 0) ∘ cb,
        cb -> Base.Fix2((v, unused) -> cb(v), 0),
        cb -> Base.Fix1((unused, v) -> cb(v), 0),
    )
    for wrap in wrappers
        calls = Ref(0)
        cb = wrap(v -> (calls[] += 1))
        # Keep the wrapper itself as the constant broadcast function in the IR;
        # passing it as a runtime argument would already force materialization.
        bc = SymbolicUtils.Term{SymReal}(
            broadcast, [SymbolicUtils.Const{SymReal}(cb), x];
            type = Vector{Real}, shape = SymbolicUtils.shape(x)
        )
        for (expr, expected) in (((bc + y)[2], 3), (dot(bc, y), 6))
            results = []
            for enabled in (true, false)
                f = eval(:((x, y) -> $(Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => enabled)))))
                calls[] = 0
                push!(results, Base.invokelatest(f, ones(3), ones(Int, 3)))
                @test calls[] == 3
            end
            @test results[1] == results[2] == expected
        end
    end
end
