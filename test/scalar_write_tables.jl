using SymbolicUtils
using SymbolicUtils.Code
using SymbolicUtils.Code: IRStructure
using Test
import SymbolicUtils as SU

# The numeric constants among the single-element regions of an `ArrayMaker` are written
# from tables instead of with the other values.
@syms p[1:8]::Real vout[1:70]::Real mout[1:6, 1:8]::Real

returns(arr) = SU.Term{SymReal}(
    Returns, SU.ArgsT{SymReal}((arr,));
    type = SU.FnType{Tuple, Any, Returns{Any}}, shape = SU.ShapeVecT()
)
generate(out, expr; rewrites = Dict{Any, Any}()) =
    Code.fast_toexpr(Func([out, p], [], Code.with_allocator(returns(out), expr)), IRStructure{SymReal}(), rewrites)
# A vector written by one single-element region per element, and the same as a literal.
maker(elems; kwargs...) = generate(
    vout, SU.ArrayMaker{SymReal}([[k:k] for k in eachindex(elems)], Any[SU.Const{SymReal}([e]) for e in elems]); kwargs...
)
lit(elems; kwargs...) = generate(vout, SU.Const{SymReal}(elems); kwargs...)
without_tables() = Dict{Any, Any}(Code.SCALAR_WRITE_TABLES_KEY => false)
call(ex, args...) = Base.invokelatest(eval(ex), args...)
uses_tables(ex) = occursin(r"fill_constant_at!|set_constants!", string(ex))
# The calls `batched_setindex!(buffer, (indices...), values...)` in `ex`.
function batch_calls(ex, calls = Expr[])
    ex isa Expr || return calls
    ex.head === :call && ex.args[1] === Code.batched_setindex! && Meta.isexpr(ex.args[3], :tuple) && push!(calls, ex)
    foreach(arg -> batch_calls(arg, calls), ex.args)
    return calls
end
nbatches(ex) = length(batch_calls(ex))

pv = collect(1.0:8.0)

@testset "helpers" begin
    M = zeros(Float32, 2, 3)
    Code.fill_constant_at!(M, 1, [CartesianIndex(1, 2), CartesianIndex(2, 3)])
    Code.set_constants!(M, [7, 8], [CartesianIndex(2, 1), CartesianIndex(1, 3)])
    @test M == Float32[0 1 8; 7 0 1]
    # Converted for every index: mutable numbers stay distinct objects.
    big = Vector{BigFloat}(undef, 2)
    Code.fill_constant_at!(big, 1, [CartesianIndex(1), CartesianIndex(2)])
    @test big[1] == big[2] == 1 && big[1] !== big[2]
    Code.fill_constant_at!(big, 3, CartesianIndex{1}[])
    @test big[1] == 1
end

@testset "matrix with a background" begin
    # A zero background, then one region per entry: ones, minus ones, a repeated
    # constant, one-off constants of two types and non-constant values.
    entry(i, j) = (i + j) % 5 == 0 ? p[mod1(i + j, 8)] * 2 :
        j == 1 ? 1 : j == 2 ? -1 : j <= 5 ? 2.5 : j == 6 ? i : 0.25 * i
    entryv(i, j) = (i + j) % 5 == 0 ? pv[mod1(i + j, 8)] * 2 :
        j == 1 ? 1 : j == 2 ? -1 : j <= 5 ? 2.5 : j == 6 ? i : 0.25 * i
    nz = [(i, j) for j in 1:8 for i in 1:6 if j != 8]
    regions = vcat([[1:6, 1:8]], [[i:i, j:j] for (i, j) in nz])
    vals = vcat(
        Any[SU.Fill(SU.ShapeVecT((1:6, 1:8)))(SU.Const{SymReal}(0))],
        Any[SU.Const{SymReal}(reshape([entry(i, j)], 1, 1)) for (i, j) in nz]
    )
    ex = generate(mout, SU.ArrayMaker{SymReal}(regions, vals))
    str = string(ex)
    @test occursin("fill_constant_at!", str) && occursin("set_constants!", str)
    expected = [j == 8 ? 0.0 : entryv(i, j) for i in 1:6, j in 1:8]
    @test call(ex, fill(NaN, 6, 8), pv) == expected
    # Only the non-constant values are left to the batches, in the order of the memory.
    ndynamic = count(((i, j),) -> (i + j) % 5 == 0, nz)
    calls = batch_calls(ex)
    @test all(c -> length(c.args) - 3 == length(c.args[3].args) <= Code.BATCHED_SETINDEX_BATCH_SIZE, calls)
    cart = reduce(vcat, [c.args[3].args for c in calls])
    @test length(cart) == ndynamic && issorted(cart)
    @test length(calls) == cld(ndynamic, Code.BATCHED_SETINDEX_BATCH_SIZE)
    # The last call, and only that one, is inlined (see `emit_scalar_writes!`).
    inlined(x) = x isa Expr && ((x.head === :macrocall && x.args[1] == GlobalRef(Base, Symbol("@inline")) && x.args[end] in calls) + sum(inlined, x.args; init = 0))
    @test inlined(ex) == 1
    # Every value is converted to the element type, one element at a time.
    @test call(ex, fill(NaN32, 6, 8), pv) == Float32.(expected)
    res = call(ex, Matrix{BigFloat}(undef, 6, 8), pv)
    @test res == expected
    @test res[1, 3] == res[3, 3] == 2.5 && res[1, 3] !== res[3, 3]
    @test res[1, 1] == 1 && res[1, 2] == -1
    # The same without tables.
    ref = generate(mout, SU.ArrayMaker{SymReal}(regions, vals); rewrites = without_tables())
    @test !occursin("set_constants!", string(ref))
    @test call(ref, fill(NaN, 6, 8), pv) == expected
end

@testset "generated code does not grow with the number of constants" begin
    elems(n) = [i % 10 == 0 ? p[1] + i : i % 3 == 0 ? 2.5 : 0.25 * i for i in 1:n]
    @syms big[1:7000]::Real
    gen(n; kwargs...) = generate(
        big, SU.ArrayMaker{SymReal}([[k:k] for k in 1:n], Any[SU.Const{SymReal}([e]) for e in elems(n)]); kwargs...
    )
    small, large = gen(700), gen(7000)
    # One batch per `BATCHED_SETINDEX_BATCH_SIZE` non-constant values, nothing per constant.
    @test nbatches(small) == cld(70, Code.BATCHED_SETINDEX_BATCH_SIZE)
    @test nbatches(large) == cld(700, Code.BATCHED_SETINDEX_BATCH_SIZE)
    @test nbatches(gen(700; rewrites = without_tables())) == cld(699, Code.BATCHED_SETINDEX_BATCH_SIZE)
    buf = fill(NaN, 7000)
    call(large, buf, pv)
    @test buf == [i % 10 == 0 ? pv[1] + i : i % 3 == 0 ? 2.5 : 0.25 * i for i in 1:7000]
end

@testset "constants keep their identity" begin
    # Equal numbers of different types and zeros of both signs are different constants.
    consts = Any[0.0, -0.0, 0, NaN, 2.5, 2, 2.0, big"2.0"]
    elems = Any[i <= 64 ? consts[mod1(i, 8)] : p[1] + i for i in 1:70]
    ex = maker(elems)
    @test uses_tables(ex)
    buf = Vector{Any}(undef, 70)
    call(ex, buf, pv)
    @test all(buf[i] === consts[mod1(i, 8)] || (consts[mod1(i, 8)] isa BigFloat && buf[i] == 2) for i in 1:64)
    @test buf[65:70] == [pv[1] + i for i in 65:70]
    # Fewer constants than tables take are written with the other values.
    @test !uses_tables(maker(Any[i <= 5 ? 0.5 * i : p[1] + i for i in 1:70]))
end

@testset "what tables must not change" begin
    off = without_tables
    # Symbolic constants, as they are after building the elements symbolically.
    elems = [i % 4 == 0 ? p[mod1(i, 8)] + 0 : SU.Const{SymReal}(i % 3 == 0 ? 2.5 : 4) for i in 1:70]
    expected = [i % 4 == 0 ? pv[mod1(i, 8)] : i % 3 == 0 ? 2.5 : 4.0 for i in 1:70]
    for tables in (true, false)
        ex = maker(elems; rewrites = tables ? Dict{Any, Any}() : off())
        @test uses_tables(ex) == tables
        buf = fill(NaN, 70); call(ex, buf, pv)
        @test buf == expected
    end

    # A constant is written as it is: negating this one gives one.
    wrap = [i == 1 ? SU.Const{SymReal}(UInt8(255)) : i == 2 ? SU.Const{SymReal}(1) : p[mod1(i, 8)] + 0 for i in 1:20]
    for build in (lit, maker), rewrites in (Dict{Any, Any}(), off())
        buf = zeros(70); call(build(wrap; rewrites), buf, pv)
        @test buf[1] == 255 && buf[2] == 1
    end

    # `one` of the element type is evaluated once for all the ones, also below the
    # number of constants that tables take.
    few = [i == 1 || i == 2 ? 1 : i == 3 || i == 4 ? -1 : p[mod1(i, 8)] + 0 for i in 1:20]
    buf = Vector{BigFloat}(undef, 70); call(maker(few), buf, pv)
    @test buf[1] === buf[2] && buf[3] === buf[4] && buf[1] == 1 && buf[3] == -1

    # A hook on the left-hand sides sees every value.
    consts = [i == 1 ? p[1] + 0 : 2.5 + i for i in 1:40]
    @test occursin("set_constants!", string(maker(consts)))
    hook = Dict{Any, Any}(Code.LHS_HOOK_KEY => (cs, i, lhs) -> lhs)
    @test !occursin("set_constants!", string(maker(consts; rewrites = hook)))
end

@testset "array_literal is written in the order of its elements" begin
    # Its constants are not taken out of the order of the writes.
    elems = [i % 9 == 0 ? p[mod1(i, 8)] + 1 : i % 2 == 0 ? 7 : 0.5 * i for i in 1:40]
    ex = lit(elems)
    @test !uses_tables(ex)
    buf = fill(NaN, 70)
    call(ex, buf, pv)
    @test buf[1:40] == [i % 9 == 0 ? pv[mod1(i, 8)] + 1 : i % 2 == 0 ? 7 : 0.5 * i for i in 1:40]
    shared = [i == 1 ? p[1] + 0 : 2 for i in 1:20]
    parent = [0.0]
    call(lit(shared), view(parent, ones(Int, 20)), pv)
    @test parent[1] == 2

    # Every element is evaluated before the first write, so the output may alias an
    # input, also across what is one batch: element 70 reads element 1.
    @syms q[1:70]::Real
    ex = Code.fast_toexpr(
        Func([q], [], Code.with_allocator(returns(q), SU.Const{SymReal}([i == 70 ? q[1] + 0 : i == 1 ? q[70] + 0 : 42 for i in 1:70]))),
        IRStructure{SymReal}(), Dict{Any, Any}()
    )
    v = collect(1.0:70.0); call(ex, v)
    @test v[1] == 70 && v[70] == 1 && all(==(42), v[2:69])
end

@testset "a last batch of one value that is an array of indices" begin
    # With a buffer of `Any`, such a call must not be mistaken for one value written to
    # several indices.
    @syms q[1:17] qout[1:17]
    last_value = [CartesianIndex(1), CartesianIndex(2)]
    inputs = Any[collect(1:16); [last_value]]
    elems = [q[i] for i in 1:17]
    exprs = (
        SU.Const{SymReal}(elems),
        SU.ArrayMaker{SymReal}([[k:k] for k in 1:17], Any[SU.Const{SymReal}([e]) for e in elems]),
    )
    for expr in exprs
        ex = Code.fast_toexpr(
            Func([qout, q], [], Code.with_allocator(returns(qout), expr)), IRStructure{SymReal}(), Dict{Any, Any}()
        )
        @test nbatches(ex) == 2
        out = Vector{Any}(undef, 17)
        call(ex, out, inputs)
        @test out[1:16] == 1:16
        @test out[17] === last_value
    end
end

# With `EAGER_SCALAR_WRITES_KEY` values are written as soon as there are enough for a call.
@testset "eager scalar writes" begin
    @syms eout[1:120]::Real
    eager() = Dict{Any, Any}(Code.EAGER_SCALAR_WRITES_KEY => true)
    emaker(regions, vals; kwargs...) = generate(eout, SU.ArrayMaker{SymReal}(regions, vals); kwargs...)
    # The statements of the function, flattened.
    function statements(ex, out = Any[])
        if ex isa Expr && ex.head in (:block, :function, :macrocall, :let)
            foreach(arg -> statements(arg, out), ex.args)
        elseif ex isa Expr && ex.head in (:(=), :local)
            push!(out, ex)
            foreach(arg -> statements(arg, out), ex.args)
        end
        return out
    end
    # Whether a value is computed after the first call of `batched_setindex!`.
    function interleaved(ex)
        stmts = statements(ex)
        first_write = findfirst(s -> !isempty(batch_calls(s)), stmts)
        last_value = findlast(s -> s.head === :local, stmts)
        return first_write !== nothing && last_value !== nothing && first_write < last_value
    end
    inlined(ex) = ex isa Expr ? (ex.head === :macrocall && ex.args[1] == GlobalRef(Base, Symbol("@inline"))) + sum(inlined, ex.args; init = 0) : 0
    written(ex) = reduce(vcat, [c.args[3].args for c in batch_calls(ex)])

    elems = [i % 5 == 0 ? SU.Const{SymReal}(i % 2 == 0 ? 2.5 : 4) : p[mod1(i, 8)] * i + 0 for i in 1:120]
    expected = [i % 5 == 0 ? (i % 2 == 0 ? 2.5 : 4.0) : pv[mod1(i, 8)] * i for i in 1:120]
    regions = [[k:k] for k in 1:120]
    vals = Any[SU.Const{SymReal}([e]) for e in elems]
    deferred, eagerly = emaker(regions, vals), emaker(regions, vals; rewrites = eager())
    @test !interleaved(deferred) && interleaved(eagerly)
    # The same calls with the same indices, and one of them inlined.
    @test nbatches(eagerly) == nbatches(deferred) == cld(96, Code.BATCHED_SETINDEX_BATCH_SIZE)
    @test sort!(written(eagerly)) == sort!(written(deferred))
    @test inlined(eagerly) == 1 && inlined(deferred) == 1
    # The values arrive in the order of the memory, and are written in it.
    @test issorted(written(eagerly))
    # The constants are still written from tables.
    @test uses_tables(eagerly)
    for ex in (deferred, eagerly)
        buf = fill(NaN, 120); call(ex, buf, pv)
        @test buf == expected
    end

    # A region written again later: the later value is the one that stays, whether the
    # earlier one was written already or not.
    again = vcat(regions, [[3:3], [7:7], [118:118]])
    again_vals = vcat(vals, Any[SU.Const{SymReal}([p[1] + 100]), SU.Const{SymReal}([9]), SU.Const{SymReal}([p[2] + 200])])
    again_expected = copy(expected); again_expected[3] = pv[1] + 100; again_expected[7] = 9; again_expected[118] = pv[2] + 200
    for rewrites in (Dict{Any, Any}(), eager())
        buf = fill(NaN, 120); call(emaker(again, again_vals; rewrites), buf, pv)
        @test buf == again_expected
    end

    # A block written in the middle: the scalars before it are written before it.
    @syms blk[1:10]::Real
    mixed = vcat(regions[1:60], [[31:40]], regions[61:120])
    mixed_vals = vcat(vals[1:60], Any[blk], vals[61:120])
    mixed_expected = copy(expected); mixed_expected[31:40] .= 1:10
    for rewrites in (Dict{Any, Any}(), eager())
        ex = Code.fast_toexpr(
            Func([eout, p, blk], [], Code.with_allocator(returns(eout), SU.ArrayMaker{SymReal}(mixed, mixed_vals))), IRStructure{SymReal}(), rewrites
        )
        buf = fill(NaN, 120); call(ex, buf, pv, collect(1.0:10.0))
        @test buf == mixed_expected
    end

    # Fewer values in variables than a call takes: all of them are written at the end.
    few = [i < Code.BATCHED_SETINDEX_BATCH_SIZE ? p[mod1(i, 8)] + i : SU.Const{SymReal}(0.5 * i) for i in 1:40]
    ex = emaker(regions[1:40], Any[SU.Const{SymReal}([e]) for e in few]; rewrites = eager())
    @test !interleaved(ex) && nbatches(ex) == 1
    buf = fill(NaN, 120); call(ex, buf, pv)
    @test buf[1:40] == [i < Code.BATCHED_SETINDEX_BATCH_SIZE ? pv[mod1(i, 8)] + i : 0.5 * i for i in 1:40]

    # An `array_literal` is not affected.
    @test string(lit(elems[1:70]; rewrites = eager())) == string(lit(elems[1:70]))
end
