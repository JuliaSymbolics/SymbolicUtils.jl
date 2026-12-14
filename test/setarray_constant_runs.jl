using SymbolicUtils, SymbolicUtils.Code, Test
using SymbolicUtils: Const

function compile_setarray(ex)
    fn = eval(ex)
    return (args...) -> Base.invokelatest(fn, args...)
end

mutable struct CountedNumber <: Number
    n::Int
end
SymbolicUtils.unwrap(c::CountedNumber) = (c.n += 1)

struct BareIterator end
Base.iterate(::BareIterator, i = 1) = i > 9 ? nothing : (0, i + 1)

# A destination that records every store.
struct LoggingVector <: AbstractVector{Any}
    log::Vector{Tuple{Int, Any}}
end
Base.size(::LoggingVector) = (100,)
Base.setindex!(v::LoggingVector, value, i::Int) = (push!(v.log, (i, value)); v)

struct StoreTestNumber <: Number
    value
end
SymbolicUtils.unwrap(n::StoreTestNumber) = n.value

all_nodes(ex, acc = Expr[]) = ex isa Expr ? (push!(acc, ex); foreach(arg -> all_nodes(arg, acc), ex.args); acc) : acc

function count_nodes(predicate, ex)
    ex isa Expr || return 0
    return predicate(ex) + sum(arg -> count_nodes(predicate, arg), ex.args; init = 0)
end

direct_stores(ex) = count_nodes(ex) do node
    Meta.isexpr(node, :(=)) && Meta.isexpr(node.args[1], :ref)
end
run_calls(ex) = count_nodes(ex) do node
    Meta.isexpr(node, :call) && node.args[1] in (Code.setarray_constant_run!, Code.setarray_constant_fill!)
end

@testset "SetArray constant runs" begin
    @syms a x
    function generate(elems; inbounds = false, return_arr = true, hook = nothing)
        rewrites = Dict{Any, Any}()
        isnothing(hook) || (rewrites[Code.LHS_HOOK_KEY] = hook)
        fn = Func([a, x], [], SetArray(inbounds, a, elems, return_arr))
        return Code.fast_toexpr(fn, IRStructure{SymReal}(), rewrites)
    end
    identity_hook = (_, _, lhs) -> lhs

    @testset "Emitted statements" begin
        for n in (32, 1024), zero_value in (0, Const{SymReal}(0))
            ex = generate(fill(zero_value, n))
            @test direct_stores(ex) == 0
            @test run_calls(ex) == 1
            # Bound the literal RHS declarations as well as the stores.
            @test count_nodes(node -> Meta.isexpr(node, :(=)), ex) < 10
        end
        @test direct_stores(generate(fill(0, 3))) == 3
        seen = []
        hook = (_, _, lhs) -> (push!(seen, lhs); lhs)
        ex = generate(fill(0, 32); hook)
        @test count(lhs -> Meta.isexpr(lhs, :ref), seen) == direct_stores(ex) == 32
        @test run_calls(ex) == 0

        elems = (i % 10 == 0 ? x : 0 for i in 1:10000)
        ex = generate(elems; inbounds = true)
        @test direct_stores(ex) == run_calls(ex) == 1000
        dest = fill(-1, 10000)
        @test compile_setarray(ex)(dest, 3) === dest
        @test dest == [i % 10 == 0 ? 3 : 0 for i in eachindex(dest)]
    end

    @testset "Per-store conversion and identity" begin
        first_big, second_big = BigFloat(1), BigFloat(1)
        # A run holds values of one type: one table for each of the first five groups, and
        # the last two values are stored directly.
        elems = Any[
            fill(1, 8); fill(1.0, 8); fill(1 // 3, 8); fill(true, 8);
            first_big; second_big; first_big; fill(second_big, 5); 1; -0.0
        ]
        ex = generate(elems)
        @test run_calls(ex) == 5
        @test direct_stores(ex) == 2
        compressed = compile_setarray(ex)
        direct = compile_setarray(generate(elems; hook = identity_hook))
        for T in (Float64, BigFloat, Any)
            result = compressed(Vector{T}(undef, length(elems)), 0)
            reference = direct(similar(result), 0)
            @test isequal(result, reference)
            @test typeof.(result) == typeof.(reference)
            @test all((result[i] === elems[i]) == (reference[i] === elems[i]) for i in eachindex(elems))
            @test all(
                (result[i] === result[j]) == (reference[i] === reference[j])
                    for i in eachindex(elems), j in eachindex(elems)
            )
        end
    end

    @testset "Aliasing and evaluation order" begin
        elems = Any[fill(1, 9); x; fill(2, 9)]
        for (entries, indices) in (
                (elems, ones(Int, length(elems))),
                ([AtIndex(1, v) for v in elems], [1]),
            )
            compressed = compile_setarray(generate(entries; return_arr = false))
            direct = compile_setarray(generate(entries; hook = identity_hook))
            result, reference = [0], [0]
            @test compressed(view(result, indices), 3) === nothing
            direct(view(reference, indices), 3)
            @test result == reference == [2]
        end

        @syms buffer[1:10]
        entries = Any[fill(0, 9); buffer[1]]
        ex = Code.fast_toexpr(Func([buffer], [], SetArray(false, buffer, entries)), IRStructure{SymReal}(), Dict())
        dest = fill(42, 10)
        compile_setarray(ex)(dest)
        @test dest == [zeros(Int, 9); 42]
    end

    @testset "Indices and run boundaries" begin
        entries = Any[AtIndex(CartesianIndex(2, 3), 1); 2:9; AtIndex(x, 91); fill(3, 9)]
        ex = generate(entries)
        # The index of another type is not part of the run that follows it.
        @test run_calls(ex) == 2
        @test direct_stores(ex) == 2
        dest = zeros(Int, 4, 5)
        compile_setarray(ex)(dest, CartesianIndex(4, 5))
        reference = zeros(Int, 4, 5)
        compile_setarray(generate(entries; hook = identity_hook))(reference, CartesianIndex(4, 5))
        @test dest == reference
        @test dest[2, 3] == 1

        # The first bad index interrupts the run, leaving later valid stores undone.
        entries = [AtIndex(i, i) for i in (3, 1, 2, 5, 4, 1, 2, 3)]
        dest = zeros(Int, 4)
        @test_throws BoundsError compile_setarray(generate(entries))(dest, 0)
        @test dest == [1, 2, 3, 0]

        entries = Any[fill(1, 8); Const{SymReal}("literal"); StoreTestNumber(x); fill(2, 8)]
        ex = generate(entries)
        @test run_calls(ex) == 2
        @test direct_stores(ex) == 2
        @test compile_setarray(ex)(Vector{Any}(undef, 18), 42)[9:10] == ["literal", 42]
    end

    @testset "What is lowered stays the same" begin
        # A constant of a run is still lowered, so it is in the `IRStructure` and the
        # names of what is generated after it are the ones they were.
        c = Const{SymReal}(29)
        ir = IRStructure{SymReal}()
        fn = Func([a, x], [], SetArray(false, a, fill(c, 8), true))
        Code.fast_toexpr(fn, ir, Dict{Any, Any}())
        @test haskey(ir, c)
        names(ex) = sort!(unique!(String[string(node.args[1]) for node in all_nodes(ex) if Meta.isexpr(node, :(=)) && node.args[1] isa Symbol]))
        for elems in (Any[fill(Const{SymReal}(0), 8); x; x + 1], Any[fill(0, 8); x; x + 1])
            compressed, direct = generate(elems), generate(elems; hook = identity_hook)
            @test run_calls(compressed) == 1
            @test last(names(compressed)) == last(names(direct))
        end

        # `unwrap` is called once for a value, as before.
        counted = CountedNumber(0)
        compile_setarray(generate(Any[counted]))(zeros(Int, 1), 0)
        @test counted.n == 1

        # A hook that only exists once the elements were iterated is given every store.
        rewrites = Dict{Any, Any}()
        hook = (_, _, lhs) -> Meta.isexpr(lhs, :ref) ? Expr(:ref, lhs.args[1], 1) : lhs
        elems = ((i == 9 && (rewrites[Code.LHS_HOOK_KEY] = hook); i) for i in 1:9)
        ex = Code.fast_toexpr(Func([a, x], [], SetArray(false, a, elems, true)), IRStructure{SymReal}(), rewrites)
        @test compile_setarray(ex)(zeros(Int, 9), 0) == [9; zeros(Int, 8)]
        # A hook that is `nothing` is no hook.
        @test run_calls(generate(fill(0, 8); hook = nothing)) == 1
    end

    @testset "Every store happens, in order" begin
        log = Tuple{Int, Any}[]
        dest = LoggingVector(log)
        entries = Any[[AtIndex(1, j) for j in 1:8]; AtIndex(2, x); [AtIndex(3, 2.5) for _ in 1:8]; 4:12]
        ex = generate(entries)
        @test run_calls(ex) == 3
        compile_setarray(ex)(dest, 7)
        @test log == [[(1, j) for j in 1:8]; (2, 7); [(3, 2.5) for _ in 1:8]; [(17 + j, 3 + j) for j in 1:9]]

        # A conversion that fails interrupts the run where it would have before.
        dest = fill(Int8(-1), 8)
        @test_throws InexactError compile_setarray(generate([1, 2, 3, 128, 5, 6, 7, 8]))(dest, 0)
        @test dest == [1, 2, 3, -1, -1, -1, -1, -1]

        # An index read from the destination is read before the first store.
        @syms b[1:9]
        entries = Any[fill(1, 8); AtIndex(b[1], 99)]
        ex = Code.fast_toexpr(Func([b], [], SetArray(false, b, entries)), IRStructure{SymReal}(), Dict())
        dest = fill(9, 9)
        compile_setarray(ex)(dest)
        @test dest == [fill(1, 8); 99]
    end

    @testset "Forms of a run" begin
        fills(ex) = count_nodes(node -> Meta.isexpr(node, :call) && node.args[1] === Code.setarray_constant_fill!, ex)
        args(ex) = [node.args[3:4] for node in all_nodes(ex) if Meta.isexpr(node, :call) && node.args[1] in (Code.setarray_constant_run!, Code.setarray_constant_fill!)]
        # One value at consecutive indices: a range and the value.
        ex = generate(fill(0.0, 20))
        @test only(args(ex)) == [1:20, 0.0]
        # One value at other indices.
        ex = generate([AtIndex(2i, 1) for i in 1:10])
        @test only(args(ex)) == [collect(2:2:20), 1]
        # Several values.
        ex = generate(collect(1.0:10.0))
        @test fills(ex) == 0 && only(args(ex)) == [1:10, collect(1.0:10.0)]
        # Indices that wrap around are not a range.
        ex = generate([AtIndex(typemax(Int) + i, 1) for i in 0:7])
        @test only(args(ex))[1] isa Vector{Int}
        @test_throws BoundsError compile_setarray(ex)(Int[], 0)
        # The elements only have to be iterable.
        ex = generate(BareIterator())
        @test only(args(ex)) == [1:9, 0]
        # -0.0 and 0.0 are not one value.
        ex = generate([iseven(i) ? 0.0 : -0.0 for i in 1:10])
        @test fills(ex) == 0
        dest = ones(10); compile_setarray(ex)(dest, 0)
        @test all(i -> dest[i] === (iseven(i) ? 0.0 : -0.0), 1:10)
    end
end
