using LinearAlgebra: Diagonal
using SparseArrays: sparse
using SymbolicUtils, Test
using SymbolicUtils: arguments, Const, IRStructure, IRStructureSearchBuffer, IRSubstituter, iscall, isconst, operation, scalarize, search_variables, shape,
    ifelse_branching, populate_ir!, replace_node!, search_variables!, Sym, SymReal, ShapeVecT, unwrap_const
using SymbolicUtils.Code: Assignment, AtIndex, DestructuredArgs, Func, Let, MakeArray, MakeTuple, SetArray, cse, fast_toexpr, toexpr, topological_sort

struct WrappedFloat <: Real
    value::Float64
end
Base.hash(a::WrappedFloat, h::UInt) = hash(a.value, h)
Base.isequal(a::WrappedFloat, b::WrappedFloat) = isequal(a.value, b.value)
Base.:(==)(a::WrappedFloat, b::WrappedFloat) = a.value == b.value
Base.zero(::Type{WrappedFloat}) = WrappedFloat(0.0)
Base.:*(a::WrappedFloat, b::Float64) = WrappedFloat(a.value * b)
Base.:+(a::WrappedFloat, b::WrappedFloat) = WrappedFloat(a.value + b.value)
Base.muladd(a::WrappedFloat, b::Float64, c::WrappedFloat) = WrappedFloat(muladd(a.value, b, c.value))

struct NamedScale <: Real
    name::Symbol
    value::Float64
end
Base.hash(a::NamedScale, h::UInt) = hash(a.value, h)
Base.isequal(a::NamedScale, b::NamedScale) = isequal(a.value, b.value)
Base.:(==)(a::NamedScale, b::NamedScale) = a.value == b.value
Base.:*(a::Float64, b::NamedScale) = a * b.value
Base.muladd(a::Float64, b::NamedScale, c::Float64) = muladd(a, b.value, c)
Base.iszero(a::NamedScale) = iszero(a.value)

# Shares storage with `data` without reporting it to `Base.mightalias`.
struct HiddenAlias <: AbstractMatrix{Float64}
    data::Matrix{Float64}
end
Base.size(a::HiddenAlias) = size(a.data)
Base.getindex(a::HiddenAlias, i::Int) = a.data[i]
Base.setindex!(a::HiddenAlias, v, i::Int) = (a.data[i] = v)

struct WritingMatrix <: AbstractMatrix{Float64}
    target::Matrix{Float64}
end
Base.size(::WritingMatrix) = (1, 1)
function Base.getindex(writer::WritingMatrix, ::Int, ::Int)
    writer.target[2, 1] = 4.0
    return 0.0
end

@testset "Scalarizing slices expands their parent array operations" begin
    indexed_entries(entry) = Set(search_variables(entry; is_atomic = z -> iscall(z) && operation(z) === getindex))
    for (S, P) in ((1, 1), (1, 3), (2, 1), (2, 3))
        @syms x[1:S, 1:1]::Float64 y[1:S, 1:P]::Float64
        replicated = x * ones(1, P)
        residual = replicated[:, 1:1] - y[:, 1:1]
        result = scalarize(residual)
        @test size(result) == (S, 1)
        for s in 1:S
            @test indexed_entries(result[s, 1]) == Set((x[s, 1], y[s, 1]))
        end
        @test isequal(scalarize(result), result)
        @test isequal(
            scalarize(replicated[:, 1:1], Val(true)),
            [replicated[s, 1] for s in 1:S, _ in 1:1]
        )
        product = replicated[:, 1:1] .* replicated[:, P:P]
        entries = scalarize(product)
        values = reshape(Float64.(1:S), S, 1)
        rules = Dict(x => values)
        @test size(entries) == (S, 1)
        for s in 1:S
            @test indexed_entries(entries[s, 1]) == Set((x[s, 1],))
            @test unwrap_const(substitute(entries[s, 1], rules; fold = Val(true))) === values[s, 1]^2
        end
    end
end

@testset "Replicated slice bindings and allocation" begin
    codegens = (toexpr, f -> fast_toexpr(f, IRStructure{SymReal}(), Dict{Any, Any}()))

    @testset "Bindings discovered from a scalar residual" begin
        function check_residual(::Type{T}, project = false) where {T}
            width = project ? 2 : 1
            @syms X[1:2, 1:width]::T Y[1:2, 1:3]::T
            column = project ? X[:, 1:1] : X
            entry = scalarize((column * ones(1, 3))[:, 2:2] - Y[:, 2:2])[1, 1]
            x = project ? [4.0 6.0; 5.0 7.0] : [4.0; 5.0;;]
            values = Dict(X[1, 1] => 4.0, X => x, Y[1, 2] => 1.0)
            expected = Set((X[1, 1], Y[1, 2]))
            ir = IRStructure{SymReal}()
            ir_vars = empty(expected)
            search_variables!(ir_vars, ir, entry)
            for variables in (search_variables(entry), ir_vars)
                @test Set(variables) == expected
                inputs = collect(variables)
                args = map(v -> values[v], inputs)
                rules = Dict(zip(inputs, args))
                @test unwrap_const(substitute(entry, rules; fold = Val(true))) === 3.0
                ir_rules = Dict(v => Const{SymReal}(rules[v]) for v in inputs)
                @test unwrap_const(IRSubstituter{true}(ir, ir_rules)(entry)) === 3.0
                f = Func([DestructuredArgs(inputs)], [], entry)
                for generate in codegens
                    @test Base.invokelatest(eval(generate(f)), args) === 3.0
                end
                staged = substitute(entry, rules)
                @test unwrap_const(substitute(staged, empty(rules); fold = Val(true))) === 3.0
                ir_staged = IRSubstituter{false}(ir, ir_rules)(entry)
                @test unwrap_const(IRSubstituter{true}(ir, empty(ir_rules))(ir_staged)) === 3.0
            end
            inputs = [X[1, 1], X, Y[1, 2]]
            args = [40.0, values[X], 1.0]
            @test unwrap_const(substitute(entry, Dict(zip(inputs, args)); fold = Val(true))) === 3.0
            f = Func([DestructuredArgs(inputs)], [], entry)
            for generate in codegens
                @test Base.invokelatest(eval(generate(f)), args) === 3.0
            end
        end

        check_residual(Float64)
        for T in (Real, Number), project in (false, true)
            check_residual(T, project)
        end

        @syms X[1:2, 1:1] Y[1:2, 1:3]
        entry = scalarize((X * ones(1, 3))[:, 2:2] - Y[:, 2:2])[1, 1]
        inputs = [X[1, 1], Y[1, 2]]
        @test Set(search_variables(entry)) == Set(inputs)
        row = ones(1, 3)
        for x in (4.0, 4.0f0, 4, true, big(4.0), 2 // 1, -0.0, 1.0 - 2.0im, WrappedFloat(4.0))
            expected = (fill(x, 1, 1) * row)[1, 2]
            product = scalarize((X * row)[:, 2:2])[1, 1]
            @test isequal(unwrap_const(substitute(product, Dict(X[1, 1] => x); fold = Val(true))), expected)
            for body in (product, cse(product)), generate in codegens
                actual = Base.invokelatest(eval(generate(Func([X[1, 1]], [], body))), x)
                @test isequal(actual, expected) && typeof(actual) === typeof(expected)
            end
        end
        f = Func(inputs, [], cse([entry]))
        @test Base.invokelatest(eval(toexpr(f)), 4.0, 1.0) == [3.0]
    end

    @testset "Replication follows ordered assignments" begin
        @syms X[1:2, 1:1]::Float64 Y[1:2, 1:1]::Float64 saved updated take_product::Bool
        entries = scalarize((X * ones(1, 3))[:, 2:3])
        for generate in codegens
            result = [saved, entries[2, 2]]
            save = Assignment(saved, entries[1, 1])
            rebind = Let([save, Assignment(X, Y)], result, false)
            rhs = Let([save, Assignment(X, Y), Assignment(updated, entries[2, 2])], [saved, updated], false)
            mutate = Let([save, Assignment(updated, term(setindex!, X, 4.0, 2, 1; type = Matrix{Float64}))], result, false)
            x = view([1.0; 2.0;;], :, :)
            y = view([3.0; 4.0;;], :, :)
            @test Base.invokelatest(eval(generate(Func([X, Y], [], rebind))), x, y) == [1.0, 4.0]
            @test Base.invokelatest(eval(generate(Func([X, Y], [], rhs))), x, y) == [1.0, 4.0]
            @test Base.invokelatest(eval(generate(Func([X], [], mutate))), x) == [1.0, 4.0]

            choice = ifelse_branching(take_product, entries[1, 1], 0.0)
            lazy = Let([Assignment(saved, choice)], saved, false)
            f = eval(generate(Func([X, take_product], [], lazy)))
            incompatible_column = view(ones(2, 2), :, :)
            @test Base.invokelatest(f, incompatible_column, false) === 0.0
            @test_throws DimensionMismatch Base.invokelatest(f, incompatible_column, true)
        end
    end

    @testset "Replication follows writes inside a result" begin
        @syms X[1:2, 1:1]::Float64 Y[1:2, 1:1]::Float64 take_write::Bool
        entries = scalarize((X * ones(1, 3))[:, 2:3])
        first_entry, last_entry = entries[1, 1], entries[2, 2]
        update = SetArray(false, X, [AtIndex(2, first_entry), AtIndex(1, last_entry)], true)
        update! = eval(toexpr(Func([X], [], update)))
        @test vec(Base.invokelatest(update!, view([1.0; 2.0;;], :, :))) == [1.0, 1.0]

        rebind = Let([Assignment(X, Y)], 0.0, false)
        result = MakeArray([first_entry, rebind, last_entry], Array)
        f = eval(toexpr(Func([X, Y], [], result)))
        x = view([1.0; 2.0;;], :, :)
        y = view([3.0; 4.0;;], :, :)
        @test Base.invokelatest(f, x, y) == [1.0, 0.0, 4.0]

        write = term(setindex!, X, 4.0, 2, 1; type = Matrix{Float64})
        choice = ifelse_branching(take_write, term(getindex, write, 2, 1; type = Float64), 0.0)
        result = MakeArray([first_entry, choice, last_entry], Array)
        f = eval(toexpr(Func([X, take_write], [], result)))
        @test Base.invokelatest(f, x, false) == [1.0, 0.0, 2.0]
        @test Base.invokelatest(f, x, true) == [1.0, 4.0, 4.0]
    end

    @testset "Replication follows reads inside a result" begin
        @syms X[1:2, 1:1]::Float64 W[1:1, 1:1]::Float64
        entries = scalarize((X * ones(1, 3))[:, 2:3])
        result = MakeTuple((entries[1, 1], W[1, 1], entries[2, 2]))
        for body in (result, cse(result)), wrap in (identity, x -> view(x, :, :))
            f = eval(toexpr(Func([X, W], [], body)))
            input = [1.0; 2.0;;]
            @test Base.invokelatest(f, wrap(input), WritingMatrix(input)) === (1.0, 0.0, 4.0)
            @test input == [1.0; 4.0;;]
        end
    end

    @testset "Shared products follow writes and rebinding" begin
        @syms X[1:2, 1:1]::Float64 Y[1:2, 1:1]::Float64 saved take_write::Bool
        entries = scalarize((X * ones(1, 3))[:, 2:3])
        first_entry, last_entry = entries[1, 1], entries[2, 2]
        write = term(setindex!, X, 4.0, 2, 1; type = Matrix{Float64})
        written = term(getindex, write, 2, 1; type = Float64)
        rebind = Let([Assignment(X, Y)], 0.0, false)
        choice = ifelse_branching(take_write, written, 0.0)
        ordered(pairs...) = Let([Assignment(saved, first_entry), pairs...], [saved, last_entry], false)
        fill_x = SetArray(false, X, [AtIndex(2, first_entry), AtIndex(1, last_entry)], true)
        for (body, expected) in (
                (ordered(Assignment(X, Y)), [1.0, 4.0]),
                (ordered(Assignment(:written, write)), [1.0, 4.0]),
                (ordered(Assignment(:written, SetArray(false, X, [AtIndex(2, 4.0)]))), [1.0, 4.0]),
                (MakeArray([first_entry, rebind, last_entry], Array), [1.0, 0.0, 4.0]),
                (MakeArray([first_entry + 1, choice, last_entry + 1], Array), [2.0, 4.0, 5.0]),
                (MakeArray([first_entry + 1, written, last_entry + 1], Array), [2.0, 4.0, 5.0]),
                (fill_x, [1.0; 1.0;;]),
            )
            f = eval(toexpr(Func([X, Y, take_write], [], cse(body))))
            x, y = view([1.0; 2.0;;], :, :), view([3.0; 4.0;;], :, :)
            @test Base.invokelatest(f, x, y, true) == expected
        end

        @test isequal(arguments(last(topological_sort(last_entry)).rhs)[1], last_entry)

        lazy = cse(ifelse_branching(take_write, first_entry, 0.0))
        f = eval(toexpr(Func([X, take_write], [], lazy)))
        incompatible_column = view(ones(2, 2), :, :)
        @test Base.invokelatest(f, incompatible_column, false) === 0.0
        @test_throws DimensionMismatch Base.invokelatest(f, incompatible_column, true)
    end

    @testset "Repeated CSE keeps shared entries" begin
        @syms X[1:2, 1:1]::Float64
        row = ones(1, 3)
        entries = scalarize((X * row)[:, 2:3])
        input = view([1.0; 2.0;;], :, :)
        native = input * row
        for (result, expected) in (
                (entries[1, 1], native[1, 2]),
                ([entries[1, 1], entries[2, 2]], [native[1, 2], native[2, 3]]),
            )
            f = Func([X], [], cse(cse(result)))
            for generate in codegens
                actual = Base.invokelatest(eval(generate(f)), input)
                @test actual == expected
                @test typeof(actual) === typeof(expected)
            end
        end
    end

    @testset "CSE keeps stores through an aliased view ordered" begin
        @syms X[1:2, 1:1]::Float64 O[1:2, 1:1]::Float64
        entries = scalarize((X * ones(1, 3))[:, 2:3])
        writes = SetArray(false, O, [AtIndex(2, entries[1, 1]), AtIndex(1, entries[2, 2])], true)
        f = eval(toexpr(Func([O, X], [], cse(writes))))
        backing = [1.0; 2.0;;]
        @test Base.invokelatest(f, backing, view(backing, :, :)) == [1.0; 1.0;;]
        @test backing == [1.0; 1.0;;]

        backing = [1.0; 2.0;;]
        Base.invokelatest(f, HiddenAlias(backing), view(backing, :, :))
        @test backing == [1.0; 1.0;;]
    end

    @testset "CSE keeps stores ordered when only a slice parent or the row is aliased" begin
        @syms X[1:2, 1:2]::Float64 R[1:1, 1:3]::Float64 O[1:2, 1:3]::Float64
        row = ones(1, 3)
        sliced = scalarize((X[:, 1:1] * row)[:, 2:3])
        symbolic_row = map(e -> substitute(e, Dict(Const{SymReal}(row) => R); fold = Val(false)), sliced)
        stores(entries, i, j) = SetArray(false, O, [AtIndex(i, entries[1, 1]), AtIndex(j, entries[2, 2])])
        twice = Let([Assignment(:first, stores(sliced, 2, 1)), Assignment(:second, stores(sliced, 2, 1))], O, false)
        apart(backing) = (view(copy(backing), :, :), view([1.0 3.0 4.0], :, :))
        column_alias(backing) = (view(backing, :, :), ones(1, 3))
        row_alias(backing) = (view(copy(backing), :, :), view(backing, 1:1, :))
        for (body, bind, expected) in (
                (stores(sliced, 2, 1), column_alias, [1.0 3.0 4.0; 1.0 5.0 6.0]),
                (twice, column_alias, [1.0 3.0 4.0; 1.0 5.0 6.0]),
                (stores(symbolic_row, 5, 1), row_alias, [6.0 3.0 3.0; 2.0 5.0 6.0]),
                (stores(symbolic_row, 5, 1), apart, [8.0 3.0 3.0; 2.0 5.0 6.0]),
            )
            for optimize in (identity, cse)
                f = eval(toexpr(Func([O, X, R], [], optimize(body))))
                backing = [1.0 3.0 4.0; 2.0 5.0 6.0]
                Base.invokelatest(f, backing, bind(backing)...)
                @test backing == expected
            end
        end
    end

    @testset "Bindings discovered after replacing a replication column" begin
        for (width, T, replace_selector) in ((1, Real, false), (2, Real, false), (2, Float64, false), (2, Float64, true))
            @syms X[1:2, 1:width]::Float64 S[1:2, 1:width]::T Y[1:2, 1:3]::Float64
            column = width == 1 ? X : X[:, 1:1]
            row = ones(1, 3)
            entry = scalarize((column * row)[:, 2:2] - Y[:, 2:2])[1, 1]
            ir = IRStructure{SymReal}()
            populate_ir!(ir, entry)
            if replace_selector
                replace_node!(ir, Const{SymReal}(1:1), Const{SymReal}(2:2))
                source, col = X, 2:2
            else
                replace_node!(ir, X, S)
                source, col = S, 1:1
            end
            vars = Set{typeof(X)}()
            search_variables!(vars, ir, entry)
            y = Y[1, 2]
            @test vars == Set((source, y))
            matrix = replace_selector ? [2.0 4.0; 3.0 5.0] : fill(4.0, 2, width)
            values = Dict(source => matrix, X[1, 1] => 2.0, y => 1.0)
            inputs = collect(vars)
            f = Func([DestructuredArgs(inputs)], [], entry)
            expr = fast_toexpr(f, ir, Dict{Any, Any}(:sort_addmul => false))
            @test Base.invokelatest(eval(expr), map(v -> values[v], inputs)) === (matrix[:, col] * row)[1, 2] - values[y] === 3.0
        end
    end

    @testset "Substituted scalar projections use live bindings" begin
        @syms A[1:2, 1:2]::Float64 P[1:2, 1:1]::Float64 B[1:2, 1:3]::Float64 s::Float64
        column = A[:, 1:1]
        row = ones(1, 3)
        entry = scalarize((column * row)[:, 2:2] - B[:, 2:2])[1, 1]
        p = [4.0; 5.0;;]
        a = [2.0 6.0; 4.0 7.0]
        b = B[1, 2]
        expected = (p * row)[1, 2] - 1.0
        for (from, to, wanted, bindings) in (
                (column, P, Set((P[1, 1], b)), Dict(P[1, 1] => p[1, 1], P => p, A[1, 1] => a[1, 1], b => 1.0)),
                (A[1, 1], 4.0, Set((b,)), Dict(A => a, b => 1.0)),
                (A[1, 1], 2s, Set((s, b)), Dict(A => a, s => 2.0, b => 1.0)),
                (1, 2, Set((A[2, 1], B[2, 2])), Dict(A[2, 1] => a[2, 1], A[2, 2] => a[2, 2], A => a, B[2, 2] => 1.0)),
            )
            ir = IRStructure{SymReal}()
            rules = Dict(Const{SymReal}(from) => Const{SymReal}(to))
            for staged in (
                    substitute(entry, rules; fold = Val(false)),
                    IRSubstituter{false}(ir, rules)(entry),
                )
                ir_vars = empty(wanted)
                search_variables!(ir_vars, ir, staged)
                for vars in (search_variables(staged), ir_vars)
                    @test Set(vars) == wanted
                    inputs = collect(vars)
                    args = map(v -> bindings[v], inputs)
                    @test unwrap_const(substitute(staged, Dict(zip(inputs, args)); fold = Val(true))) === expected === 3.0
                    f = Func([DestructuredArgs(inputs)], [], staged)
                    for generate in codegens
                        @test Base.invokelatest(eval(generate(f)), args) === expected
                    end
                end
            end
        end
    end

    @testset "Reused IR search reaches live slice operands" begin
        @syms R[1:2, 1:2]::Float64 B[1:2, 1:3]::Float64 selector::UnitRange{Int}
        column = term(getindex, R, Colon(), 1:1; type = Matrix{Float64}, shape = ShapeVecT((1:2, 1:1)))
        first_root = term(tuple, column, R[1, 1]; type = Tuple{Matrix{Float64}, Float64})
        residual = scalarize((column * ones(1, 3))[:, 2:2] - B[:, 2:2])[1, 1]
        ir = IRStructure{SymReal}()
        populate_ir!(ir, first_root)
        populate_ir!(ir, residual)
        replace_node!(ir, Const{SymReal}(1:1), selector)

        first_vars = Set{typeof(R)}()
        residual_vars = empty(first_vars)
        search_variables!(first_vars, ir, first_root)
        search_variables!(residual_vars, ir, residual)
        @test first_vars == Set((column, R[1, 1]))
        combined = IRStructureSearchBuffer(ir, empty(first_vars))
        search_variables!(combined, first_root)
        search_variables!(combined, residual)
        @test Set(combined) == union(first_vars, residual_vars)
        @test R in combined
        @test selector in combined
    end

    @testset "Folded selected column allocations" begin
        function fold_column(n, via_ir)
            @syms X[1:n, 1:1]::Int
            row = ones(1, n)
            entries = scalarize((X * row)[:, 2:2])
            input = view(reshape(collect(1:n), n, 1), :, :)
            expected = (input * row)[:, 2:2]
            rules = Dict(X => input)
            ir_rules = Dict(X => Const{SymReal}(input))
            fold_entries() = if via_ir
                IRSubstituter{true}(IRStructure{SymReal}(), ir_rules)(entries)
            else
                substitute(entries, rules; fold = Val(true))
            end
            @test isequal(map(unwrap_const, fold_entries()), expected)
            return @allocated fold_entries()
        end

        for via_ir in (false, true)
            small = fold_column(48, via_ir)
            large = fold_column(96, via_ir)
            @test large < 5 * small
        end
    end

    @testset "Generated selected column allocations" begin
        function column_allocations(generate, optimize, n, wrap)
            @syms X[1:n, 1:1]::Int
            row = ones(1, n)
            result = optimize(scalarize((X * row)[:, 2:2]))
            input = wrap(reshape([(-1)^i * (2^53 + i - 2) for i in 1:n], n, 1))
            expected = (input * row)[:, 2:2]
            f = eval(generate(Func([X], [], result)))
            actual = Base.invokelatest(f, input)
            @test size(actual) == size(expected)
            @test reinterpret(UInt64, actual) == reinterpret(UInt64, expected)
            return @allocated Base.invokelatest(f, input)
        end

        function fill_allocations(n)
            @syms X[1:n, 1:1]::Float64 out[1:n, 1:1]::Float64
            entries = scalarize((X * ones(1, n))[:, 2:2])
            f = eval(toexpr(Func([out, X], [], cse(SetArray(false, out, entries)))))
            input = view(reshape(collect(1.0:n), n, 1), :, :)
            output = zeros(n, 1)
            Base.invokelatest(f, output, input)
            @test output == input
            return @allocated Base.invokelatest(f, output, input)
        end
        @test fill_allocations(96) < 5 * fill_allocations(48)

        for generate in codegens, optimize in (identity, cse), wrap in (identity, x -> view(x, :, :))
            small = column_allocations(generate, optimize, 48, wrap)
            large = column_allocations(generate, optimize, 96, wrap)
            # Without `cse`, `toexpr` evaluates one product per selected entry of a non-`Matrix` input.
            if wrap === identity || generate !== toexpr || optimize === cse
                @test large < 5 * small
            end
            if wrap === identity
                @test large < sizeof(Float64) * 96^2
            end
        end

        n = 192
        @syms X[1:n, 1:1]::Float64
        row = ones(1, n)
        input = view(reshape(collect(1.0:n), n, 1), :, :)
        f = eval(toexpr(Func([X], [], cse(scalarize((X * row)[:, 2:2])))))
        @test Base.invokelatest(f, input) == (input * row)[:, 2:2]
        # One materialized product: an `n`-by-`n` matrix.
        @test (@allocated Base.invokelatest(f, input)) < 2 * sizeof(Float64) * n^2
    end
end

@testset "Array slice indexing" begin
    @testset "Singleton product promotion" begin
        @syms X[1:2, 1:1] Y[1:2, 1:3]
        @syms X32[1:2, 1:1]::Float32 Y32[1:2, 1:3]::Float32
        @syms X64[1:2, 1:1]::Float64 Y64[1:2, 1:3]::Float64
        x = Float32[1; 2;;]
        y = fill(Float32(2.0^-26), 2, 3)
        expected = [0.9999999850988388; 1.9999999850988388;;]
        @test isequal((x * ones(1, 3))[:, 2:2] - y[:, 2:2], expected)
        for (left, right) in ((X, Y), (X32, Y32), (X64, Y64))
            residual = (left * ones(1, 3))[:, 2:2] - right[:, 2:2]
            rules = Dict(left => x, right => y)
            for mode in (Val(false), Val(true))
                entries = scalarize(residual, mode)
                values = map(unwrap_const, substitute.(entries, Ref(rules); fold = Val(true)))
                @test isequal(values, expected)
                @test eltype(values) === Float64
            end
            entries = scalarize(residual)
            @test isequal(scalarize(entries), entries)
            f = Func([left, right], [], entries[1, 1])
            for expr in (toexpr(f), fast_toexpr(f, IRStructure{SymReal}(), Dict{Any, Any}()))
                @test Base.invokelatest(eval(expr), x, y) === expected[1, 1]
            end
        end

        @syms A[1:2, 1:1]::Bool B[1:1, 1:2]::Bool
        a = reshape([true, false], 2, 1)
        b = reshape([true, true], 1, 2)
        expected = Int[1; 0;;]
        @test isequal((a * b)[:, 2:2], expected)
        for mode in (Val(false), Val(true))
            entries = scalarize((A * B)[:, 2:2], mode)
            values = map(unwrap_const, substitute.(entries, Ref(Dict(A => a, B => b)); fold = Val(true)))
            @test isequal(values, expected)
            @test eltype(values) === Int
        end
    end

    @testset "Staged singleton product folding" begin
        @syms X[1:2, 1:1]::Float32 A[1:2, 1:1]::Bool
        for (product, rules, expected) in (
                (X * ones(1, 3), Dict(X => Float32[2; 3;;]), 2.0),
                (A * fill(true, 1, 3), Dict(A => fill(true, 2, 1)), 1),
            )
            entry = scalarize(product[:, 2:2])[1, 1]
            @test isequal(scalarize(entry), entry)
            @test isequal(scalarize(entry, Val(true)), entry)
            result = scalarize(substitute(entry, rules), Val(true))
            @test isconst(result)
            @test unwrap_const(result) === expected
        end

        @syms X64[1:2, 1:1]::Float64 Z[1:2, 1:1]::Float64 Y[1:2, 1:3]::Float64
        entry = scalarize((X64 * ones(1, 3))[:, 2:2] - Y[:, 2:2])[1, 1]
        composed = substitute(entry, Dict(X64 => sqrt.(Z)))
        @test isequal(scalarize(composed), composed)
        @test isequal(scalarize(composed, Val(true)), composed)
        pending = substitute(composed, Dict(Z => [4.0; 9.0;;], Y => fill(0.5, 2, 3)))
        @test unwrap_const(scalarize(scalarize(pending, Val(true)), Val(true))) === 1.5
    end

    @testset "Row elements without a multiplicative identity" begin
        @syms X[1:2, 1:1]::Float64
        x = [4.0; 5.0;;]
        row = fill(NamedScale(:double, 2.0), 1, 3)
        for mode in (Val(false), Val(true))
            entry = scalarize((X * row)[:, 2:2], mode)[1, 1]
            @test unwrap_const(substitute(entry, Dict(X => x); fold = Val(true))) === (x * row)[1, 2] === 8.0
        end
    end

    @testset "Signed zero and nonfinite singleton products" begin
        @syms X[1:2, 1:1] X64[1:2, 1:1]::Float64
        @syms D[1:1, 1:1]::Float64 W[1:2, 1:1]::WrappedFloat
        @syms L[1:2, 1:1] R[1:1, 1:3] M[1:2, 1:1]::Bool
        x = [-0.0; 0.0;;]
        r = ones(1, 3)
        mask = reshape([false, true], 2, 1)
        complex_unit = ones(ComplexF16, 1, 3)
        signed_zero = fill(ComplexF16(-0.0, 0.0), 2, 1)
        for (product, inputs, (a, b)) in (
                (X * r, [X], (x, r)),
                (X64 * r, [X64], (x, r)),
                (D * r, [D], (Diagonal([-0.0]), r)),
                (W * r, [W], (reshape(WrappedFloat.([-0.0, 2.0]), 2, 1), r)),
                (M * R, [M, R], (mask, fill(-2.0, 1, 3))),
                (M * R, [M, R], (mask, fill(-2.0 - 3.0im, 1, 3))),
                (M * R, [M, R], (mask, fill(Inf, 1, 3))),
                (L * R, [L, R], (fill(ComplexF16(0, 0), 2, 1), fill(ComplexF16(-1, 0), 1, 3))),
                (L * R, [L, R], (fill(Complex{BigFloat}(0, 0), 2, 1), fill(Complex{BigFloat}(-1, 0), 1, 3))),
                (L * complex_unit, [L], (signed_zero, complex_unit)),
            )
            args = length(inputs) == 1 ? (a,) : (a, b)
            expected = (a * b)[1, 2]
            entry = scalarize(product[:, 2:2])[1, 1]
            rules = Dict(zip(inputs, args))
            @test isequal(unwrap_const(substitute(entry, rules; fold = Val(true))), expected)
            f = Func(inputs, [], entry)
            for expr in (toexpr(f), fast_toexpr(f, IRStructure{SymReal}(), Dict{Any, Any}()))
                @test isequal(Base.invokelatest(eval(expr), args...), expected)
            end
        end

        a = sparse([2], [1], [1.0], 2, 1)
        b = fill(Inf, 1, 3)
        for (product, rules, expected) in (
                (L * R, Dict(L => a, R => b), [0.0; Inf;;]),
                (L * sparse(ones(1, 3)), Dict(L => a), (a * sparse(ones(1, 3)))[:, 2:2]),
            )
            entries = scalarize(product[:, 2:2])
            @test isequal(entries, [product[r, 2] for r in 1:2, _ in 1:1])
            @test isequal(map(unwrap_const, substitute.(entries, Ref(rules); fold = Val(true))), expected)
        end
        @test isequal((a * b)[:, 2:2], [0.0; Inf;;])
    end

    @testset "Offset axes" begin
        @syms O[0:2, -1:2]
        expected = [O[r, c] for r in 1:2, c in 1:2]
        @test isequal(scalarize(O[1:2, 1:2]), expected)
        @test isequal(scalarize(O[1:2, 1:2], Val(true)), expected)
    end

    @testset "Symbolic selectors" begin
        @syms A[1:3, 1:4] i::Int
        @test isequal(scalarize(A[i, :]), [A[i, c] for c in 1:4])
        @test isequal(scalarize(A[3:-2:1, i]), [A[r, i] for r in 3:-2:1])
        @test isequal(scalarize(A[i, 2]), A[i, 2])
        @test isequal(scalarize(substitute(A[i, 2], Dict(i => 2))), A[2, 2])
    end

    @testset "Matrix product with a symbolic selector" begin
        @syms A[1:3, 1:2] B[1:2, 1:4] i::Int
        a = [1 2; 3 4; 5 6]
        b = [1 2 3 4; 5 6 7 8]
        rules = Dict(A => a, B => b, i => 3)
        result = scalarize((A * B)[3:-2:1, i])
        values = substitute.(result, Ref(rules); fold = Val(true))
        @test isequal(map(SymbolicUtils.unwrap_const, values), (a * b)[3:-2:1, 3])
    end

    @testset "Unknown parent shape" begin
        @syms U::Matrix{Real}
        @test isequal(scalarize(U[1:2, 3:4]), [U[r, c] for r in 1:2, c in 3:4])
    end

    @testset "Right division slices" begin
        @syms L[1:2, 1:2] R[1:2, 1:2] s
        l = [2.0 3.0; 5.0 7.0]
        r_general = [4.0 1.0; 2.0 3.0]
        r_exact = [2.0 2.0; 0.0 4.0]
        slice = (L / R)[1:2, 2:2]

        for mode in (Val(false), Val(true))
            res = scalarize(slice, mode)
            @test size(res) == (2, 1)
            @test isequal(res, [(L / R)[r, 2] for r in 1:2, _ in 1:1])
            for (r, expected) in ((r_general, (l / r_general)[1:2, 2:2]), (r_exact, [0.25; 0.5;;]))
                rules = Dict(L => l, R => r)
                vals = map(SymbolicUtils.unwrap_const, substitute.(res, Ref(rules); fold = Val(true)))
                @test size(vals) == (2, 1)
                @test vals == expected
            end
        end

        for mode in (Val(false), Val(true))
            @test isequal(scalarize((L / s)[1:2, 2:2], mode), [(L / s)[r, 2] for r in 1:2, _ in 1:1])
        end
    end

    @testset "Partial scalar quotient and scaling slices" begin
        @syms A[1:2, 1:3]::Int F[1:2, 1:3]::Float32
        a = fill(2, 2, 3)
        f = zeros(Float32, 2, 3)
        entry = scalarize((A / -1)[:, 2:2])[1, 1]
        value = unwrap_const(substitute(entry, Dict(A => a); fold = Val(true)))
        @test value === ((a / -1)[:, 2:2])[1, 1] === -2.0

        entry = scalarize((F / -0.0f0)[:, 2:2])[1, 1]
        value = unwrap_const(substitute(entry, Dict(F => f); fold = Val(true)))
        expected = ((f / -0.0f0)[:, 2:2])[1, 1]
        @test value isa Float32 && isequal(value, expected) && isequal(expected, NaN32)

        f = fill(3.0f0, 2, 3)
        entry = scalarize(term(*, 1.0, F)[:, 2:2])[1, 1]
        value = unwrap_const(substitute(entry, Dict(F => f); fold = Val(true)))
        @test value === ((1.0 * f)[:, 2:2])[1, 1] === 3.0
    end

    @testset "Compound matrix slices" begin
        @syms A[1:2, 1:2] B[1:2, 1:2]
        a = [2.0 3.0; 5.0 7.0]
        b = [4.0 1.0; 2.0 3.0]
        rules = Dict(A => a, B => b)
        @test isequal(scalarize((A * B)[1:2, 2:2]), [(A * B)[r, 2] for r in 1:2, _ in 1:1])
        @test isequal(scalarize((A * B)[1, 2]), A[1, 1] * B[1, 2] + A[1, 2] * B[2, 2])
        for operation in (
                (x, y) -> x / y + x, (x, y) -> transpose(x / y),
                (x, y) -> (x / y) * x, (x, y) -> x^(-2), (x, y) -> y^0.5,
            )
            for mode in (Val(false), Val(true))
                @testset "$operation, $mode" begin
                    entries = scalarize(operation(A, B)[1:2, 2:2], mode)
                    @test size(entries) == (2, 1)
                    values = substitute.(entries, Ref(rules); fold = Val(true))
                    @test map(SymbolicUtils.unwrap_const, values) ≈ operation(a, b)[1:2, 2:2]
                end
            end
        end
    end

    @testset "Small replication slices" begin
        @syms L[1:3, 0:0] R[5:5, 1:4] c
        unknown = Sym{SymReal}(:unknown; type = AbstractMatrix{Float64}, shape = ShapeVecT((1:3, 1:1)))
        for product in (c * L * R, c * L * ones(Int, 1, 4), L * fill(2, 1, 4), unknown * ones(1, 4))
            @test isequal(scalarize(product[2:3, 3:3]), [product[r, 3] for r in 2:3, _ in 1:1])
        end

        function replication_allocations(n)
            A = Sym{SymReal}(gensym(:A); type = Matrix{Real}, shape = ShapeVecT((1:n, 1:n)))
            slice = (A[:, 1:1] * ones(1, n))[2:3, 3:3]
            bytes = @allocated result = scalarize(slice)
            @test size(result) == (2, 1)
            expected = Set((A[2, 1], A[3, 1]))
            @test Set(search_variables(result)) == expected
            variables = empty(expected)
            ir = IRStructure{SymReal}()
            for entry in result
                search_variables!(variables, ir, entry)
            end
            @test variables == expected
            return bytes
        end
        replication_allocations(8)
        small = replication_allocations(96)
        large = replication_allocations(192)
        @test large < 2 * small
    end

    @testset "Computed columns retain native matrix multiplication" begin
        a = Diagonal([-0.0])
        b = ones(1, 3)
        D = Sym{SymReal}(:D; type = typeof(a), shape = ShapeVecT((1:1, 1:1)))
        sparse_column = sparse([2], [1], ComplexF64[1 + 2im], 2, 1)
        real_units = ones(Real, 1, 3)
        S = Sym{SymReal}(:S; type = typeof(sparse_column), shape = ShapeVecT((1:2, 1:1)))
        for (input, value, product, expected) in (
                (D, a, real.(D) * b, -0.0),
                (S, sparse_column, conj.(S) * real_units, (conj.(sparse_column) * real_units)[1, 2]),
            )
            entry = scalarize(product[:, 2:2])[1, 1]
            @test isequal(entry, product[1, 2])
            folded = unwrap_const(substitute(entry, Dict(input => value); fold = Val(true)))
            @test folded === expected
            if input === D
                @test inv(folded) === -Inf
            end
            f = Func([input], [], entry)
            for expr in (toexpr(f), fast_toexpr(f, IRStructure{SymReal}(), Dict{Any, Any}()))
                @test Base.invokelatest(eval(expr), value) === expected
            end
        end
    end

    @testset "Replicated literal columns retain element promotion" begin
        @syms x::Int y::Float32
        col = Const{SymReal}([x; y;;])
        entry = scalarize((col * ones(1, 3))[:, 2:2])[1, 1]
        values = (2^24 + 1, 2.0f0)
        rules = Dict(x => values[1], y => values[2])
        @test unwrap_const(substitute(entry, rules; fold = Val(true))) === 16777216.0
        f = Func([x, y], [], entry)
        for expr in (toexpr(f), fast_toexpr(f, IRStructure{SymReal}(), Dict{Any, Any}()))
            @test Base.invokelatest(eval(expr), values...) === 16777216.0
        end
    end

    @testset "Scaled Bool replication" begin
        @syms Z[1:2, 1:1]::Bool c::Bool
        a = reshape([true, false], 2, 1)
        b = fill(true, 1, 3)
        entry = scalarize((c * Z * b)[:, 2:2])[1]
        @test unwrap_const(substitute(entry, Dict(Z => a, c => true); fold = Val(true))) === true
        f = Func([Z, c], [], entry)
        @test Base.invokelatest(eval(toexpr(f)), a, true) === true
    end

    @testset "Scaled Float32 replication" begin
        @syms Z[1:2, 1:1]::Float32 c::Float32
        a = Float32[0.0; 1.0;;]
        b = ones(Float32, 1, 3)
        scale = -2.0f0
        entry = scalarize((c * Z * b)[:, 2:2])[1]
        expected = (scale * a * b)[1, 2]
        @test unwrap_const(substitute(entry, Dict(Z => a, c => scale); fold = Val(true))) === expected
        f = Func([Z, c], [], entry)
        @test Base.invokelatest(eval(toexpr(f)), a, scale) === expected
        expr = fast_toexpr(f, IRStructure{SymReal}(), Dict{Any, Any}())
        @test Base.invokelatest(eval(expr), a, scale) === ((scale * a) * b)[1, 2]
    end

    @testset "Full sum and scalar quotient slices" begin
        @syms A[1:2, 1:2] B[1:2, 1:2]
        a = [2.0 3.0; 5.0 7.0]
        b = [4.0 1.0; 2.0 3.0]
        rules = Dict(A => a, B => b)
        for (parent, expected) in ((A + B, a + b), (A / 2, a / 2))
            entries = scalarize(parent[:, :])
            @test isequal(entries, [parent[r, c] for r in 1:2, c in 1:2])
            @test isequal(map(unwrap_const, substitute.(entries, Ref(rules); fold = Val(true))), expected)
        end
    end

    @testset "Partial matrix sums retain parent evaluation order" begin
        @syms A[1:2, 1:3]::Float32 B[1:2, 1:3]::Float32 C[1:2, 1:3]::Float32
        ordered_sum = term(+, A, B, C)
        canonical_sum = A + B + C
        ordered_entry = scalarize(ordered_sum[:, 2:2])[1]
        canonical_entry = scalarize(canonical_sum[:, 2:2])[1]
        large = 2.0f0^24
        for values in (
                (-large, large, 1.0f0), (large, -large, 1.0f0),
                (large, -large, -1.0f0), (-large, large, -1.0f0),
                (1.0f0, -large, large), (-1.0f0, large, -large),
            )
            a, b, c = map(value -> fill(value, 2, 3), values)
            expected = ((a + b + c)[:, 2:2])[1]
            rules = Dict(A => a, B => b, C => c)
            @test unwrap_const(substitute(ordered_entry, rules; fold = Val(true))) === expected
            @test unwrap_const(substitute(canonical_entry, rules; fold = Val(true))) ===
                unwrap_const(substitute(canonical_sum[1, 2], rules; fold = Val(true)))
        end
    end

    @testset "Allocation growth" begin
        function slice_allocations(n, make_parent)
            @syms A[1:n, 1:n]
            parent = make_parent(A)
            slice = parent[:, :]
            bytes = @allocated result = scalarize(slice)
            @test isequal(result, [parent[r, c] for r in 1:n, c in 1:n])
            return bytes
        end

        opaque_parent(A) = term(identity, A; type = Matrix{Real}, shape = shape(A))
        for make_parent in (identity, opaque_parent)
            slice_allocations(8, make_parent)
            small = slice_allocations(24, make_parent)
            large = slice_allocations(48, make_parent)
            @test large < 6 * small
        end
    end

    @testset "Small opaque slices" begin
        function small_slice_allocations(n, make_parent)
            A = Sym{SymReal}(gensym(:A); type = Matrix{Real}, shape = ShapeVecT((1:n, 1:n)))
            parent = make_parent(A)
            slice = parent[2:3, 3:3]
            bytes = @allocated result = scalarize(slice)
            @test isequal(result, [parent[r, 3] for r in 2:3, _ in 1:1])
            return bytes
        end

        opaque_parent(A) = term(identity, A; type = Matrix{Real}, shape = shape(A))
        for make_parent in (inv, opaque_parent)
            small_slice_allocations(8, make_parent)
            small = small_slice_allocations(96, make_parent)
            large = small_slice_allocations(192, make_parent)
            @test large < 2 * small
        end
    end
end
