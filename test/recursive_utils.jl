using SymbolicUtils
using SymbolicUtils: Sym, Term, symtype, shape, BasicSymbolic, Const, substitute, query, Operator, scalarize, term, isarrayop, Unknown
import SymbolicUtils: search_variables!, default_substitute_filter, evaluate, default_is_atomic, search_variables, Code
using Test
using SparseArrays
using LinearAlgebra

@testset "Substitute with Pair" begin
    @syms x y
    result = substitute(x + y, x => 2)
    @test isequal(result, 2 + y)
end

@testset "Substitute with Array of Pairs" begin
    @syms x y z
    result = substitute(x + y + z, [x => 1, y => 2])
    @test isequal(result, 3 + z)
end

@testset "Substitute SparseMatrixCSC" begin
    @syms x
    sparse_mat = sparse([1, 2], [1, 2], [x, 2x])
    result = substitute(sparse_mat, x => 3)
    # Test that result is a sparse matrix with correct values
    @test result isa SparseMatrixCSC
    @test nnz(result) == 2  # 2 non-zero entries
end

@testset "Substitute division with can_fold" begin
    @syms x y
    expr = x / y
    # When both are constants, should fold
    result = substitute(expr, Dict(x => 10, y => 2); fold=Val(true))
    # Just test that substitute works with fold parameter
    @test result isa BasicSymbolic{SymReal}
    @test isequal(unwrap_const(result), 5)
end

@testset "Substitute with 3 args can_fold" begin
    @syms x y z
    expr = clamp(x, y, z)
    result = substitute(expr, Dict(x => 5, y => 1, z => 10); fold=Val(true))
    # Just test that substitute works with fold parameter
    @test result isa BasicSymbolic{SymReal}
    @test isequal(unwrap_const(result), 5)
end

@testset "Substitute with 4+ args can_fold" begin
    # We need a function that takes 4+ arguments
    f = (a, b, c, d) -> a + b + c + d
    @syms w x y z
    # Register the function with SymbolicUtils
    expr = Term{SymbolicUtils.SymReal}(f, [w, x, y, z]; type = Real, shape = SymbolicUtils.ShapeVecT())
    # Substitute all variables with constants
    result = substitute(expr, Dict(w => 1, x => 2, y => 3, z => 4); fold=Val(true))
    # Just test that substitute works with fold parameter
    @test result isa BasicSymbolic{SymReal}
    @test isequal(unwrap_const(result), 10)
end

@testset "Query with AddMul" begin
    @syms x y z
    # Create an expression that uses Add/Mul optimization
    expr = x + y + z
    # Query if it contains x
    has_x = query(ex -> isequal(ex, x), expr)
    @test has_x == true
end

@testset "Query with Div" begin
    @syms x y z
    expr = (x + z) / y
    # Query if it contains y
    has_y = query(ex -> isequal(ex, y), expr)
    @test has_y == true
end

@testset "Query with ArrayOp" begin
    @syms x[1:3]
    # Create an array operation
    expr = x .+ 1
    # Query if it contains any symbolic
    has_symbolic = query(isequal(x), expr)
    @test has_symbolic == true
end

@testset "search_variables! with Div" begin
    @syms x y z
    expr = (x + 2) / (y + 3)
    vars = Set{Any}()
    search_variables!(vars, expr)
    @test x in vars
    @test y in vars
    let_block = Code.cse(expr)
    let_vars = search_variables(let_block)
    @test issetequal(vars, let_vars)
end

@testset "search_variables! with ArrayOp" begin
    @syms x[1:3]
    expr = x .+ 1
    vars = Set{Any}()
    search_variables!(vars, expr)
    @test any(v -> v isa BasicSymbolic, vars)
    let_block = Code.cse(expr)
    let_vars = search_variables(let_block)
    @test issetequal(vars, let_vars)
end

@testset "search_variables! with AbstractArray" begin
    @syms x y z
    arr = [x + y, y + z, x + z]
    vars = Set{Any}()
    search_variables!(vars, arr)
    @test x in vars
    @test y in vars
    @test z in vars
    let_block = Code.cse(arr)
    let_vars = search_variables(let_block)
    @test issetequal(vars, let_vars)
end

@testset "search_variables! with SparseMatrixCSC" begin
    @syms x y
    sparse_mat = sparse([1, 2], [1, 2], [x, y])
    vars = Set{Any}()
    search_variables!(vars, sparse_mat)
    @test x in vars
    @test y in vars
    vars = search_variables(sparse_mat)
    @test x in vars
    @test y in vars
end

@testset "det scalarization" begin
    for N in 2:5
        @syms M[1:N, 1:N]
        det_expr = LinearAlgebra.det(M)

        det_scal = SymbolicUtils.scalarize(det_expr)

        vals = reshape(1:(N*N), N, N)
        @test det(vals) ≈ unwrap_const(substitute(det_scal, Dict(M => vals); fold = Val(true))) atol = 1e-16
    end
end

@testset "evaluate function" begin
    # Test lines 139-140: evaluate function
    @syms x
    expr = sin(x)
    # Substitute and evaluate
    result = evaluate(substitute(expr, Dict(x => 2)))
    @test result isa BasicSymbolic{SymReal}
    @test unwrap_const(result) ≈ sin(2.0)
end

@testset "folding visits shared terms per occurrence" begin
    calls = Ref(0)
    counter() = (calls[] += 1)
    shared = term(counter; type = Int)
    expr = term(tuple, shared, shared; type = Tuple{Int, Int})
    @syms x
    for run in (
            ex -> evaluate(ex),
            ex -> substitute(ex, Dict{Any, Any}(); fold = Val(true)),
            ex -> substitute(ex, Dict{Any, Any}(x => 1); fold = Val(true)),
            ex -> substitute(ex, Dict(x => 1); fold = Val(true)),
        )
        calls[] = 0
        @test unwrap_const(run(expr)) == (1, 1)
        @test calls[] == 1
    end
    for run in (
            ex -> evaluate(ex; cache = Val(false)),
            ex -> substitute(ex, Dict{Any, Any}(); fold = Val(true), cache = Val(false)),
            ex -> substitute(ex, Dict{Any, Any}(x => 1); fold = Val(true), cache = Val(false)),
            ex -> substitute(ex, Dict(x => 1); fold = Val(true), cache = Val(false)),
        )
        calls[] = 0
        @test unwrap_const(run(expr)) == (1, 2)
        @test calls[] == 2
    end
    r = term(Ref, 1; type = Base.RefValue{Int})
    ref_expr = term(===, r, r; type = Bool)
    pair_expr = term(tuple, r, r; type = Tuple{Base.RefValue{Int}, Base.RefValue{Int}})
    @test unwrap_const(evaluate(ref_expr)) === true
    @test unwrap_const(evaluate(ref_expr; cache = Val(false))) === false
    refs = unwrap_const(evaluate(pair_expr; cache = Val(false)))
    @test refs[1] !== refs[2]
    for rules in (Dict{Any, Any}(x => 1), Dict(x => 1))
        @test unwrap_const(substitute(ref_expr, rules; fold = Val(true), cache = Val(false))) === false
        rule_refs = unwrap_const(substitute(pair_expr, rules; fold = Val(true), cache = Val(false)))
        @test rule_refs[1] !== rule_refs[2]
    end
end

@testset "custom filter visits shared terms per occurrence" begin
    @syms x y
    child = sin(x)
    shared = cos(child)
    expr = term(tuple, shared, shared; type = Tuple{Real, Real})
    visits = Ref(0)
    filterer = function (ex)
        if ex === child
            visits[] += 1
            return visits[] == 1
        end
        return default_substitute_filter(ex)
    end
    for rules in (Dict{Any, Any}(x => y), Dict(x => y))
        visits[] = 0
        cached_result = substitute(expr, rules; filterer)
        cached_args = arguments(cached_result)
        @test visits[] == 1
        @test isequal(cached_args[1], cos(sin(y)))
        @test isequal(cached_args[2], cos(sin(y)))

        visits[] = 0
        result = substitute(expr, rules; filterer, cache = Val(false))
        args = arguments(result)
        @test visits[] == 2
        @test isequal(args[1], cos(sin(y)))
        @test args[2] === shared
    end
end

@testset "scalarize with AbstractArray" begin
    @syms x[1:2]
    arr = [x]
    # Scalarize an array
    result = scalarize(arr)
    @test result isa Vector
    @test length(result) == 1
    @test isequal(result[1], scalarize(x))
end

@testset "scalarize with non-symbolic input" begin
    # Test that scalarize returns non-symbolic values unchanged
    result = scalarize(5)
    @test result == 5
end

@testset "scalarize with toplevel ArrayOp" begin
    @syms x[1:2, 1:2]
    # Create an ArrayOp expression
    expr = x .+ 1
    # Scalarize with toplevel=true
    result = scalarize(expr, Val{true}())
    @test result isa AbstractArray
end

@testset "scalarize with array shape expressions" begin
    @syms x[1:2]
    # Test scalarize with array expressions
    expr = x .* 2
    result = scalarize(expr)
    @test isequal(result, [2x[1], 2x[2]])
end

@testset "substitute with custom filterer" begin
    @syms x y z
    expr = x + y * z
    # Use a custom filterer that blocks certain operations
    custom_filter = !isequal(y * z)
    result = substitute(expr, Dict(z => 1); filterer=custom_filter, fold=Val(true))
    @test isequal(result, expr)
end

@testset "query with recurse parameter" begin
    @syms x y z
    expr = x + y * z
    # Query with custom recurse function
    has_z = query(ex -> isequal(ex, z), expr; recurse = x -> operation(x) !== (*))
    @test has_z == false

    result = query(ex -> false, 5)
    @test result == false
end

@testset "query with reusable cache" begin
    @syms x y z
    expr = x + y + z
    cache = SymbolicUtils.QueryCacheT{SymReal}()

    # A failed query caches every node it explored.
    @test !query(isequal(z^2), expr; cache)
    @test haskey(cache, expr)

    # Nodes already in the cache are treated as visited, so their subtrees
    # are skipped on subsequent queries.
    @test !query(isequal(x), expr; cache)
    empty!(cache)
    @test query(isequal(x), expr; cache)
end

@testset "query with ArrayOp and term field" begin
    @syms x[1:3]
    expr = 2 .* x
    result = query(ex -> iscall(ex) && operation(ex) === broadcast, expr; default=false)
    @test result == true
end

@testset "default_is_atomic edge cases" begin
    @test !default_is_atomic(SymbolicUtils.IDXS_SYMREAL)
    @test !default_is_atomic(SymbolicUtils.IDXS_SYMREAL[1])
end

@testset "Scalarization of matmul with scalar coeff" begin
    @syms x y[1:2, 1:2] z[1:2]
    expr = x * y * z
    scal = SymbolicUtils.scalarize(expr)
    @test scal isa Vector
    @test length(scal) == 2
    truth = x .* (collect(y) * collect(z))
    @test isequal(truth, scal)
end

@testset "Scalarization of matmul matches `*` on the scalarized arrays" begin
    @syms A[1:3, 1:3] B[1:3, 1:2] v[1:3]
    K = [1.0 0.0 2.0; 0.0 0.0 0.0; 3.0 0.0 4.0]
    w = [1.0, 0.0, 2.0]
    @test isequal(scalarize(A * v), collect(A) * collect(v))
    @test isequal(scalarize(A * B), collect(A) * collect(B))
    @test isequal(scalarize(Const{SymReal}(K) * v), K * collect(v))
    @test isequal(scalarize(A * Const{SymReal}(w)), collect(A) * w)
    @test isequal(scalarize(Const{SymReal}(sparse(K)) * v), sparse(K) * collect(v))
end

@testset "Scalarization of array addition" begin
    @syms x[1:3] y[1:3] z[1:3]
    expr = x + y + z
    scal = SymbolicUtils.scalarize(expr)
    @test scal isa Vector
    @test length(scal) == 3
    truth = collect(x) + collect(y) + collect(z)
    @test isequal(truth, scal)
end

@testset "Scalarization of array division" begin
    @syms x s y[1:2, 1:2] z[1:2]
    @test isequal(scalarize(s / x), s / x)
    expr = (y * z) / x
    scal = SymbolicUtils.scalarize(expr)
    @test scal isa Vector
    @test length(scal) == 2
    truth = [(y[1, 1] * z[1] + y[1, 2] * z[2]) / x, (y[2, 1] * z[1] + y[2, 2] * z[2]) / x]
    @test isequal(scal, truth)

    expr = x \ (y * z)
    scal = SymbolicUtils.scalarize(expr)
    @test scal isa Vector
    @test length(scal) == 2
    @test isequal(scal, truth)
end

@testset "Scalarization of matrix right division" begin
    @syms A[1:2, 1:2] B[1:2, 1:2] C[1:2, 1:2]
    quotient = B / A
    expected = [quotient[i, j] for i in 1:2, j in 1:2]
    @test isequal(scalarize(quotient), expected)
    @test isequal(scalarize(quotient[1, 2]), expected[1, 2])
    product = scalarize(quotient * C)
    @test isequal(product, [sum(expected[i, k] * C[k, j] for k in 1:2) for i in 1:2, j in 1:2])

    @syms D[2:3, 1:2]
    offset_quotient = D / A
    @test isequal(scalarize(offset_quotient)[1, 1], offset_quotient[2, 1])
    for i in 2:3, j in 1:2
        @test isequal(scalarize(offset_quotient[i, j]), offset_quotient[i, j])
        @test isequal(scalarize(D[i, j]), D[i, j])
    end

    @syms k v[1:2] a b c
    row = a / [b, c]
    entries = Dict(k => a, v[1] => b, v[2] => c)
    @test isequal(substitute(scalarize(k / v), entries), [row[1, 1] row[1, 2]])
    # `Number / Vector` has no method in Julia 1.10
    if VERSION >= v"1.11"
        vals = Dict(k => 2.0, v[1] => 3.0, v[2] => 2.0)
        scal = substitute(scalarize(k / v), vals; fold = Val(true))
        @test SymbolicUtils.unwrap_const.(scal) ≈ 2.0 / [3.0, 2.0]
    end
end

@testset "Scalarization of ldiv" begin
    @syms x y A[1:3, 1:3] b[1:3]
    @test isequal(SymbolicUtils.scalarize(x \ y), x \ y)
    @test isequal(SymbolicUtils.scalarize(A \ b), [(A \ b)[1], (A \ b)[2], (A \ b)[3]])
end

@testset "Substitution inside large symbolic arrays" begin
    @syms a b
    arr = zeros(BasicSymbolic{SymReal}, 100, 100)
    arr[5, 5] = a
    arr = Const{SymReal}(arr)
    @test_nowarn substitute(arr, [a => b])
end

@testset "eager broadcast substitute does not build symbolic substitute (#494)" begin
    @syms X[1:2]::Real w::Real
    Y = substitute.(X, w => -w)
    # Maintainer design: apply elementwise immediately; no broadcast(substitute, ...) ArrayOp.
    @test Y isa AbstractArray
    @test !isarrayop(Y)
    @test isequal(Y, [X[1], X[2]])
    @test all(y -> symtype(y) === Real, Y)
    # Issue #494's deferred [-2w, -3w] outcome is not provided by this design: the
    # w => -w rule is a no-op on unresolved X[i] and is not kept pending.
    result = map(y -> substitute(y, Dict(X[1] => 2w, X[2] => 3w)), Y)
    @test isequal(result, [2w, 3w])
end

@testset "Preserve already-applicable substitutions" begin
    @syms X[1:2]::Real w::Real z::Real
    @test isequal(substitute.(X, X[1] => w), [w, X[2]])
    for fold in (Val(false), Val(true))
        got = substitute(substitute.(X .+ w, w => z), Dict(w => 1); fold)
        @test isequal(got, [X[1] + z, X[2] + z])
    end
    # Resolve-then-apply needs a surviving scheduled rule; with eager broadcast the
    # inner w => -w is already applied (no-op) before X is resolved.
    got = substitute(substitute.(X, w => -w), Dict(X => [2w, 3w]))
    @test isequal(got, [2w, 3w])
end

@testset "Identity substitution keeps numeric scalar type" begin
    @syms X[1:2]::Real w::Real
    ys = substitute.(X, w => w)
    @test symtype(ys[1]) === Real
    @test isequal(ys[1] + 1, X[1] + 1)
    @test isequal(2ys[1], 2X[1])
    @test isequal(sin(ys[1]), sin(X[1]))
end

@testset "Applicable rules with unchanged canonical result" begin
    @syms X[1:2]::Real w::Real z::Real
    swap = Dict(w => z, z => w)
    ys = substitute.(X .+ w .+ z, (swap,))
    for fold in (Val(false), Val(true))
        got = substitute(ys, Dict(X[1] => w, X[2] => 2w); fold)
        @test isequal(got, [2w + z, 3w + z])
    end
    ys = substitute.(X .+ w^2, w => -w)
    got = substitute(ys, Dict(X[1] => w, X[2] => 2w))
    @test isequal(got, [w + w^2, 2w + w^2])
end

@testset "eager substitute broadcast rejects unknown shapes" begin
    @syms w::Real
    Xarr = Sym{SymReal}(:X; type = Vector{Real}, shape = Unknown(1))
    # Broadcast cannot form axes over Unknown shapes (`length(::Unknown)`); if a
    # symbolic array with unknown shape does reach the substitute broadcast rule,
    # it throws ArgumentError instead of building broadcast(substitute, ...).
    @test_throws Union{MethodError, ArgumentError} substitute.(Xarr, w => -w)
end
