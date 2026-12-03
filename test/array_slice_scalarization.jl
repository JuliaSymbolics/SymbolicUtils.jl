using SymbolicUtils, Test
using SymbolicUtils: scalarize, shape, Sym, SymReal, ShapeVecT

@testset "Scalarizing slices expands their parent array operations" begin
    for (S, P) in ((1, 1), (1, 3), (2, 1), (2, 3))
        @syms x[1:S, 1:1] y[1:S, 1:P]
        replicated = x * ones(1, P)
        residual = replicated[:, 1:1] - y[:, 1:1]
        result = scalarize(residual)
        @test isequal(result, [x[s, 1] - y[s, 1] for s in 1:S, _ in 1:1])
        @test isequal(scalarize(result), result)
        @test isequal(
            scalarize(replicated[:, 1:1], Val(true)),
            [replicated[s, 1] for s in 1:S, _ in 1:1]
        )
        product = replicated[:, 1:1] .* replicated[:, P:P]
        @test isequal(scalarize(product), [x[s, 1]^2 for s in 1:S, _ in 1:1])
    end
end

@testset "Array slice indexing" begin
    @testset "Offset axes" begin
        @syms O[0:2, -1:2]
        expected = [O[r, c] for r in 1:2, c in 1:2]
        @test isequal(scalarize(O[1:2, 1:2]), expected)
        @test isequal(scalarize(O[1:2, 1:2], Val(true)), expected)

        @syms P[0:2, -1:2]
        computed = term(+, O, P; type = Matrix{Real}, shape = shape(O))
        @test isequal(scalarize(computed[1:2, 1:2]), [O[r, c] + P[r, c] for r in 1:2, c in 1:2])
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

        @test isequal(scalarize((L / s)[1:2, 2:2]), [L[r, 2] / s for r in 1:2, _ in 1:1])
        @test isequal(scalarize((L / s)[1:2, 2:2], Val(true)), [(L / s)[r, 2] for r in 1:2, _ in 1:1])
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
        @test isequal(
            scalarize((c * L * R)[2:3, 3:3]),
            [c * L[r, 0] * R[5, 3] for r in 2:3, _ in 1:1]
        )

        function replication_allocations(n)
            A = Sym{SymReal}(gensym(:A); type = Matrix{Real}, shape = ShapeVecT((1:n, 1:n)))
            slice = (A[:, 1:1] * ones(1, n))[2:3, 3:3]
            bytes = @allocated result = scalarize(slice)
            @test isequal(result, [A[r, 1] for r in 2:3, _ in 1:1])
            return bytes
        end
        replication_allocations(8)
        small = replication_allocations(96)
        large = replication_allocations(192)
        @test large < 2 * small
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
