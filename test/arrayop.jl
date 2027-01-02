using SymbolicUtils
using SymbolicUtils: BasicSymbolic, Term, Const, ArgsT, ShapeVecT, scalarize, symtype, isarrayop, shape, idxs_for_arrayop, ArrayOp
using SymbolicUtils.Code
using LinearAlgebra
using Test

limit2(a, N) = a == N + 1 ? 1 : a == 0 ? N : a
limit2(a::BasicSymbolic{T}, N) where {T} = Term{T}(limit2, ArgsT{T}((a, Const{T}(N))); type = Int, shape = ShapeVecT())
brusselator_f(x, y, t) = (((x - 0.3)^2 + (y - 0.6)^2) <= 0.1^2) * (t >= 1.1) * 5.0

SymbolicUtils.promote_symtype(::typeof(brusselator_f), args...) = Real
custom_mapreduce_square(x) = x^2

@testset "Brusselator stencil" begin
    n = 8
    @syms t::Real u(t)[1:n, 1:n]::Real v(t)[1:n, 1:n]::Real
    u = u(t)
    v = v(t)

    x = y = range(0, stop = 1, length = n)
    dx = step(x)

    A = 3.4
    alpha = 10.0

    dtu = @arrayop (i, j) alpha * (
        u[limit2(i - 1, n), j] +
            u[limit2(i + 1, n), j] +
            u[i, limit2(j + 1, n)] +
            u[i, limit2(j - 1, n)] -
            4u[i, j]
    ) +
        1.0 + u[i, j]^2 * v[i, j] - (A + 1) *
        u[i, j] + brusselator_f(x[i], y[j], t) i in 1:n j in 1:n
    dtv = @arrayop (i, j) alpha * (
        v[limit2(i - 1, n), j] +
            v[limit2(i + 1, n), j] +
            v[i, limit2(j + 1, n)] +
            v[i, limit2(j - 1, n)] -
            4v[i, j]
    ) -
        u[i, j]^2 * v[i, j] + A * u[i, j] i in 1:n j in 1:n
    lapu = @arrayop (i, j) (
        u[limit2(i - 1, n), j] +
            u[limit2(i + 1, n), j] +
            u[i, limit2(j + 1, n)] +
            u[i, limit2(j - 1, n)] -
            4u[i, j]
    ) i in 1:n j in 1:n
    lapv = @arrayop (i, j) (
        v[limit2(i - 1, n), j] +
            v[limit2(i + 1, n), j] +
            v[i, limit2(j + 1, n)] +
            v[i, limit2(j - 1, n)] -
            4v[i, j]
    ) i in 1:n j in 1:n
    s = brusselator_f.(x, y', t)

    st = Code.NameState()
    st.rewrites[:arrayop_eltype] = BasicSymbolic{SymReal}
    st.rewrites[:arrayop_output] = :du
    st.rewrites[u] = :u
    st.rewrites[v] = :v
    du = eval(
        quote
            let du = fill(Const{SymReal}(0), $n, $n), u = $(collect(u)), v = $(collect(v)), t = $t
                $(toexpr(dtu, st))
                du
            end
        end
    )
    @test isequal(collect(du), scalarize(dtu))

    vv = collect(v)
    uu = collect(u)
    @test isequal(scalarize(dtu), collect(1 .+ vv .* uu .^ 2 .- (A + 1) .* uu .+ alpha .* scalarize(lapu) .+ s))
    @test isequal(scalarize(dtv), collect(A .* uu .- uu .^ 2 .* vv .+ alpha .* scalarize(lapv)))
end

@testset "broadcast & scalarize" begin
    @syms A[1:5, 1:3] b[1:3] t x(t)[1:4] u[1:1]
    x = x(t)
    AA = scalarize(A)
    bb = scalarize(b)
    @test isequal(scalarize(b .^ 1), bb)
    c = A * b

    @syms d[1:3] E[1:3, 1:3]
    d_vec = collect(d)
    @test d_vec' isa Adjoint{BasicSymbolic{SymReal}, Vector{BasicSymbolic{SymReal}}}
    result1 = d_vec' * E
    result2 = d_vec' * inv(E) * d_vec
    @test size(result1) == (1, 3)
    @test size(result2) == ()

    @test isequal(
        scalarize(sin.(x)),
        sin.([x[i] for i in 1:4])
    )

    @test isequal(
        scalarize(sin.(A .* c)[1, 1]),
        sin(
            A[1, 1] * (
                b[1] * A[1, 1] +
                    b[2] * A[1, 2] +
                    b[3] * A[1, 3]
            )
        )
    )

    @test isequal(scalarize(u + u), [2u[1]])

    @syms A[1:2, 1:2]
    test_mat = [1 2; 3 4]
    repl_dict = Dict(scalarize(A .=> test_mat))
    A2 = A^2
    A3 = A^3
    A4 = A^4
    A5 = A^5
    A6 = A^6
    A7 = A^7

    @syms i::Int j::Int k::Int l::Int m::Int n::Int

    A_ = A
    A3_ = @arrayop (i, j) A_[i, k] * A_[k, l] * A_[l, j]
    A4_ = @arrayop (i, j) A_[i, k] * A_[k, l] * A_[l, m] * A_[m, j]
    A5_ = @arrayop (i, j) A_[i, k] * A_[k, l] * A_[l, m] * A_[m, n] * A_[n, j]

    @test_broken isequal(scalarize((A * A)[k, k]), A[k, 1] * A[1, k] + A[2, k] * A[k, 2])

    # basic tests:
    @test iszero(
        unwrap_const(
            expand(
                (scalarize(A^2) * scalarize(A))[1, 1] -
                    scalarize(A^3)[1, 1]
            )
        )
    )
    @testset "nested scalarize" begin
        @test isequal(unwrap_const.(substitute(scalarize(A2), repl_dict)), test_mat^2)
        @test isequal(unwrap_const.(substitute(scalarize(A3_), repl_dict)), test_mat^3)
        @test isequal(unwrap_const.(substitute(scalarize(A3), repl_dict)), test_mat^3)
        @test isequal(unwrap_const.(substitute(scalarize(A4_), repl_dict)), test_mat^4)
        @test isequal(unwrap_const.(substitute(scalarize(A4), repl_dict)), test_mat^4)
        @test isequal(unwrap_const.(substitute(scalarize(A5_), repl_dict)), test_mat^5)
        @test isequal(unwrap_const.(substitute(scalarize(A5), repl_dict)), test_mat^5)
        @test isequal(unwrap_const.(substitute(scalarize(A6), repl_dict)), test_mat^6)
        @test isequal(unwrap_const.(substitute(scalarize(A7), repl_dict)), test_mat^7)
    end

    @test isequal(scalarize(inv(A)), [inv(A)[i] for i in eachindex(A)])
end

@testset "nested non-symbolic broadcast (#562)" begin
    @syms y[1:3]
    # Nested non-symbolic broadcasts used to MethodError in `_copy_broadcast!`.
    # Symbolic array ops cannot fuse per-element impure calls; throw clearly.
    err = try
        y .+ randn.()
        nothing
    catch e
        e
    end
    @test err isa ArgumentError
    @test occursin("non-symbolic broadcast", sprint(showerror, err))
    @test occursin("collect(x)", sprint(showerror, err))
    @test_throws ArgumentError y .* rand.()
    # Workaround: materialize the symbolic array first.
    result = collect(y) .+ randn.()
    @test length(result) == 3
    @test all(r -> operation(r) === +, result)
end

@testset "map/mapreduce" begin
    @syms a[1:2] b[1:2, 1:2] c[1:2, 1:2, 1:2]
    @testset "$f($v)" for v in [a, b, c], f in [sum, prod]
        var = f(v)
        @test isarrayop(var)
        @test SymbolicUtils.shape(var) == ShapeVecT()
        @test symtype(var) == Number
        @test isequal(scalarize(var), f(collect(v)))
    end
end

@testset "`map` and `mapreduce` on oddly sized arrays" begin
    @syms a[1:4] b[1:3] c[1:2, 1:2] d[1:1, 1:4] e::Vector{Number} f::Matrix{Number} g

    ex = map(+, a, b)
    @test shape(ex) == [1:3]
    @test symtype(ex) == Vector{Number}
    ex = mapreduce(+, +, a, b)
    @test shape(ex) == UnitRange{Int}[]
    @test symtype(ex) == Number

    ex = map(+, a, c)
    @test shape(ex) == [1:4]
    @test symtype(ex) == Vector{Number}
    ex = mapreduce(+, +, a, c)
    @test shape(ex) == UnitRange{Int}[]
    @test symtype(ex) == Number

    # Assumes unknowns match shape so `ArrayOp` can be constructed
    ex = map(+, a, e)
    @test shape(ex) == [1:4]
    @test symtype(ex) == Vector{Number}
    ex = mapreduce(+, +, a, e)
    @test shape(ex) == UnitRange{Int}[]
    @test symtype(ex) == Number

    ex = map(+, a, f)
    @test shape(ex) == [1:4]
    @test symtype(ex) == Vector{Number}
    ex = mapreduce(+, +, a, f)
    @test shape(ex) == UnitRange{Int}[]
    @test symtype(ex) == Number

    ex = map(+, a, g)
    @test shape(ex) == [1:1]
    @test symtype(ex) == Vector{Number}
    ex = mapreduce(+, +, a, g)
    @test shape(ex) == UnitRange{Int}[]
    @test symtype(ex) == Number

    ex = map(+, b, c)
    @test shape(ex) == [1:3]
    @test symtype(ex) == Vector{Number}
    ex = mapreduce(+, +, b, c)
    @test shape(ex) == UnitRange{Int}[]
    @test symtype(ex) == Number

    ex = map(+, c, c)
    @test shape(ex) == [1:2, 1:2]
    @test symtype(ex) == Matrix{Number}
    ex = mapreduce(+, +, c, c)
    @test shape(ex) == UnitRange{Int}[]
    @test symtype(ex) == Number

    @test_throws ArgumentError map(+, c, d)

    ex = map(+, c, e)
    @test shape(ex) == [1:4]
    @test symtype(ex) == Vector{Number}
    ex = mapreduce(+, +, c, e)
    @test shape(ex) == UnitRange{Int}[]
    @test symtype(ex) == Number

    ex = map(+, c, f)
    @test shape(ex) == [1:2, 1:2]
    @test symtype(ex) == Matrix{Number}
    ex = mapreduce(+, +, c, f)
    @test shape(ex) == UnitRange{Int}[]
    @test symtype(ex) == Number

    ex = map(+, c, g)
    @test shape(ex) == [1:1]
    @test symtype(ex) == Vector{Number}
    ex = mapreduce(+, +, c, g)
    @test shape(ex) == UnitRange{Int}[]
    @test symtype(ex) == Number

    ex = map(+, e, f)
    @test shape(ex) == SymbolicUtils.Unknown(1)
    @test symtype(ex) == Vector{Number}
    ex = mapreduce(+, +, e, f)
    @test shape(ex) == UnitRange{Int}[]
    @test symtype(ex) == Number

    ex = map(+, e, g)
    @test shape(ex) == [1:1]
    @test symtype(ex) == Vector{Number}
    ex = mapreduce(+, +, e, g)
    @test shape(ex) == UnitRange{Int}[]
    @test symtype(ex) == Number

    ex = map(+, f, g)
    @test shape(ex) == [1:1]
    @test symtype(ex) == Vector{Number}
    ex = mapreduce(+, +, f, g)
    @test shape(ex) == UnitRange{Int}[]
    @test symtype(ex) == Number

    ex = map(+, g, g)
    @test shape(ex) == UnitRange{Int}[]
    @test symtype(ex) == Number
    ex = mapreduce(+, +, g, g)
    @test shape(ex) == UnitRange{Int}[]
    @test symtype(ex) == Number
end

@testset "`mapreduce` kwargs" begin
    @syms a[1:4, 1:5, 1:6]

    ex = mapreduce(+, +, a; dims = 2)
    @test shape(ex) == [1:4, 1:1, 1:6]
    @test symtype(ex) == Array{Number, 3}
    io = IOBuffer()
    print(io, ex)
    str = String(take!(io))
    @test str == "mapreduce(+, +, a; dims = 2)"
    @test toexpr(ex) == :($mapreduce($+, $+, a; dims = 2))

    ex = mapreduce(+, +, a; init = 2)
    @test shape(ex) == UnitRange{Int}[]
    @test symtype(ex) == Number
    io = IOBuffer()
    print(io, ex)
    str = String(take!(io))
    @test str == "mapreduce(+, +, a; init = 2)"
    @test toexpr(ex) == :($mapreduce($+, $+, a; init = 2))

    ex = mapreduce(+, +, a; dims = 2, init = 3)
    @test shape(ex) == [1:4, 1:1, 1:6]
    @test symtype(ex) == Array{Number, 3}
    io = IOBuffer()
    print(io, ex)
    str = String(take!(io))
    @test str == "mapreduce(+, +, a; dims = 2, init = 3)"
    @test toexpr(ex) == :($mapreduce($+, $+, a; dims = 2, init = 3))
end

@testset "CSE works" begin
    @syms x[1:4, 1:4] y[1:4, 1:4]
    ex = @arrayop (i, j) x[i, k] * y[k, j]
    xval = rand(4, 4)
    yval = rand(4, 4)
    expr = quote
        let x = $xval, y = $yval
            $(Code.toexpr(Code.cse(ex)))
        end
    end
    @test eval(expr) ≈ xval * yval
end

@testset "ArrayOp: nested substitution scoping (#876)" begin
    using SymbolicUtils: idxs_for_arrayop, ArrayOp, term, scalarize

    @syms A[1:3]
    i = idxs_for_arrayop(SymReal)[1]

    inner = ArrayOp{SymReal}([i], 2A[i], +, nothing, Dict(i => 1:3))
    expr = term(getindex, inner, i) + 1
    outer = ArrayOp{SymReal}([i], expr, +, nothing, Dict(i => 1:3))

    @test isequal(scalarize(outer), [2A[1] + 1, 2A[2] + 1, 2A[3] + 1])
end

@testset "Array summand reconstruction (no `vector ^ 1`)" begin
    using SymbolicUtils: ismul, ACDict, Mul

    @syms y[1:3] w[1:3]

    @test isequal(y - y + y + y, 2y)
    @test isequal(y - y, 0y)
    @test isequal(y + w - y, w)

    # Reconstructing a `coeff * vector` summand must not raise the vector base to a
    # power (`y ^ 1`), which `^` rejects for non-matrix arrays.
    ex = 2y + 3w
    @test all(s -> operation(s) === (*) && length(arguments(s)) == 2, arguments(ex))

    # `Mul` keeps the invariant directly: an array base never becomes a MUL key.
    m = Mul{SymReal}(3, ACDict{SymReal}(y => 1))
    @test operation(m) === (*) && !ismul(m)
    @test isequal(Mul{SymReal}(1, ACDict{SymReal}(y => 1)), y)  # coeff 1, power 1 -> bare vector
end

@testset "Array addition is independent of operand order" begin
    off = SymbolicUtils.Sym{SymReal}(:off; type = Vector{Float64}, shape = ShapeVecT((2:4,)))
    uv = SymbolicUtils.Sym{SymReal}(:uv; type = Vector{Float64}, shape = SymbolicUtils.Unknown(1))
    @test shape(off + uv) == shape(uv + off) == ShapeVecT((2:4,))
    @test isequal(off + uv, uv + off)
end

@testset "scalarize shares reused sub-expressions" begin
    @syms x[1:3]::Real R[1:3, 1:3]::Real
    xv = scalarize(x); Rm = scalarize(R)

    # Orthonormal frame reused at several nesting levels, as a corotational beam
    # element does; `BasicSymbolic` hash-consing makes this a shared DAG.
    frame(d, M) = begin
        e1 = d ./ sqrt(sum(abs2, d))
        y = M[:, 2]
        e2raw = y .- sum(y .* e1) .* e1
        e2 = e2raw ./ sqrt(sum(abs2, e2raw))
        e3 = e1 × e2
        [e1[1] e2[1] e3[1]; e1[2] e2[2] e3[2]; e1[3] e2[3] e3[3]]
    end
    nested(E, M, depth) = begin
        A = E
        for _ in 1:depth
            A = (E' * M) * A
        end
        A * [A[1, 1], A[2, 2], A[3, 3]]
    end

    E = frame(xv, Rm)
    sc = scalarize.(nested(E, Rm, 3))

    xn = [1.1, 0.3, -0.7]
    Rn = [0.2 -0.9 0.4; 1.3 0.1 -0.5; 0.6 -0.2 0.8]
    ref = nested(frame(xn, Rn), Rn, 3)

    d = Dict(vcat(vec(xv .=> xn), vec(Rm .=> Rn)))
    got = [unwrap_const(substitute(e, d; fold = Val(true))) for e in sc]
    @test got ≈ ref
end
@testset "symbolic `intersect`/`union` build terms" begin
    @syms a[1:2] b[1:2]
    for f in (intersect, union)
        for term in (f(a, b), f(a, [1, 2]), f([1, 2], b))
            @test SymbolicUtils.iscall(term)
            @test SymbolicUtils.operation(term) === f
            @test symtype(term) <: Vector
        end
    end
end

struct TestOp <: SymbolicUtils.Operator end
(::TestOp)(x::BasicSymbolic{T}) where {T} = Term{T}(TestOp(), ArgsT{T}((x,)); type = symtype(x), shape = shape(x))

@testset "scalarize reduces indices inside `Operator` terms" begin
    @syms x[1:3] y[1:3]
    op = TestOp()
    opx = op(x)
    @test isequal(scalarize(sum(opx)), op(x[1]) + op(x[2]) + op(x[3]))
    @test isequal(scalarize(opx .* y), [op(x[i]) * y[i] for i in 1:3])
    @test isequal(scalarize(sum(opx .* y)), sum(op(x[i]) * y[i] for i in 1:3))
end

@testset "`mapreduce` with `dims` does not mutate argument shapes" begin
    @syms A[1:2, 1:2]
    before = copy(shape(A))
    r = mapreduce(abs2, +, A; dims = 1)
    @test shape(r) == ShapeVecT([1:1, 1:2])
    @test shape(A) == before
    @test SymbolicUtils.iscall(A + [1.0 2.0; 3.0 4.0])
end

@testset "scalarize reductions over selected dimensions" begin
    @syms M[1:2, 1:3]
    values = [1.0 2 3; 4 5 6]
    substitutions = Dict(M[i, j] => values[i, j] for i in 1:2, j in 1:3)
    checks = [
        () -> (sum(M; dims = 1), reshape([M[1, j] + M[2, j] for j in 1:3], 1, 3)),
        () -> (sum(M; dims = 2), reshape([M[i, 1] + M[i, 2] + M[i, 3] for i in 1:2], 2, 1)),
        () -> (sum(M; dims = (1, 2)), fill(sum(M[i, j] for i in 1:2, j in 1:3), 1, 1)),
        () -> (sum(abs2, M; dims = 1), reshape([abs2(M[1, j]) + abs2(M[2, j]) for j in 1:3], 1, 3)),
        () -> (prod(M; dims = 1), reshape([M[1, j] * M[2, j] for j in 1:3], 1, 3)),
    ]

    for (i, check) in enumerate(checks)
        @testset "case $i" begin
            expr, expected = check()
            @test isequal(scalarize(expr), expected)
            @test isequal(collect(expr), expected)
        end
    end

    expr = mapreduce(custom_mapreduce_square, +, M; dims = 1)
    expected = reshape([mapreduce(custom_mapreduce_square, +, values[:, j]) for j in 1:3], 1, 3)
    @test isequal([unwrap_const(substitute(x, substitutions; fold = Val(true))) for x in scalarize(expr)], expected)
    @test isequal([unwrap_const(substitute(x, substitutions; fold = Val(true))) for x in collect(expr)], expected)
end

@testset "codegen reductions over selected dimensions" begin
    @syms A[1:2, 1:3] B[1:2, 1:3, 1:2]
    cases = (
        (A, reshape(Float64.(1:6), 2, 3), 1),
        (A, reshape(Float64.(1:6), 2, 3), (1, 2)),
        (B, reshape(Float64.(1:12), 2, 3, 2), (1, 3)),
    )
    for (input, values, dims) in cases
        expr = sum(abs2, input; dims)
        expected = sum(abs2, values; dims)
        legacy = eval(toexpr(Func([input], [], expr)))
        fast = eval(Code.fast_toexpr(Func([input], [], expr), Code.IRStructure{SymReal}(), Dict{Any, Any}()))
        state = Code.NameState()
        state.rewrites[input] = :input
        legacy_iip_expr = Expr(
            :function, Expr(:tuple, :out, :input),
            Expr(:block, Expr(:call, copyto!, :out, toexpr(expr, state)), :out)
        )
        fast_iip_expr = Expr(
            :function, Expr(:tuple, :out, :input),
            Expr(
                :block, Expr(
                    :call, copyto!, :out,
                    Code.fast_toexpr(expr, Code.IRStructure{SymReal}(), Dict{Any, Any}(input => :input))
                ), :out
            )
        )
        legacy! = eval(legacy_iip_expr)
        fast! = eval(fast_iip_expr)

        @testset "dims=$dims" begin
            @test Base.invokelatest(legacy, values) == expected
            @test Base.invokelatest(fast, values) == expected
            for generated in (legacy!, fast!)
                out = similar(expected)
                @test Base.invokelatest(generated, out, values) == expected
                @test out == expected
            end
        end
    end
end

@testset "indexing an adjoint or transpose of a symbolic vector" begin
    @syms x[1:2] z[1:2]::Complex{Float64} w[1:2]::Real
    xv = ComplexF64[1 + 2im, 3im]
    zv = ComplexF64[2 - im, -4 + 5im]
    wv = [2.0, 3.0]

    for (sym, values) in ((x, xv), (z, zv), (w, wv))
        expr = adjoint(sym)[1, 2]
        generated = eval(toexpr(Func([sym], [], expr)))
        @test Base.invokelatest(generated, values) == adjoint(values)[1, 2]
    end

    transpose_expr = transpose(z)[1, 2]
    transpose_generated = eval(toexpr(Func([z], [], transpose_expr)))
    @test Base.invokelatest(transpose_generated, zv) == transpose(zv)[1, 2]

    @syms M[1:3, 1:2]
    Mv = [1.0 2; 3 4; 5 6]
    broadcast_expr = (M .* x')[1, 2]
    broadcast_generated = eval(toexpr(Func([M, x], [], broadcast_expr)))
    @test Base.invokelatest(broadcast_generated, Mv, xv) == (Mv .* xv')[1, 2]

    reduced = scalarize(sum(abs2, M .* x'; dims = 1))
    expected = reshape([sum(abs2(M[i, j] * adjoint(x[j])) for i in 1:3) for j in 1:2], 1, 2)
    @test isequal(reduced, expected)
end

@testset "indexing a `SafeReal` array" begin
    @syms x[1:3] vartype = SafeReal
    @test x[2] isa BasicSymbolic{SafeReal}
    @test symtype(x[2]) === Number
    @test isequal(x[1:2][2], x[2])
end

@testset "ArrayOp with a literal output index can be rebuilt" begin
    @syms A[1:3] B[1:3]
    i = idxs_for_arrayop(SymReal)[1]

    single = ArrayOp{SymReal}([1], A[2]^2, +, nothing, Dict())
    @test isequal(scalarize(substitute(single, Dict(A => B))), [B[2]^2])

    mixed = ArrayOp{SymReal}([i, 1], A[i]^2, +, nothing, Dict(i => 1:3))
    @test isequal(scalarize(substitute(mixed, Dict(A => B))), reshape([B[k]^2 for k in 1:3], 3, 1))

    constant = ArrayOp{SymReal}([1], Const{SymReal}(0.0), +, nothing, Dict())
    @test unwrap_const.(scalarize(substitute(constant, Dict(A => B); fold = Val(true)))) == [0.0]
end

@testset "`accumulate`" begin
    @syms x[1:3] y[1:3]
    ex = @arrayop (i,) x[i] + 1
    overwriting = @arrayop (i,) x[i] + 1 accumulate = false
    @test ex.accumulate && !overwriting.accumulate
    @test !isequal(ex, overwriting)
    @test overwriting === @arrayop (i,) x[i] + 1 accumulate = false
    @test overwriting === SymbolicUtils.maketerm(typeof(ex), operation(overwriting), arguments(overwriting), nothing)
    @test isequal(substitute(overwriting, x => y), @arrayop (i,) y[i] + 1 accumulate = false)
    @test isequal(scalarize(ex), scalarize(overwriting))
    @test endswith(repr(overwriting), "accumulate=false") && !occursin("accumulate", repr(ex))
end

nested_total(v) = sum(v)
SymbolicUtils.promote_symtype(::typeof(nested_total), T) = Real
SymbolicUtils.promote_shape(::typeof(nested_total), sh) = SymbolicUtils.ShapeVecT()

@testset "Nested ArrayOps scope their own indices" begin
    # The inner ArrayOp reduces over `j`; the outer one must not loop over it.
    @syms x[1:5] z[1:6] A[1:5, 1:6]
    product = SymbolicUtils.@arrayop (l,) A[l, j] * z[j]
    scaled = SymbolicUtils.@arrayop (i,) x[i] * nested_total(product)
    fn = Func([x, z, A], [], scaled)
    xs, zs, As = [1.0, 2.0, 3.0, 4.0, 5.0], collect(0.5:0.5:3.0), reshape(collect(1.0:30.0), 5, 6)
    expected = xs .* sum(As * zs)
    @test Base.invokelatest(eval(toexpr(fn)), xs, zs, As) ≈ expected
    @test Base.invokelatest(eval(Code.fast_toexpr(fn, SymbolicUtils.IRStructure{SymReal}(), Dict{Any, Any}())), xs, zs, As) ≈ expected

    # The inner ArrayOp reads `x` with its own `l`, not the outer loop's `x[i]`.
    @syms w[1:5]
    shared = SymbolicUtils.@arrayop (i,) x[i] * nested_total(SymbolicUtils.@arrayop((l,), x[l] * w[l]))
    fn = Func([x, w], [], shared)
    ws = [0.5, -1.0, 2.0, 3.0, -0.25]
    expected = xs .* sum(xs .* ws)
    @test Base.invokelatest(eval(toexpr(fn)), xs, ws) ≈ expected
    @test Base.invokelatest(eval(Code.fast_toexpr(fn, SymbolicUtils.IRStructure{SymReal}(), Dict{Any, Any}())), xs, ws) ≈ expected
end

@testset "ArrayOp infers its range through a broadcast" begin
    @syms x[1:3] y[1:3]
    xs, ys = [2.0, 5.0, 11.0], [3.0, 7.0, 13.0]
    row_sums = [sum(xi .+ ys) for xi in xs]
    rows = @arrayop (i,) sum(x[i] .+ y)
    fn = Func([x, y], [], rows)
    @test Base.invokelatest(eval(toexpr(fn)), xs, ys) == row_sums
    @test Base.invokelatest(eval(Code.fast_toexpr(fn, SymbolicUtils.IRStructure{SymReal}(), Dict{Any, Any}())), xs, ys) == row_sums

    inner = @arrayop (j,) nested_total(x[j] .+ y)
    outer = @arrayop (i,) atan(nested_total(x[i] .+ y), nested_total(inner))
    fn = Func([x, y], [], outer)
    @test Base.invokelatest(eval(Code.fast_toexpr(fn, SymbolicUtils.IRStructure{SymReal}(), Dict{Any, Any}())), xs, ys) ≈ atan.(row_sums, sum(row_sums))
end

@testset "An ArrayOp can repeat the result of a nested reduction" begin
    @syms x[1:3] y[1:3]
    xs, ys = [1.0, 2.0, 4.0], [10.0, 20.0, 40.0]
    repeated = @arrayop (i,) sum(@arrayop (j,) x[j] * y[j])
    fn = Func([x, y], [], repeated)
    expected = fill(sum(xs .* ys), 3)
    @test Base.invokelatest(eval(toexpr(fn)), xs, ys) == expected
    @test Base.invokelatest(eval(Code.fast_toexpr(fn, SymbolicUtils.IRStructure{SymReal}(), Dict{Any, Any}())), xs, ys) == expected
end

# A reducer whose first term is transformed as well: the sum of squared magnitudes.
struct SquaredNorm end
(::SquaredNorm)(a, b) = a + abs2(b)
Base.reduce_first(::SquaredNorm, x::SymbolicUtils.BasicSymbolic) = abs2(x)

@testset "a custom reducer's `reduce_first` applies to the first term" begin
    @syms i j
    for (row, expected) in (([3 + 4im], 25), ([3 + 4im, 5 + 12im], 194))
        values = Const{SymReal}(permutedims(row))
        norms = @arrayop (i,) values[i, j] reduce = SquaredNorm()
        @test isequal(SymbolicUtils.unwrap_const(substitute(norms[1], Dict(); fold = Val(true))), expected)
        @test isequal(SymbolicUtils.unwrap_const(only(SymbolicUtils.scalarize(norms))), expected)
    end
end
