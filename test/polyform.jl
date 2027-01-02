using SymbolicUtils: Term, symtype, unwrap_const, Add, Mul
using Test, SymbolicUtils
import Random

include("utils.jl")

@testset "div and polyform" begin
    @syms x y z
    @test repr(x / y * x / z) == "(x^2) / (y*z)"
    @test repr(
        simplify_fractions(
            ((x - y + z) * (x + 4z + 1)) /
                (
                y * (2x - 3y + 3z) +
                    x * (x + z)
            )
        )
    ) == repr(simplify_fractions((1 + x + 4z) / (x + 3y)))
    @test unwrap_const(simplify_fractions((1 / x)^2 * x^2)) == 1
    @test unwrap_const(simplify_fractions(x / (x + 3) + 3 / (x + 3))) == 1
    @test repr(simplify(simplify_fractions(cos(x) / sin(x) + sin(x) / cos(x)))) == "2 / sin(2x)"
end

@testset "expand" begin
    @syms a b c d

    @test unwrap_const(expand(term(*, 0, a))) == 0
    @test unwrap_const(expand(a * (b + -1 * c) + -1 * (b * a + -1 * c * a))) == 0
    @eqtest simplify(expand(sin((a + b)^2)^2)) == simplify(sin(a^2 + 2 * (b * a) + b^2)^2)
    @test unwrap_const(simplify(expand(sin((a + b)^2)^2 + cos((a + b)^2)^2))) == 1
    @syms x1::Real f(::Real)::Real

    # issue 193
    #@test isequal(expand(f(2.0 + x1)), f(2.0 + x1))
    @test symtype(expand(f(x1 + 2.0))) == Real

    # cleanup rules
    # I don't think we need this anymore?
    #@test expand(Term{Number}(identity, 0)) == 0
    #@test expand(Term{Number}(one, 0)) == 1
    #@test expand(Term{Number}(zero, 0)) == 0
    #@test expand(identity(a * b) - b * a) == 0
    @test unwrap_const(expand(a * b - b * a)) == 0

    @syms M[1:2, 1:2] N[1:2, 1:2] P[1:2, 1:2] Q[1:2, 1:2] R[1:2, 1:3] S[1:3, 1:4]
    @test isequal(expand(M * N - N * M), M * N - N * M)
    @test isequal(expand(M * N + N * M), M * N + N * M)
    @test isequal(expand(a * (M * N - N * M)), a * (M * N) - a * (N * M))
    @test isequal(expand((M + N)^2), (M + N)^2)
    @test isequal(expand(M * (N + P)), M * N + M * P)
    @test isequal(expand((M + P) * (N + Q)), M * N + M * Q + P * N + P * Q)
    @test isequal(expand(M * (2N - 3P)), 2 * M * N - 3 * M * P)
    @test isequal(expand(M * (N + (P + Q) * M)), M * N + M * P * M + M * Q * M)
    @test unwrap_const(expand((a + b) * (M * N) - a * (M * N) - b * (M * N))) == 0
    @test unwrap_const(simplify((a + b) * (M * N) - a * (M * N) - b * (M * N); expand = true)) == 0
    poly_to_bs = Dict{SymbolicUtils.PolyVarT, SymbolicUtils.BasicSymbolic{SymReal}}()
    bs_to_poly = Dict{SymbolicUtils.BasicSymbolic{SymReal}, SymbolicUtils.PolyVarT}()
    poly = SymbolicUtils.to_poly!(poly_to_bs, bs_to_poly, M * N - N * M)
    @test isequal(SymbolicUtils.from_poly(poly_to_bs, poly), M * N - N * M)
    poly_pow = SymbolicUtils.to_poly!(poly_to_bs, bs_to_poly, (M + N)^2)
    @test isequal(SymbolicUtils.from_poly(poly_to_bs, poly_pow), (M + N)^2)
    poly_dist = SymbolicUtils.to_poly!(poly_to_bs, bs_to_poly, M * (N + P))
    @test isequal(SymbolicUtils.from_poly(poly_to_bs, poly_dist), M * N + M * P)
    sf = simplify_fractions(((a^2 - 1) * M * N) / (a - 1))
    @test !SymbolicUtils.query(SymbolicUtils.isdiv, sf)
    m_val = [1 1; 0 1]
    n_val = [1 0; 1 1]
    @test unwrap_const(SymbolicUtils.evaluate(substitute(sf, Dict(a => 2, M => m_val, N => n_val)))) == 3 * (m_val * n_val)
    sf_rect = simplify_fractions(((a^2 - 1) * R * S) / (a - 1))
    @test !SymbolicUtils.query(SymbolicUtils.isdiv, sf_rect)
    r_val = [1 2 0; 0 1 1]
    s_val = [1 0 2 1; 0 1 1 0; 2 1 0 1]
    @test unwrap_const(SymbolicUtils.evaluate(substitute(sf_rect, Dict(a => 2, R => r_val, S => s_val)))) == 3 * (r_val * s_val)

    @syms A::Vector{Real}
    # test that the following works
    expand(Term{SymReal}(getindex, [A, 3]; type = Real) - 3)

    # packed-polynomial backend: distribution over nested products, powers and
    # cancellation across many variables (term ordering is not canonical).
    @test isequal(expand((a + b) * (a - b)), a^2 - b^2)
    @test isequal(expand((a + b) * (a - b) * (a + b)^2), a^4 + 2(a^3) * b - 2a * (b^3) - b^4)
    @test unwrap_const(expand((a + b - a - b)^5)) == 0
    @test isequal(expand(2(a + b)^2), 2(a^2) + 4a * b + 2(b^2))
    @test isequal(
        expand((a + 1) * (b + 1) * (c + 1) * (d + 1)),
        1 + a + b + c + d + a * b + a * c + a * d + b * c + b * d + c * d +
            a * b * c + a * b * d + a * c * d + b * c * d + a * b * c * d
    )

    # an atom with a non-numeric symtype is returned unchanged
    @syms g(::Any)::Real
    opaque = Term{SymReal}(identity, [a]; type = Any, shape = UnitRange{Int}[])
    @test isequal(expand(opaque), opaque)
    @test isequal(expand(g(opaque)), g(opaque))

    # numeric atoms are normalized
    @syms n::Int
    @test unwrap_const(substitute(expand(term(^, n, -1)), Dict(n => 2))) == 1 // 2
    δ = a * (b + 1) - a * b - a
    @test unwrap_const(expand((a + δ) / a + δ)) == 1
end

@testset "ordered matrix product expansion" begin
    @syms M[1:2, 1:2] N[1:2, 1:2] P[1:2, 1:2] Q[1:2, 1:2]
    c = 1 // Int64(10)^12
    m = Rational{BigInt}[1 1; 0 1]
    n = Rational{BigInt}[1 0; 1 1]
    p = Rational{BigInt}[2 1; 1 0]
    q = Rational{BigInt}[0 1; 2 1]
    expr = (c * M + N) * (c * P + Q)
    values = Dict(M => m, N => n, P => p, Q => q)
    exact_c = Rational{BigInt}(c)
    @test unwrap_const(SymbolicUtils.evaluate(substitute(expand(expr), values))) ==
        (exact_c * m + n) * (exact_c * p + q)

    matrices = [
        SymbolicUtils.Sym{SymReal}(
            Symbol(:ordered_matrix_, i, :_, j);
            type = Matrix{Real}, shape = SymbolicUtils.shape(M)
        )
            for i in 1:2, j in 1:12
    ]
    sums = [a + b for (a, b) in eachcol(matrices)]
    small = SymbolicUtils.mul_worker(SymReal, sums[1:9])
    large = SymbolicUtils.mul_worker(SymReal, sums)
    choices = Iterators.product(eachcol(matrices[:, 1:9])...)
    expected = SymbolicUtils.add_worker(
        SymReal, [SymbolicUtils.mul_worker(SymReal, factors) for factors in choices]
    )
    @test isequal(expand(small), expected)
    @test length(arguments(expand(large))) == 2^12
    small_bytes = @allocated expand(small)
    large_bytes = @allocated expand(large)
    @test large_bytes < 24 * small_bytes
end

@testset "ordered TreeReal matrix product expansion" begin
    @syms M[1:2, 1:2]::Real N[1:2, 1:2]::Real P[1:2, 1:2]::Real vartype = TreeReal
    expr = term(*, M, term(+, N, P; vartype = TreeReal); vartype = TreeReal)
    expected = term(+, term(*, M, N; vartype = TreeReal), term(*, M, P; vartype = TreeReal); vartype = TreeReal)
    @test isequal(expand(expr), expected)
end

@testset "packed polynomial square reserve" begin
    @syms a b c d e
    packed(expr) = SymbolicUtils._to_ppoly!(SymbolicUtils.PackedPolyTable{SymReal}(), expr, true, false)

    dense = packed((1 + a + b)^8)
    na = SymbolicUtils.nterms(dense)
    cap = na^2
    @test na > 32
    @test SymbolicUtils._pmul_square_reserve(dense, cap) == binomial(18, 2) < cap

    wide = packed(1 + a + b + c + d + e)
    cap = SymbolicUtils.nterms(wide)^2
    @test SymbolicUtils._pmul_square_reserve(wide, cap) == cap

    high_degree = packed(SymbolicUtils.add_worker(SymReal, SymbolicUtils.ArgsT{SymReal}([a^i for i in 96:128])))
    cap = SymbolicUtils.nterms(high_degree)^2
    @test SymbolicUtils._pmul_square_reserve(high_degree, cap) == cap
end

@testset "expand dense polynomial square" begin
    @syms a b
    terms = SymbolicUtils.ArgsT{SymReal}()
    for i in 0:16, j in 0:(16 - i)
        push!(terms, binomial(16, i) * binomial(16 - i, j) * a^i * b^j)
    end
    @test isequal(expand((1 + a + b)^16), SymbolicUtils.add_worker(SymReal, terms))
end

@testset "simplify_fractions with quick-cancel" begin
    @syms x y
    @test unwrap_const(simplify_fractions(x / 2x)) == 1 // 2
    @test unwrap_const(simplify_fractions(2x / x)) == 2
    @eqtest simplify_fractions((x + y) * (x - y) / (x + y)) == (x - y)
    @eqtest simplify_fractions(x^3 * y / x) == y * x^2
    @eqtest simplify_fractions(2x^3 * y / x) == 2y * x^2
    @eqtest simplify_fractions(x / (3(x^3) * y)) == simplify_fractions(1 / (3 * (y * x^2)))
    @eqtest simplify_fractions(2x / (3(x^3) * y)) == simplify_fractions(2 / (3 * (y * x^2)))
    @eqtest simplify_fractions(x^2 / (3(x^3) * y)) == simplify_fractions(1 / (3 * (y * x)))
    @eqtest simplify_fractions((3(x^3) * y) / x^2) == simplify_fractions(3 * (y * x))
    @eqtest simplify_fractions(x^2 / x^4) == (1 / x^2)
    @eqtest simplify_fractions(x^2 / x^3) == 1 / x
    @eqtest simplify_fractions(x^3 / x^2) == x
    @eqtest unwrap_const(simplify_fractions(x^2 / x^2)) == 1
    @eqtest simplify_fractions(3x^2 / x^3) == 3 / x
    @eqtest simplify_fractions(3 * (x^2) * (y^3) / (3 * (x^3) * (y^2))) == y / x
    @eqtest simplify_fractions(3 * (x^x) / x * y) == 3 * (x^x) / x * y

    ##404#issuecomment-939404030
    a = 1 / (x - (2 // 1)) + ((-5 // 1) - x) / ((x - (2 // 1))^2)
    @test isequal(simplify_fractions(a), 7 / expand(-(x - 2)^2))

    # https://github.com/JuliaSymbolics/Symbolics.jl/issues/968
    @eqtest simplify_fractions((x * y + (1 // 2) * x) / (2 * x)) == (1 // 2 + y) / 2
end

import DynamicPolynomials as DP
import MultivariatePolynomials as MP
using SymbolicUtils: PolynomialT, poly_to_gcd_form, MonomialOrder

# `to_poly!` returns `PolynomialT = DP.Polynomial{V,M,Number}` — the
# coefficient eltype is the abstract `Number`. The previous broadcast form in
# `poly_to_gcd_form` (`Integer.(coeffs)`, `rationalize.(...)`, `float.(...)`,
# `(complex ∘ float).(...)`) preserved abstractness whenever the underlying
# concrete element types were *heterogeneous* — e.g.
# `Integer.(Number[Int8(1), Int64(-2), Int64(1)])` returns
# `Vector{Signed}` rather than `Vector{Int64}`. The resulting
# `DP.Polynomial` then carried an abstract type parameter
# (`Signed` / `Integer` / `AbstractFloat` / `Real`), and `MP.gcd`'s
# `isolate_variable` crashed downstream with a
# `MethodError(Term{T,M} where T, (::Vector{Term{<:Any, M}},))`.
#
# Guard: each branch of `poly_to_gcd_form` must return a polynomial with a
# *concrete* coefficient type even when the input vector is heterogeneous
# within the relevant numeric kind.
let v = only(DP.@polyvar __PolyToGcdFormTest__ monomial_order = MonomialOrder)
    # CRITICAL: build the coefficient vector with the typed-literal form
    # `Number[Int8(1), Int64(-2), Int64(1)]` rather than going through
    # `Vector{Number}([…])` — the latter passes through an inner untyped
    # literal which `promote_type`-normalises to the LUB element type
    # (collapsing Int8+Int64 down to Int64 before reaching `Vector{Number}`),
    # so the heterogeneity is gone and the bug doesn't reproduce.
    function poly_with_coeffs(coeffs::Vector{Number}, monos_template)
        return MP.polynomial(coeffs, MP.monomials(monos_template))
    end

    @testset "poly_to_gcd_form gives concrete coefficient eltype" begin
        @testset "heterogeneous integer kinds (Int8 + Int64)" begin
            # Pre-fix: `Integer.(Number[Int8(1), Int64(-2), Int64(1)])` →
            # `Vector{Signed}` → polynomial type parameter `Signed` (abstract).
            p = poly_with_coeffs(
                Number[Int8(1), Int64(-2), Int64(1)],
                (1 - v) * (1 - v)
            )   # 1 - 2v + v^2
            @test p isa PolynomialT
            g = poly_to_gcd_form(p)
            T = eltype(MP.coefficients(g))
            @test isconcretetype(T)
            @test T <: Integer
            @test MP.coefficients(g) == [1, -2, 1]
        end

        @testset "heterogeneous rational kinds (Rational{Int8} + Rational{Int64})" begin
            p = poly_with_coeffs(
                Number[Rational{Int8}(1, 2), Rational{Int64}(-1, 3)],
                (1 // 2 - v)
            )
            g = poly_to_gcd_form(p)
            T = eltype(MP.coefficients(g))
            @test isconcretetype(T)
            @test T <: Rational
        end

        @testset "rationals too large for Int64 are not narrowed" begin
            r = Rational{BigInt}(big(10)^25, 7)
            g = poly_to_gcd_form(poly_with_coeffs(Number[r, 1], (1 - v)))
            @test eltype(MP.coefficients(g)) === Rational{BigInt}
            @test MP.coefficients(g) == [r, 1]
        end

        @testset "heterogeneous float kinds (Float32 + Float64)" begin
            p = poly_with_coeffs(Number[Float32(1.5), Float64(-2.5)], (1.5 - v))
            g = poly_to_gcd_form(p)
            T = eltype(MP.coefficients(g))
            @test isconcretetype(T)
            @test T <: AbstractFloat
        end

        @testset "heterogeneous complex kinds (ComplexF32 + ComplexF64)" begin
            p = poly_with_coeffs(
                Number[ComplexF32(1, 2), ComplexF64(0, 0.5)],
                (1.0 + 2.0im - v)
            )
            g = poly_to_gcd_form(p)
            T = eltype(MP.coefficients(g))
            @test isconcretetype(T)
            @test T <: Complex
        end

        @testset "MP.gcd works on heterogeneous-coefficient polynomials" begin
            # On the buggy version this used to throw
            # `MethodError(Term{T,M} where T, (::Vector{Term{<:Any, M}},))`
            # via the `isolate_variable` path inside `multivariate_gcd`.
            p1 = poly_with_coeffs(
                Number[Int8(1), Int64(-2), Int64(1)],
                (1 - v) * (1 - v)
            )     # 1 - 2v + v^2
            p2 = poly_with_coeffs(
                Number[Int8(1), Int64(-1)],
                (1 + v^2)
            )             # 1 + v^2 (template; coeffs replaced)
            g1 = poly_to_gcd_form(p1)
            g2 = poly_to_gcd_form(p2)
            @test gcd(g1, g2) isa MP.AbstractPolynomial
        end

        @testset "homogeneous Int32 widens to Int64 (32-bit gcd safety)" begin
            # On 32-bit Julia, integer literals are Int32; homogeneous
            # `Integer.(::Vector{Int32})` used to keep Int32 and then
            # `MP.gcd`/`div_multiple` could DivideError (MomentClosure).
            p = poly_with_coeffs(
                Number[Int32(1), Int32(-2), Int32(1)],
                (1 - v) * (1 - v)
            )
            g = poly_to_gcd_form(p)
            @test eltype(MP.coefficients(g)) === Int64
            @test gcd(g, g) isa MP.AbstractPolynomial
        end

        @testset "BigInt coefficients beyond typemax(Int) stay exact (#1111)" begin
            a = big(10)^19
            p = poly_with_coeffs(Number[a, a], (a + a * v))
            g = poly_to_gcd_form(p)
            @test eltype(MP.coefficients(g)) === BigInt
            @test MP.coefficients(g) == [a, a]
        end
    end
end

@testset "simplify_fractions doesn't crash on heterogeneous coefficients" begin
    # End-to-end repro of the crash surfaced via SymbolicIntegration.jl's
    # difficult-test verifier: a `simplify(num/den; expand=true)` whose num/den
    # both go through `to_poly!` → `safe_gcd` → `poly_to_gcd_form`, where
    # heterogeneous coefficient types (e.g. integers in `num` mixed with
    # rationals/floats in `den`) used to send `MP.gcd` into the abstract-eltype
    # `MethodError` path.
    @syms x

    # Mix of integer, rational, and float coefficients across num and den.
    num = (x^4 - x^3 + 2x^2 - x + 2)
    den = (x - 1) * (x^2 + 2)^2
    @test simplify_fractions(num / den) isa Any   # just must not throw

    # Float ↔ rational mix.
    @test simplify_fractions((1.0 + 0.5 * x - x^2) / ((1 // 2) * x^2 - 1)) isa Any
end

@testset "exact gcd cancellation survives Int64 overflow (#1139)" begin
    @syms x::Real
    val(ex, d) = unwrap_const(substitute(ex, d))
    q(v) = Dict(x => big(v) // 1)

    e = x / (x^2 + 2) + (x^2 + 2)^2 / (x^2 * (x^2 - 2)^2)
    @testset for expand in (false, true)
        s = simplify(e; expand)
        for v in (3 // 10, 19 // 10, -7 // 10, 5 // 2)
            @test val(s, q(v)) == val(e, q(v))
        end
    end

    # Int64 gcd arithmetic overflows here; the true gcd is -3 - x.
    n = -9 + 9x + x^2 + 2x^3 - 8x^4 - 18x^5 - 5x^6
    d = 15 - x - 14x^2 + 2x^3 + 17x^4 + 14x^5 - 6x^6 - 3x^7
    @testset for expand in (false, true)
        s = simplify(n / d; expand)
        @test val(s, q(0)) == -3 // 5
        for v in (3 // 10, 1 // 2, -2 // 5)
            @test val(s, q(v)) == val(n / d, q(v))
        end
        @test val(s, q(-3)) == -921 // 2590
    end

    B1, B2 = big(2)^70 + 1, big(2)^1100
    for (e, at1) in (
            ((B1 * x^2 + (B1 + 1) * x + 1) / (x + 1), B1 + 1),
            ((B2 * x^2 + 2B2 * x + B2) / (x + 1), 2B2),
        )
        @testset for expand in (false, true)
            s = simplify(e; expand)
            @test !SymbolicUtils.isdiv(s)
            @test val(s, Dict(x => 1)) isa Integer
            @test val(s, Dict(x => 1)) == at1
            @test val(s, q(3 // 7)) == val(e, q(3 // 7))
        end
    end

    rng = Random.MersenneTwister(1139)
    rpoly(n) = sum(rand(rng, -20:20) * x^i for i in 0:n) + x^(n + 1)
    for _ in 1:30
        k = rand(rng, -4:4)
        a, b = rpoly(rand(rng, 1:6)), rpoly(rand(rng, 1:6))
        e = expand(a * (x - k)) / expand(b * (x - k))
        s = simplify(e)
        for v in (1 // 3, -2 // 7, 5 // 2)
            iszero(val(b, q(v))) || @test val(s, q(v)) == val(e, q(v))
        end
        iszero(val(b, q(k))) || @test val(s, q(k)) == val(a, q(k)) / val(b, q(k))
    end
end

@testset "Tiny nonzero coefficients do not create common factors" begin
    @syms x y z
    for p in (1.0e-14 * y, (1.0e-17 + 2.0e-17im) * y, 1.0e-14 * y + 1.0e-14 * z)
        @test isequal(simplify_fractions(x / p), x / p)
        @test isequal(simplify_fractions(p / x), p / x)
    end
    @test isequal(simplify_fractions((1.0e-14 * y + 1.0e-14 * y * z) / y), 1.0e-14 + 1.0e-14 * z)
    @test unwrap_const(simplify_fractions((1.0e-14 * y + 1.0e-14 * z) / (y + z))) == 1.0e-14
end

@testset "simplify_div with Rational{BigInt} coefficients (#1082)" begin
    # `to_poly!` keeps whatever concrete coefficient types the expression
    # carries; `safe_gcd` widens the gcd computation to `Rational{Int64}` via
    # `poly_to_gcd_form`. `div_multiple` must divide the *converted* partial
    # polynomials — otherwise it mixes `Rational{BigInt}` and `Rational{Int64}`
    # inside MutableArithmetics' buffered `sub_mul`, which is unimplemented.
    @syms x
    half = big(1) // big(2)
    # Expanded numerator so `quick_cancel` cannot cancel textually.
    num = x^2 + (big(3) // big(2)) * x + half
    den = x + half
    # Must not throw, and must give the same result as the equivalent
    # Rational{Int64} coefficient expression.
    @test isequal(
        simplify_fractions(num / den),
        simplify_fractions((x^2 + (3 // 2) * x + 1 // 2) / (x + 1 // 2))
    )
    @test unwrap_const(simplify_fractions(num / num)) == 1
end

@testset "isone iszero" begin
    @syms a b c d e f g h i
    x = (
        f + (
            (((g * (c^2) * (e^2)) / d - e * h * (c^2)) / b + (-c * e * f * g) / d + c * e * i) /
                (i + ((c * e * g) / d - c * h) / b + (-f * g) / d) - c * e
        ) / b +
            ((g * (f^2)) / d + ((-c * e * f * g) / d + c * f * h) / b - f * i) /
            (i + ((c * e * g) / d - c * h) / b + (-f * g) / d)
    ) / d

    o = (d + (e * ((c * (g + (-d * g) / d)) / (i + (-c * (h + (-e * g) / d)) / b + (-f * g) / d))) / b + (-f * (g + (-d * g) / d)) / (i + (-c * (h + (-e * g) / d)) / b + (-f * g) / d)) / d
    @test SymbolicUtils.fraction_iszero(x)
    @test !SymbolicUtils.fraction_isone(x)
    @test SymbolicUtils.fraction_isone(o)
end

@testset "expand with array reductions and callable-struct operations" begin
    @syms a b x[1:3]
    s = sum(abs2, x .+ 1)
    @test isequal(expand(s), s)
    @test isequal(expand(a * (s + b)), a * s + a * b)
    @test isequal(expand(s / 3), (1 // 3) * s)
end

@testset "simplify cancels BigInt coefficients beyond typemax(Int) (#1111)" begin
    @syms x
    # Issue MWE: 10^19 exceeds typemax(Int) on both 32- and 64-bit.
    a = big(10)^19
    # Safe side of the gate must be derived from typemax(Int): on x86
    # (Int32) big(10)^18 is already past the bound, so hard-coding 10^18
    # made `@test safe_isinteger(b)` fail in CI's 32-bit job.
    b = big(typemax(Int)) ÷ 2
    @test !SymbolicUtils.safe_isinteger(a)
    @test SymbolicUtils.safe_isinteger(b)
    @eqtest simplify((a * x + a) / (a * x)) == (1 + x) / x
    @eqtest simplify((b * x + b) / (b * x)) == (1 + x) / x
end

@testset "simplify survives rational coefficients too large for Int64" begin
    @syms x
    ex = ((3 + 2x) * (x - (big(10)^25) // 7)^2) / (x + 3 // 2)
    s = simplify(ex)
    for v in (3, -5 // 2, big(10)^30)
        @test unwrap_const(substitute(s, Dict(x => v))) ==
            unwrap_const(substitute(ex, Dict(x => v)))
    end
end

@testset "Packed expansion of multi-addend sums" begin
    @syms a b
    rawsum(args...) = Term{SymReal}(+, collect(args); type = Real)

    @test isequal(expand(rawsum(a)), a)
    @test isequal(expand(rawsum(2a, 0.5a, b)), 2.5a + b)
    @test isequal(expand(rawsum(2a, (1 // 3) * a, b)), (7 // 3) * a + b)

    large = Int64(2)^53 + 1
    @test isequal(expand(rawsum(b, 0.5a, -0.5a, large * a)), b + large * a)
    @test isequal(expand(rawsum(0.5a, -0.5a, 0.5b, -0.5b)), SymbolicUtils.Const{SymReal}(0))

    @syms c
    sub = rawsum(a, b, c)
    lhs = rawsum(sub, -b, 5c, 3b, -a, 7a, sub)
    @test isequal(expand(lhs), 8a + 4b + 7c)
    @test isequal(expand(sub), a + b + c)
    @test isequal(expand(lhs), 8a + 4b + 7c)

    @syms x[1:100] y[1:100]
    p = SymbolicUtils.add_worker(SymReal, [x[i] for i in 1:100]) *
        SymbolicUtils.add_worker(SymReal, [y[i] for i in 1:100])
    tail = repeat([a, -a], 100)
    @test isequal(expand(rawsum(p, -p, b, tail...)), b)

    den = typemax(Int)
    @test isequal(
        expand(rawsum(a / den, a / 2, b)),
        (1 // big(den) + 1 // 2) * a + b,
    )
end

@testset "Packed expansion preserves surviving term order" begin
    @syms x z
    rawsum(args...) = Term{SymReal}(+, collect(args); type = Real)
    rawmul(args...) = Term{SymReal}(*, collect(args); type = Real)
    h = 2.0^-54
    p = rawsum(z, x, -x^2, h * x^4, -z)
    q = rawsum(x^7, x^6, x^4)
    other = x^7 + x^5 - x^9 - x^6 + h * x^11 + h * x^10
    @test isequal(expand(rawsum(rawmul(p, q), -other)), h * x^8)
end

@testset "Packed polynomial accumulator cancellation" begin
    r = SymbolicUtils.pzero(SymReal)
    index = @inferred SymbolicUtils._poly_add_index(r)
    term = SymbolicUtils.pvar(SymReal, 1, 1)
    negterm = SymbolicUtils.pscale(SymReal, term, -1)

    compactions = 0
    for _ in 1:130
        @inferred SymbolicUtils._poly_add_into!(r, index, term)
        next_index = @inferred SymbolicUtils._compact_poly_add!(r, index)
        if next_index !== index
            compactions += 1
            @test SymbolicUtils.nterms(r) == 1
        end
        index = next_index
        @test SymbolicUtils.nterms(r) <= 64
        SymbolicUtils._poly_add_into!(r, index, negterm)
        index = SymbolicUtils._compact_poly_add!(r, index)
        @test isempty(index.slots)
        @test index.live == 0
        @test SymbolicUtils.nterms(r) <= 64
    end
    @test compactions >= 2
end

@testset "Packed polynomial accumulator hash collision" begin
    a = SymbolicUtils.pvar(SymReal, 1, 1)
    b = SymbolicUtils.pvar(SymReal, 2, 1)
    key = UInt64(1)
    a.keys[1] = b.keys[1] = key
    h = 2.0^-54
    r = SymbolicUtils.pzero(SymReal)
    index = SymbolicUtils._poly_add_index(r)

    SymbolicUtils._poly_add_into!(r, index, a)
    SymbolicUtils._poly_add_into!(r, index, b)
    @test index.collisions[key] == [1, 2]
    rebuilt = SymbolicUtils._poly_add_index(r)
    @test rebuilt.collisions[key] == [1, 2]
    @test rebuilt.live == 2

    for term in (SymbolicUtils.pscale(SymReal, b, -1), SymbolicUtils.pscale(SymReal, a, -1), SymbolicUtils.pscale(SymReal, a, h))
        SymbolicUtils._poly_add_into!(r, index, term)
    end
    SymbolicUtils._pdrop_zeros!(r)
    @test index.live == 1
    @test isempty(index.collisions)
    @test SymbolicUtils.nterms(r) == 1
    @test only(r.monos) == only(a.monos)
    @test only(r.coeffs) === h

    r = SymbolicUtils.PackedPoly{SymReal}(
        [only(a.monos), only(b.monos), only(a.monos)], Number[h, h, 1], fill(key, 3)
    )
    index = SymbolicUtils._poly_add_index(r)
    SymbolicUtils._poly_add_into!(r, index, SymbolicUtils.pscale(SymReal, a, -1))
    SymbolicUtils._poly_add_into!(r, index, SymbolicUtils.pscale(SymReal, b, -h))
    SymbolicUtils._pdrop_zeros!(r)
    @test SymbolicUtils.nterms(r) == 1
    @test only(r.monos) == only(a.monos)
    @test only(r.coeffs) === h

    @syms x y z
    tab = SymbolicUtils.PackedPolyTable{SymReal}()
    for atom in (x, y, z)
        SymbolicUtils.var_id!(tab, atom)
    end
    c = SymbolicUtils.pvar(SymReal, 3, 1)
    r = SymbolicUtils.PackedPoly{SymReal}(
        [only(a.monos), only(b.monos), only(a.monos), only(c.monos)],
        Number[2, 1, -1, 1], fill(key, 4)
    )
    index = SymbolicUtils._poly_add_index(r)
    δ = eps(1.0)
    SymbolicUtils._poly_add_into!(r, index, SymbolicUtils.pscale(SymReal, a, -(1 + δ)))
    SymbolicUtils._pdrop_zeros!(r)
    @test isequal(SymbolicUtils._from_ppoly(tab, r), y + z - δ * x)

    seed() = SymbolicUtils.PackedPoly{SymReal}(
        [only(a.monos), only(b.monos), only(a.monos), only(c.monos)],
        Number[2, 1, -1, 1], fill(key, 4)
    )
    r = seed()
    index = SymbolicUtils._poly_add_index(r)
    addend = SymbolicUtils.PackedPoly{SymReal}(
        [only(c.monos), only(a.monos)], Number[-1, -(1 + δ)], fill(key, 2)
    )
    SymbolicUtils._poly_add_into!(r, index, addend)
    SymbolicUtils._pdrop_zeros!(r)
    @test isequal(SymbolicUtils._from_ppoly(tab, r), y - δ * x)

    r = seed()
    index = SymbolicUtils._poly_add_index(r)
    c.keys[1] = key
    SymbolicUtils._poly_add_into!(r, index, SymbolicUtils.pscale(SymReal, c, -1))
    SymbolicUtils._poly_add_into!(r, index, SymbolicUtils.pscale(SymReal, a, -(1 + δ)))
    SymbolicUtils._pdrop_zeros!(r)
    @test isequal(SymbolicUtils._from_ppoly(tab, r), y)

    r = SymbolicUtils.pscale(SymReal, a, 2)
    index = SymbolicUtils._poly_add_index(r)
    addend = SymbolicUtils.PackedPoly{SymReal}(
        [only(a.monos), only(a.monos)], Number[-2, 3], fill(key, 2)
    )
    SymbolicUtils._poly_add_into!(r, index, addend)
    @test index.live == 1
    @test index.slots[key] == 1
    @test r.coeffs == Number[3]
end

@testset "Rational{Int64} coefficient products that overflow Int64" begin
    @syms a b
    big_den = 1_000_000_000_000
    ex = ((1 // 3) * a + (1 // big_den) * b)^2 / (a + b)
    @test isequal(simplify(ex), ex)
    @test isequal(simplify_fractions(ex), ex)

    e = expand(((1 // 3) * a + (1 // big_den) * b)^2)
    @test isequal(e, (1 // 9) * a^2 + (2 // (3big_den)) * a * b + (1 // big(big_den)^2) * b^2)

    @syms c
    const_types(ex) = Set(
        typeof(unwrap_const(x)) for t in arguments(ex)
            for x in (iscall(t) ? arguments(t) : (t,)) if SymbolicUtils.isconst(x)
    )
    mixed = expand((0.5c + (1 // 3) * a + (1 // big_den) * b)^2)
    @test !any(T -> T <: Union{BigFloat, Complex{BigFloat}}, const_types(mixed))
    @test Float64 in const_types(mixed)
    user_big = expand((big(1) / 3 * c + (1 // 3) * a + (1 // big_den) * b)^2)
    @test BigFloat in const_types(user_big)

    num = expand((a + (1 // big_den) * b)^2 * (a - b))
    s = simplify_fractions(num / (a + (1 // big_den) * b))
    @test !occursin("a + (1//1000000000000)*b", repr(s))
    for (va, vb) in ((2, 3), (-1 // 5, 7), (big(10)^13, 1))
        @test unwrap_const(substitute(s, Dict(a => va, b => vb))) ==
            (va + vb // big(big_den)) * (va - vb)
    end
end

@testset "dividing a polynomial by a rational constant" begin
    @syms x y
    poly_to_bs = Dict{SymbolicUtils.PolyVarT, SymbolicUtils.BasicSymbolic{SymReal}}()
    bs_to_poly = Dict{SymbolicUtils.BasicSymbolic{SymReal}, SymbolicUtils.PolyVarT}()
    poly = SymbolicUtils.to_poly!(poly_to_bs, bs_to_poly, (x + y) / (2 // 3))
    back = SymbolicUtils.from_poly(poly_to_bs, poly)
    @test isequal(expand(back), expand((3 // 2) * x + (3 // 2) * y))
end

@testset "packed integer coefficient overflow" begin
    @syms x y
    a = Int64(1) << 32
    limit = typemax(Int64)
    # Individual product wraps to zero in the unpatched backend.
    @test isequal(expand((a * x + 1) * (a * y + 1)), big(a)^2 * x * y + a * x + a * y + 1)
    # Individual products fit, but the x*y inner product does not.
    @test isequal(expand((limit * x + y) * (x + y)), limit * x^2 + (big(limit) + 1) * x * y + y^2)
    # Separately converted addends overflow when equal monomials are merged.
    @test isequal(expand(term(+, term(*, limit, x), x)), (big(limit) + 1) * x)
    # A positive partial sum overflows before later terms reduce it to 1.
    @test isequal(expand(term(+, term(*, limit, x), x, term(*, -limit, x))), x)
    # A wrapped intermediate product would be dropped before its cancellation.
    @test isequal(expand(term(+, (a * x + 1) * (a * y + 1), term(*, -(big(a)^2), x, y))), 1 + a * x + a * y)
    # A numeric-only explicit power tests the constant path.
    @test unwrap_const(expand(term(^, 2, 70))) == big(2)^70
    # All initial coefficients are implicit units, including on the retry.
    @test isequal(
        expand((x + y)^70),
        SymbolicUtils.add_worker(SymbolicUtils.SymReal, [binomial(big(70), i) * x^i * y^(70 - i) for i in 0:70])
    )
    # The widened zero power also introduces a unit coefficient.
    @test unwrap_const(expand(term(^, x, 0))) === 1
    @test unwrap_const(expand(term(^, term(+, term(^, x, 0), term(^, y, 0)), 70))) == big(2)^70
    # Mixed signed and unsigned coefficients retain their exact values.
    @test isequal(expand((UInt(3) * x - y) * (x + y)), big(3) * x^2 + 2 * x * y - y^2)
    # Other standard coefficient types and ordinary cancellation.
    @test isequal(expand((x + 2 * y)^2), x^2 + 4 * x * y + 4 * y^2)
    @test isequal(expand((x + y) * (x - y)), x^2 - y^2)
    @test isequal(expand((x + y / 2)^2), x^2 + x * y + (1 // 4) * y^2)
    @test isequal(expand((x + y / 2.5)^2), x^2 + 0.8 * x * y + 0.16000000000000003 * y^2)
end
