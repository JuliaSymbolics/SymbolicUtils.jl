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

@testset "expand and simplify_fractions with complex(re, im) terms (#921)" begin
    @syms a::Real b::Real
    c2 = Term{SymReal}(complex, SymbolicUtils.ArgsT{SymReal}((a, b)); type = Complex{Real})
    @test isequal(expand(c2), c2)
    @test unwrap_const(expand(c2 - (a + im * b))) == 0
    @test unwrap_const(simplify(c2 - (a + im * b); expand = true)) == 0
    @test isequal(simplify(c2), c2)
    @test isequal(real(c2), a)
    @test isequal(imag(c2), b)

    # Nested algebraic arguments and recurse = false
    c_nested = Term{SymReal}(complex, SymbolicUtils.ArgsT{SymReal}((a * (b + 1), b * (a - 1))); type = Complex{Real})
    @test isequal(
        expand(c_nested),
        Term{SymReal}(complex, SymbolicUtils.ArgsT{SymReal}((a + a * b, a * b - b)); type = Complex{Real}),
    )
    @test unwrap_const(simplify(c_nested - (a * b + a + im * a * b - im * b); expand = true)) == 0
    c_rec = Term{SymReal}(complex, SymbolicUtils.ArgsT{SymReal}((sin(a * (b + 1)), b)); type = Complex{Real})
    @test isequal(expand(c_rec, false), c_rec)
    @test isequal(
        expand(c_rec, true),
        Term{SymReal}(complex, SymbolicUtils.ArgsT{SymReal}((sin(a * b + a), b)); type = Complex{Real}),
    )

    # Unary complex remains opaque
    c1 = Term{SymReal}(complex, SymbolicUtils.ArgsT{SymReal}((a,)); type = Complex{Real})
    @test isequal(expand(c1), c1)

    # Literal operands fold directly via complex without introducing NaN
    c_inf = Term{SymReal}(
        complex,
        SymbolicUtils.ArgsT{SymReal}((SymbolicUtils.Const{SymReal}(0.0), SymbolicUtils.Const{SymReal}(Inf)));
        type = Complex{Float64},
    )
    @test unwrap_const(expand(c_inf)) === ComplexF64(0.0, Inf)
    c_inf2 = Term{SymReal}(
        complex,
        SymbolicUtils.ArgsT{SymReal}((SymbolicUtils.Const{SymReal}(2.0), SymbolicUtils.Const{SymReal}(Inf)));
        type = Complex{Float64},
    )
    @test unwrap_const(expand(c_inf2)) === ComplexF64(2.0, Inf)

    # Widening path on exact rational overflow
    big_den = 1_000_000_000_000
    c_rat = Term{SymReal}(complex, SymbolicUtils.ArgsT{SymReal}(((1 // 3) * a, (1 // big_den) * b)); type = Complex{Real})
    @test isequal(
        expand(c_rat^2),
        Term{SymReal}(
            complex,
            SymbolicUtils.ArgsT{SymReal}(((1 // 9) * a^2 - (1 // big(big_den)^2) * b^2, (2 // (3 * big_den)) * a * b));
            type = Complex{Real},
        ),
    )
    @test unwrap_const(expand(c_rat^2 - ((1 // 9) * a^2 + (2im // (3 * big_den)) * a * b - (1 // big(big_den)^2) * b^2))) == 0

    # Widening path on integer overflow, in products and sums of complex coefficients
    big_int = Int64(1) << 32
    c_int = Term{SymReal}(complex, SymbolicUtils.ArgsT{SymReal}((a, big_int * b)); type = Complex{Real})
    c_int_sq = expand(c_int^2)
    @test isequal(real(c_int_sq), a^2 - big(big_int)^2 * b^2)
    @test isequal(imag(c_int_sq), 2 * big_int * a * b)
    c_max = Term{SymReal}(complex, SymbolicUtils.ArgsT{SymReal}((a, typemax(Int64) * b)); type = Complex{Real})
    @test isequal(imag(expand(term(+, c_max, im * b))), (big(typemax(Int64)) + 1) * b)

    # SafeReal variant
    xs = SymbolicUtils.Sym{SafeReal}(:x; type = Real)
    ys = SymbolicUtils.Sym{SafeReal}(:y; type = Real)
    cs = Term{SafeReal}(complex, SymbolicUtils.ArgsT{SafeReal}((xs, ys)); type = Complex{Real})
    @test isequal(expand(cs), cs)
    @test unwrap_const(simplify(cs - (xs + im * ys); expand = true)) == 0

    # _to_poly! / simplify_fractions consistency
    @test unwrap_const(simplify_fractions((c2 - (a + im * b)) / a)) == 0
    @test isequal(simplify_fractions((c2 * (a + b)) / (a + im * b)), a + b)

    # Zero imaginary part and signed-zero real part stay intact to preserve Complex domain and branch cuts
    @syms af::Float64 bf::Float64
    c_pos0 = Term{SymReal}(complex, SymbolicUtils.ArgsT{SymReal}((af, SymbolicUtils.Const{SymReal}(0.0))); type = ComplexF64)
    c_neg0 = Term{SymReal}(complex, SymbolicUtils.ArgsT{SymReal}((af, SymbolicUtils.Const{SymReal}(-0.0))); type = ComplexF64)
    c_re_neg0 = Term{SymReal}(complex, SymbolicUtils.ArgsT{SymReal}((SymbolicUtils.Const{SymReal}(-0.0), bf)); type = ComplexF64)
    c_cancel_im = Term{SymReal}(complex, SymbolicUtils.ArgsT{SymReal}((af, bf * (af + 1) - bf * af - bf)); type = ComplexF64)
    @test isequal(expand(c_pos0), c_pos0) && symtype(expand(c_pos0)) === ComplexF64
    @test isequal(expand(c_neg0), c_neg0) && signbit(unwrap_const(arguments(expand(c_neg0))[2]))
    @test isequal(expand(c_re_neg0), c_re_neg0) && signbit(unwrap_const(arguments(expand(c_re_neg0))[1]))
    @test symtype(expand(c_cancel_im)) === ComplexF64
    @test isequal(simplify_fractions((c_pos0 * (a + b)) / (a + b)), c_pos0)
    @test symtype(simplify_fractions((c_cancel_im * (a + b)) / (a + b))) === ComplexF64

    # Floating-point component semantics (Inf, NaN, signed zeros) supplied after
    # expansion and distributed-numerator fraction cancellation
    @syms xf::Float64 yf::Float64 zf::Float64
    eval_folded(ex, d) = unwrap_const(substitute(ex, d; fold = Val(true)))
    eval_generated(ex, syms, vals) = Base.invokelatest(eval(:($(Expr(:tuple, syms...)) -> $(SymbolicUtils.Code.toexpr(ex)))), vals...)
    tf = term(complex, xf, yf)
    tf_exp = expand(tf)
    tf_sf = simplify_fractions((zf * tf + tf) / (zf + 1))
    @test !SymbolicUtils.isdiv(tf_sf)
    for (vx, vy, vz) in (
            (2.0, 3.0, 2.0),
            (2.0, Inf, 2.0),
            (Inf, 2.0, 2.0),
            (0.0, Inf, 2.0),
            (NaN, 2.0, 2.0),
            (2.0, NaN, 2.0),
            (-0.0, 0.0, 2.0),
            (0.0, -0.0, 2.0),
            (-0.0, -0.0, 2.0),
        )
        ref = complex(vx, vy)
        for ex in (tf_exp, tf_sf)
            v_sub = eval_folded(ex, Dict(xf => vx, yf => vy, zf => vz))
            v_gen = eval_generated(ex, (:xf, :yf, :zf), (vx, vy, vz))
            @test isequal(v_sub, ref)
            @test isequal(v_gen, ref)
            if !isnan(vx) && !isnan(vy)
                @test isequal(angle(v_sub), angle(ref))
                @test isequal(angle(v_gen), angle(ref))
            end
        end
    end
    # Non-finite and negative-zero literal complex terms survive fraction cancellation
    sf_inf_lit = simplify_fractions((zf * c_inf + c_inf) / (zf + 1))
    @test isequal(eval_folded(sf_inf_lit, Dict(zf => 2.0)), ComplexF64(0.0, Inf))
    c_nz_lit = term(complex, -0.0, 2.0)
    sf_nz_lit = simplify_fractions((zf * c_nz_lit + c_nz_lit) / (zf + 1))
    @test isequal(eval_folded(sf_nz_lit, Dict(zf => 2.0)), complex(-0.0, 2.0))

    # Constructor promotion is preserved when a zero component would vanish
    @syms k::Int64
    t_prom = term(complex, 0.0, k)
    t_prom_exp = expand(t_prom)
    @test symtype(t_prom_exp) === ComplexF64
    @test eval_folded(t_prom_exp, Dict(k => 2)) === complex(0.0, 2)
    t_prom_sq = expand(t_prom^2)
    @test eval_folded(t_prom_sq, Dict(k => 4_000_000_000)) === complex(0.0, 4_000_000_000)^2
    @test eval_generated(t_prom_sq, (:k,), (4_000_000_000,)) === complex(0.0, 4_000_000_000)^2

    # Exact integer complex coefficients stay exact under fraction cancellation
    @syms ai::Int64 bi::Int64 zi::Int64
    ti = term(complex, ai, bi)
    ti_sf = simplify_fractions((zi * ti + ti) / (zi + 1))
    @test !SymbolicUtils.isdiv(ti_sf)
    for (va, vb, vz) in ((2, 3, 2), (2^53 + 1, 3, 2))
        ref = complex(va, vb)
        @test eval_folded(ti_sf, Dict(ai => va, bi => vb, zi => vz)) === ref
        @test eval_generated(ti_sf, (:ai, :bi, :zi), (va, vb, vz)) === ref
    end

    # Zero-imaginary fallback reuses the converted imaginary polynomial (linear cost)
    function zero_imag_chain(n)
        t = term(complex, xf, yf)
        for _ in 1:n
            t = term(complex, xf, term(*, 0, term(imag, t)))
        end
        return t
    end
    expand(zero_imag_chain(1))
    c6 = zero_imag_chain(6)
    c14 = zero_imag_chain(14)
    r6 = @timed expand(c6)
    r14 = @timed expand(c14)
    @test symtype(r6.value) === ComplexF64
    @test symtype(r14.value) === ComplexF64
    @test r14.bytes < 5 * r6.bytes
    p2b = Dict{SymbolicUtils.PolyVarT, SymbolicUtils.BasicSymbolic{SymReal}}()
    b2p = Dict{SymbolicUtils.BasicSymbolic{SymReal}, SymbolicUtils.PolyVarT}()
    SymbolicUtils.to_poly!(p2b, b2p, zero_imag_chain(1), true)
    tp6 = @timed SymbolicUtils.to_poly!(
        Dict{SymbolicUtils.PolyVarT, SymbolicUtils.BasicSymbolic{SymReal}}(),
        Dict{SymbolicUtils.BasicSymbolic{SymReal}, SymbolicUtils.PolyVarT}(),
        c6,
        true,
    )
    tp14 = @timed SymbolicUtils.to_poly!(
        Dict{SymbolicUtils.PolyVarT, SymbolicUtils.BasicSymbolic{SymReal}}(),
        Dict{SymbolicUtils.BasicSymbolic{SymReal}, SymbolicUtils.PolyVarT}(),
        c14,
        true,
    )
    @test tp14.bytes < 5 * tp6.bytes
end

@testset "complex terms keep their domain, components and cancellation" begin
    cterm(re, im; type) = Term{SymReal}(complex, SymbolicUtils.ArgsT{SymReal}((re, im)); type)
    evaluate(ex, vars, vals) = eval(SymbolicUtils.Code.toexpr(SymbolicUtils.Code.Func(vars, [], ex)))
    call(ex, vars, vals) = Base.invokelatest(evaluate(ex, vars, vals), vals...)

    # The imaginary parts cancel, but the result stays in the domain of `sqrt`
    @syms x::Float64 y::Float64
    q = term(+, cterm(x, y; type = ComplexF64), cterm(x, -y; type = ComplexF64); type = ComplexF64)
    @test symtype(expand(q)) <: Complex
    @test call(expand(q), [x, y], (-2.0, 3.0)) == -4.0
    @test call(expand(term(sqrt, q; type = ComplexF64)), [x, y], (-2.0, 3.0)) ≈ 2.0im
    @test unwrap_const(expand(q - 2 * cterm(x, 0.0 * x + y; type = ComplexF64) + 2im * y)) == 0

    # `Number` operands may be bound to complex values or infinities, so they stay opaque
    @syms r::Number s::Number d::Real
    c = cterm(r, s; type = Complex{Real})
    for ex in (expand(c), simplify_fractions((c * d + c) / (d + 1)))
        @test isequal(ex, c)
        for vals in ((2.0, Inf), (2.0, 3.0), (-0.0, 0.0))
            @test isequal(call(ex, [r, s], vals), complex(vals...))
        end
    end

    # A common factor that contains a complex term still cancels
    @syms a::Int64 b::Int64
    t = cterm(a, b; type = Complex{Int64})
    @test isequal(simplify_fractions((t^2 + t) / (t + 1)), t)
    @test isequal(simplify_fractions((a * t + t) / (a + 1)), t)
    @test unwrap_const(simplify_fractions((t + 1) / (a + im * b + 1))) == 1
end
