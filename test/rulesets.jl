using Random: shuffle, seed!
import ForwardDiff
using TermInterface: maketerm
using SymbolicUtils
using SymbolicUtils: Const, getdepth, Rewriters, Sym, Term, term, unwrap_const, evaluate, _iszero

include("utils.jl")

@testset "Normalize integral rationals in shared expressions" begin
    normalize(x) = simplify(x; rewriter = identity, simplify_fractions = false)
    @test normalize(4 // 2) === 2
    @test normalize(3 // 2) === 3 // 2

    for T in (SymReal, SafeReal, TreeReal)
        x = Sym{T}(:x; type = Real)
        y = Sym{T}(:y; type = Real)
        @test normalize(x) === x
        @test (@allocated normalize(x)) == 0
        call(args...) = term(hypot, args...; vartype = T, type = Real, shape = SymbolicUtils.ShapeVecT())
        plain = call(x, y)
        @test normalize(plain) === plain
        empty = term(tuple; vartype = T, type = Tuple{})
        @test normalize(empty) === empty

        branch(tag, literal) = setmetadata(call(x, literal, 3 // 2), Int, tag)
        left, right = branch(:left, 4 // 2), branch(:right, 4 // 2)
        dag = call(left, right)
        expected = call(branch(:left, 2), branch(:right, 2))
        for _ in 1:12
            dag = call(dag, dag)
            expected = call(expected, expected)
        end
        root = normalize(setmetadata(dag, Int, :root))
        @test isequal(root, expected)
        @test getmetadata(root, Int) === :root
        result = root
        for _ in 1:12
            args = arguments(result)
            @test args[1] === args[2]
            result = args[1]
        end
        a, b = arguments(result)
        @test getmetadata(a, Int) === :left
        @test getmetadata(b, Int) === :right
        @test unwrap_const(arguments(a)[2]) === 2
        @test unwrap_const(arguments(b)[3]) === 3 // 2
        @test unwrap_const(arguments(left)[2]) === 2 // 1
        @test normalize(root) === root

        dag18 = left
        for _ in 1:17
            dag18 = call(dag18, dag18)
        end
        normalize(dag18)
        @test (@allocated normalize(dag18)) < 1_000_000
    end
end

@testset "Exact rational powers in simplification" begin
    @syms x
    literal_power = term(^, 2, 1 // 2)
    @test isequal(simplify(literal_power), literal_power)
    meta = Base.ImmutableDict{DataType, Any}(Int, 1)
    rebuilt = maketerm(typeof(literal_power), ^, arguments(literal_power), meta)
    @test isequal(rebuilt, literal_power)
    @test iscall(rebuilt) && getmetadata(rebuilt, Int) == 1
    @test unwrap_const(maketerm(typeof(literal_power), ^, (1 // 3, 2 // 1), nothing)) === 1 // 9
    @test unwrap_const(maketerm(typeof(literal_power), ^, (3, 2 // 1), nothing)) === 9
    @test unwrap_const(simplify(term(^, 2, 0.5))) === sqrt(2)
    residual = simplify(((2x)^(1 // 2))^2 - 2x)
    @test unwrap_const(substitute(residual, Dict(x => 1); fold = Val(true))) === 0
end

@testset "Rebuilding integral rational powers" begin
    @syms x
    for wrap in (identity, Const{SymReal})
        large = unwrap_const(maketerm(typeof(x), ^, (wrap(3), wrap(40 // 1)), nothing))
        @test large isa BigInt && large == big(3)^40
        @test let ratio = unwrap_const(maketerm(typeof(x), ^, (wrap(3 // 2), wrap(40 // 1)), nothing))
            ratio isa Rational{BigInt} && ratio == (big(3) // 2)^40
        end
        @test unwrap_const(maketerm(typeof(x), ^, (wrap(2), wrap(-1 // 1)), nothing)) === 1 // 2
        @test_throws DomainError maketerm(typeof(x), ^, (wrap(-2), wrap(1 // 2)), nothing)
    end
    @test unwrap_const(substitute(term(^, x, -1 // 1), Dict(x => 2))) === 1 // 2
    for (base, exponent) in ((π, -1 // 1), (0, -1 // 1), (0 + 0im, -1 // 1), (0 // 1, -1 // 1), (complex(-0.0, 0.0), 3 // 1))
        expected = base^exponent
        @test isequal(unwrap_const(substitute(term(^, x, exponent), Dict(x => base))), expected)
        for wrap in (identity, Const{SymReal})
            @test isequal(unwrap_const(maketerm(typeof(x), ^, (wrap(base), wrap(exponent)), nothing)), expected)
        end
    end
    @test unwrap_const(substitute(term(^, x, -1 // 1), Dict(x => true))) === 1 // 1
    @test unwrap_const(maketerm(typeof(x), ^, (Const{SymReal}(true), Const{SymReal}(-1 // 1)), nothing)) === 1 // 1
end

@testset "Symbolic variants of exact square roots" begin
    for variant in (SafeReal, TreeReal)
        expected = 2 * term(sqrt, 2; vartype = variant)
        for exponent in (big(1) // 2, Int32(1) // Int32(2))
            @test let result = simplify(term(^, 8, exponent; vartype = variant))
                vartype(result) === variant && isequal(result, expected)
            end
        end
        @test isequal(simplify(term(sqrt, 8; vartype = variant)), expected)
    end
end

@testset "Rebuilding negative fractional powers of zero" begin
    @syms x
    for exponent in (-1 // 2, -2 // 3)
        for wrap in (identity, Const{SymReal})
            p = maketerm(typeof(x), ^, (wrap(0), wrap(exponent)), nothing)
            @test isequal(unwrap_const.((p, p - p, p * 0)), (Inf, NaN, NaN))
        end
        p = substitute(term(^, x, exponent), Dict(x => 0))
        @test isequal(unwrap_const.((p, p - p, p * 0)), (Inf, NaN, NaN))
    end
end

@testset "Substituting zero into fractional reciprocals" begin
    for variant in (SymReal, SafeReal)
        x = Sym{variant}(:x; type = Real)
        replacements = Dict(x => 0)
        for base in (x, 2x), exponent in (-1 // 2, -2 // 3)
            expr = base^exponent
            p = substitute(expr, replacements)
            @test unwrap_const(p) === 1 // 0
            @test_throws DivideError unwrap_const(p * 0)
            @test unwrap_const(substitute(expr, replacements; fold = Val(true))) === Inf
        end
    end
end

@testset "Fractional powers of large integer products" begin
    for variant in (SymReal, SafeReal), value in (Int32(100_000), Int64(4_000_000_000))
        x, y = Sym{variant}(:x; type = Real), Sym{variant}(:y; type = Real)
        replacements = Dict(x => value, y => value)
        for fold in (Val(false), Val(true))
            result = substitute((x * y)^(1 // 2), replacements; fold)
            @test fold === Val(true) || iscall(result)
            root = unwrap_const(evaluate(result))
            @test root ≈ Float64(value) rtol = 4eps(Float64)
        end
        root = unwrap_const(substitute((2x * y)^(1 // 2), replacements; fold = Val(true)))
        @test root ≈ sqrt(2) * value rtol = 4eps(Float64)
    end
    @syms x
    n = 4_000_000_000
    for (scale, value) in ((-n, -n), (complex(n, n), n))
        root = unwrap_const(substitute((scale * x)^(1 // 2), Dict(x => value); fold = Val(true)))
        @test root ≈ sqrt(big(scale) * value) rtol = 4eps(Float64)
    end
end

@testset "Scaled SafeReal square roots" begin
    s = Sym{SafeReal}(:s; type = Real)
    q = simplify((4 * s^2)^(1 // 2))
    @test isequal(q, 2 * term(abs, s; vartype = SafeReal))
    for value in (-3, 3)
        @test unwrap_const(substitute(q, Dict(s => value); fold = Val(true))) == 6
    end
end

@testset "Scaled powers of a single large integer factor" begin
    for variant in (SymReal, SafeReal)
        x = Sym{variant}(:x; type = Real)
        square_root = (4x^2)^(1 // 2)
        cube_root = (8x^2)^(1 // 3)
        odd_root = (4x^3)^(1 // 2)
        for n in (Int32(50_000), Int32(100_000)), value in (n, -n), prepare in (identity, simplify)
            at(p) = unwrap_const(substitute(prepare(p), Dict(x => value); fold = Val(true)))
            @test at(square_root) == 2abs(big(value))
            @test at(cube_root) ≈ cbrt(8big(value)^2) rtol = 4eps(Float64)
            value > 0 && @test at(odd_root) ≈ 2sqrt(big(value)^3) rtol = 4eps(Float64)
        end
        # an `abs` factor must not be wrapped again: `abs(abs(x))` cannot be simplified for `SafeReal`
        nested = simplify((4 * term(abs, x; vartype = variant)^2)^(1 // 2))
        @test unwrap_const(substitute(nested, Dict(x => -3); fold = Val(true))) == 6
        u = Sym{variant}(:u; type = Number)
        @test isequal((4u^2)^(1 // 2), term(^, 4, 1 // 2; vartype = variant) * u)
    end
end

@testset "Chain, Postwalk and Fixpoint" begin
    @syms w z α::Real β::Real

    r1 = @rule ~x + ~x => 2 * (~x)
    r2 = @acrule ~x * +(~~ys) => sum(map(y -> ~x * y, ~~ys))

    rset = Rewriters.Postwalk(Rewriters.Chain([r2]))
    @test getdepth(rset) == typemax(Int)

    ex = 2 * (w + w + α + β)

    @eqtest rset(ex) == (((2 * w) + (2 * w)) + (2 * α)) + (2 * β)
    @eqtest Rewriters.Fixpoint(rset)(ex) == ((2 * (2 * w)) + (2 * α)) + (2 * β)
end

@testset "Numeric" begin
    @syms a::Integer b c d x::Real y::Number z
    # Integral-rational normalization must work when rational forms are interned
    # first (no prior Int coeff/exponent for these shapes in the hash-cons cache).
    has_integral_rational(ex) = !SymbolicUtils.iscall(ex) ?
        (unwrap_const(ex) isa Rational && denominator(unwrap_const(ex)) == 1) :
        any(has_integral_rational, arguments(ex))
    @test unwrap_const(simplify(1 // 1)) === 1
    integral_rational_sum = simplify((1 // 1) + x)
    @test any(arg -> unwrap_const(arg) === 1, arguments(integral_rational_sum))
    @test unwrap_const(last(arguments(simplify(x^(2 // 1))))) === 2
    fractional_rational_sum = simplify((1 // 2) + x)
    @test any(arg -> unwrap_const(arg) === 1 // 2, arguments(fractional_rational_sum))
    rational_coefficients = simplify((2 // 1) * x + (3 // 1) * y)
    @test !has_integral_rational(rational_coefficients)
    @test isequal(2 * x, (2 // 1) * x) # non-full isequal still ignores coeff type
    @test !has_integral_rational(simplify(x^(2 // 1) * y))
    @test isequal(simplify(x^(2 // 1) * y), x^2 * y)
    @test !has_integral_rational(simplify(sin((2 // 1) * x + (3 // 1) * y)))
    @test !has_integral_rational(simplify(((2 // 1) * x + y) / z))
    @test !has_integral_rational(simplify(x^(1 // 2) * x^(3 // 2) * y + z))
    @syms A[1:2]
    @test !has_integral_rational(simplify((2 // 1) * A[1] + A[2]))
    @test !has_integral_rational(simplify((1 // 1) + x; rewriter = Rewriters.Empty()))
    typed_term = Term{SymReal}(identity, [x, 2 // 1]; type = Complex{Float64})
    @test SymbolicUtils.symtype(simplify(typed_term)) === Complex{Float64}

    @eqtest simplify(Term{SymReal}(conj, [x]; type = Real)) == x
    @eqtest simplify(Term{SymReal}(real, [x]; type = Real)) == x
    @eqtest unwrap_const(simplify(Term{SymReal}(imag, [x]; type = Real))) == 0
    @eqtest simplify(Term{SymReal}(imag, [y]; type = Real)) == imag(y)
    @eqtest simplify(x - y) == x + -1 * y
    @eqtest simplify(x - sin(y)) == x + -1 * sin(y)
    @eqtest simplify(-sin(x)) == -1 * sin(x)
    @eqtest simplify(1 * x * 2) == 2 * x
    @eqtest simplify(1 + x + 2) == 3 + x
    @eqtest simplify(b * b) == b^2 # tests merge_repeats
    @eqtest simplify((a * b)^2) == a^2 * b^2
    @eqtest simplify((a * b)^c) == (a * b)^c

    @eqtest simplify(1x + 2x) == 3x
    @eqtest simplify(3x + 2x) == 5x

    @eqtest simplify(a + b + (x * y) + c + 2 * (x * y) + d) == simplify((3 * x * y) + a + b + c + d)
    @eqtest simplify(a + b + 2 * (x * y) + c + 2 * (x * y) + d) == simplify((4 * x * y) + a + b + c + d)

    @eqtest simplify(a * x^y * b * x^d) == simplify(a * b * (x^(d + y)))

    # Issue JuliaSymbolics/Symbolics.jl#1815: x^a * x should simplify to x^(a + 1)
    @eqtest simplify(x^a * x) == simplify(x^(a + 1))
    @eqtest simplify(x * x^a) == simplify(x^(a + 1))

    @eqtest simplify(a + b + 0 * c + d) == simplify(a + b + d)
    @eqtest simplify(a * b * c^0 * d) == simplify(a * b * d)
    @eqtest simplify(a * b * 1 * c * d) == simplify(a * b * c * d)
    @eqtest simplify_fractions(x^2.0 / (x * y)^2.0) == simplify_fractions(1 / (y^2.0))

    @test unwrap_const(simplify(Term{SymReal}(one, [a]))) == 1
    @test unwrap_const(simplify(Term{SymReal}(one, [b + 1]))) == 1
    @test unwrap_const(simplify(Term{SymReal}(one, [x + 2]))) == 1


    @test unwrap_const(simplify(Term{SymReal}(zero, [a]))) == 0
    @test unwrap_const(simplify(Term{SymReal}(zero, [b + 1]))) == 0
    @test unwrap_const(simplify(Term{SymReal}(zero, [x + 2]))) == 0
end

@testset "Issue #633: trig simplification is independent of symbol names" begin
    for names in ((:r, :th, :phi), (Symbol("#1#"), Symbol("#2#"), Symbol("#3#")))
        r, th, phi = (SymbolicUtils.Sym{SymbolicUtils.SymReal}(name; type = Real) for name in names)
        expressions = (
            cos(th)^2 + cos(phi)^2 * sin(th)^2 + sin(th)^2 * sin(phi)^2,
            -r * cos(th) * sin(th) + r * cos(th) * cos(phi)^2 * sin(th) + r * cos(th) * sin(th) * sin(phi)^2,
            r^2 * sin(th)^2 + r^2 * cos(th)^2 * cos(phi)^2 + r^2 * cos(th)^2 * sin(phi)^2,
            r^2 * cos(phi)^2 * sin(th)^2 + r^2 * sin(th)^2 * sin(phi)^2,
        )

        @test unwrap_const(simplify(expressions[1])) == 1
        @test isequal(unwrap_const(simplify(expressions[2])), 0)
        @test isequal(simplify(expressions[3]), r^2)
        @test isequal(simplify(expressions[4]), r^2 * sin(th)^2)
    end
end

@testset "Trig factoring applies inside larger sums" begin
    @syms a::Real c::Real r::Real x::Real
    expressions = (
        c + r * cos(x)^2 - r * sin(x)^2,
        a + r * sin(x)^2 - r * cos(x)^2,
        c + r * tan(x)^2 - r * sec(x)^2,
        c + r * cot(x)^2 - r * csc(x)^2,
        a + r * cosh(x)^2 - r * sinh(x)^2,
    )
    expected = (
        c + r * cos(2x),
        a - r * cos(2x),
        c - r,
        c - r,
        a + r,
    )

    for (expression, result) in zip(expressions, expected)
        @test isequal(simplify(expression), result)
    end
    @test isequal(simplify(sum(r * sin(i * x)^2 + r * cos(i * x)^2 for i in 1:5)), 5r)
end

@testset "LiteralReal" begin
    @syms x1 x2 vartype = TreeReal
    s = cos(x1 * 3.2) - x2 * 5.8 + x2 * 1.2
    @eqtest s == cos(x1 * 3.2) - x2 * 5.8 + x2 * 1.2

    # Prevents automatic simplification:
    @eqtest s != cos(3.2(x1^1)) - 4.6x2

    # However, manual simplification should still work:
    @eqtest simplify(s) == simplify(cos(3.2x1) - 4.6x2)
end

@testset "boolean" begin
    @syms a::Real b c

    @eqtest simplify(a < 0) == (a < 0)
    @eqtest simplify(0 < a) == (0 < a)
    @eqtest unwrap_const(simplify((0 < a) | true)) == true
    @eqtest unwrap_const(simplify(true | (0 < a))) == true
    @eqtest simplify((0 < a) & true) == (0 < a)
    @eqtest simplify(true & (0 < a)) == (0 < a)
    @eqtest unwrap_const(simplify(false & (0 < a))) == false
    @eqtest unwrap_const(simplify((0 < a) & false)) == false
    @eqtest unwrap_const(simplify(Term{SymReal}(!, [true]; type = Bool))) == false
    @eqtest unwrap_const(simplify(Term{SymReal}(|, [false, true]; type = Bool))) == true
    @eqtest simplify(ifelse(true, a, b)) == a
    @eqtest simplify(ifelse(false, a, b)) == b

    # abs
    @test unwrap_const(simplify(substitute(ifelse(!(a < 0), a, -a), Dict(a => -1)))) == 1
    @test unwrap_const(simplify(substitute(ifelse(!(a < 0), a, -a), Dict(a => 1)))) == 1
    @test unwrap_const(simplify(substitute(ifelse(a < 0, -a, a), Dict(a => -1)))) == 1
    @test unwrap_const(simplify(substitute(ifelse(a < 0, -a, a), Dict(a => 1)))) == 1
end

@testset "Pythagorean Identities" begin
    @syms a::Integer x::Real y::Number

    @test unwrap_const(simplify(cos(x)^2 + 1 + sin(x)^2)) == 2
    @test unwrap_const(simplify(cos(y)^2 + 1 + sin(y)^2)) == 2
    @test unwrap_const(simplify(sin(y)^2 + cos(y)^2 + 1)) == 2

    # Coefficient -1 distributes into Add, so factoring through r*(sin^2+cos^2)
    # never sees the unscaled sum; the direct scaled Pythagorean rule covers it.
    @test unwrap_const(simplify(-sin(x)^2 - cos(x)^2)) == -1
    @test unwrap_const(simplify(-(sin(x)^2 + cos(x)^2))) == -1
    @eqtest simplify(y - sin(x)^2 - cos(x)^2) == y - 1
    @test unwrap_const(simplify(-2sin(x)^2 - 2cos(x)^2)) == -2

    @eqtest simplify(1 + y + tan(x)^2) == sec(x)^2 + y
    @eqtest simplify(1 + y + cot(x)^2) == csc(x)^2 + y

    # Both orientations of tan^2 - sec^2 = -1 and cot^2 - csc^2 = -1.
    @test unwrap_const(simplify(tan(x)^2 - sec(x)^2)) == -1
    @test unwrap_const(simplify(sec(x)^2 - tan(x)^2)) == 1
    @test unwrap_const(simplify(cot(x)^2 - csc(x)^2)) == -1
    @test unwrap_const(simplify(csc(x)^2 - cot(x)^2)) == 1
    @eqtest simplify(cos(x)^2 - 1) == -sin(x)^2
    @eqtest simplify(sin(x)^2 - 1) == -cos(x)^2

    # tan²−sec² = −1 and cot²−csc² = −1 (not +1)
    @test unwrap_const(simplify(tan(x)^2 - sec(x)^2)) == -1
    @test unwrap_const(simplify(sec(x)^2 - tan(x)^2)) == 1
    @test unwrap_const(simplify(cot(x)^2 - csc(x)^2)) == -1
    seed!(1131)
    for _ in 1:20
        t = 2π * rand()
        abs(cos(t)) < 0.2 && continue
        abs(sin(t)) < 0.2 && continue
        @test Float64(unwrap_const(substitute(simplify(tan(x)^2 - sec(x)^2), Dict(x => t)))) ≈
            (tan(t)^2 - sec(t)^2) atol = 1.0e-10
        @test Float64(unwrap_const(substitute(simplify(cot(x)^2 - csc(x)^2), Dict(x => t)))) ≈
            (cot(t)^2 - csc(t)^2) atol = 1.0e-10
    end

    # 1 - cos² / sin² and scaled a - a*trig²
    @eqtest simplify(1 - cos(x)^2) == sin(x)^2
    @eqtest simplify(1 - sin(x)^2) == cos(x)^2
    @eqtest simplify(2 - 2cos(x)^2) == 2sin(x)^2
    @eqtest simplify(2 - 2sin(x)^2) == 2cos(x)^2
    @eqtest simplify(a - a * sin(x)^2) == a * cos(x)^2
    @eqtest simplify(a - a * cos(x)^2) == a * sin(x)^2
    @eqtest simplify(3 - 2cos(x)^2) == 3 - 2cos(x)^2
    # 2a - 2a*cos² needs a scaled-coeff rule; omitted (perf vs coverage trade-off)

    @eqtest unwrap_const(simplify(cosh(x)^2 + 1 - sinh(x)^2)) == 2
    @eqtest unwrap_const(simplify(cosh(y)^2 + 1 - sinh(y)^2)) == 2
    @eqtest unwrap_const(simplify(-sinh(y)^2 + cosh(y)^2 + 1)) == 2

    @eqtest simplify(cosh(x)^2 - 1) == sinh(x)^2
    @eqtest simplify(sinh(x)^2 + 1) == cosh(x)^2
end

@testset "Double angle formulas" begin
    @syms r x

    @eqtest simplify(r * cos(x / 2)^2 - r * sin(x / 2)^2) == r * cos(x)
    @eqtest simplify(r * sin(x / 2)^2 - r * cos(x / 2)^2) == -r * cos(x)
    @eqtest simplify(2cos(x) * sin(x)) == sin(2x)

    @eqtest simplify(r * cosh(x / 2)^2 + r * sinh(x / 2)^2) == r * cosh(x)
    @eqtest simplify(r * sinh(x / 2)^2 + r * cosh(x / 2)^2) == r * cosh(x)
    @eqtest simplify(2cosh(x) * sinh(x)) == sinh(2x)
end

@testset "Exponentials" begin
    @syms a::Real b::Real
    @eqtest simplify(exp(a) * exp(b)) == simplify(exp(a + b))
    @eqtest simplify(exp(a) * exp(a)) == simplify(exp(2a))
    @test unwrap_const(simplify(exp(a) * exp(-a))) == 1
    @eqtest simplify(exp(a)^2) == simplify(exp(2a))
    @eqtest simplify(exp(a) * a * exp(b)) == simplify(a * exp(a + b))
    @eqtest unwrap_const(simplify(one(Int)^a)) == 1
    @eqtest unwrap_const(simplify(one(Complex{Float64})^a)) == 1
    @eqtest simplify(a^b * 1^a) == a^b

    # Fractional and nested powers shouldn't unconditionally fold
    # See https://github.com/JuliaSymbolics/SymbolicUtils.jl/pull/1077
    @eqtest simplify((a^2)^(1 // 2)) == abs(a)
    @eqtest simplify((b^2)^(1 / 2)) == abs(b)
    @eqtest simplify((a^2.0)^(1 // 2)) == abs(a)
    @eqtest simplify((b^2.0)^(1 / 2)) == abs(b)

    # log/exp inverses — https://github.com/JuliaSymbolics/SymbolicUtils.jl/issues/1047
    @eqtest simplify(log(exp(a))) == a
    @eqtest simplify(exp(log(a))) == a
    @syms z  # unrestricted (Number), not Real
    @eqtest simplify(log(exp(z))) == log(exp(z))  # branch cuts: do not cancel
    @eqtest simplify(exp(log(z))) == z

end

@testset "abs rules" begin
    @syms r::Real z  # z unrestricted (Number)

    @eqtest simplify(abs(-r)) == abs(r)
    @eqtest simplify(abs(r)^2) == r^2
    @eqtest simplify(abs(abs(r))) == abs(r)
    @eqtest simplify(sqrt(r^2)) == abs(r)
    @eqtest simplify((r^2)^(1 // 2)) == abs(r)
    @eqtest simplify(abs(-2 * r)) == abs(2 * r)
    @test unwrap_const(simplify(term(abs, -2))) == 2
    @test unwrap_const(simplify(substitute(abs(z), Dict(z => -2)))) == 2

    # |z|^2 ≠ z^2 for non-real z — do not fold
    @eqtest simplify(abs(z)^2) == abs(z)^2
    # sqrt(z^2) = ±z ≠ |z| for complex z — do not fold either spelling
    @eqtest simplify(sqrt(z^2)) == sqrt(z^2)
    @eqtest simplify((z^2)^(1 // 2)) == sqrt(z^2)
end

@testset "simplify_fractions" begin
    @syms x y z
    @eqtest unwrap_const(simplify(2 * ((y + z) / x) - 2 * y / x - z / x * 2)) == 0
end

@testset "Depth" begin
    @syms x
    R = Rewriters.Postwalk(
        Rewriters.Chain(
            [
                @rule(sin(~x) => cos(~x)),
                @rule(1 + ~x => ~x - 1),
            ]
        )
    )
    @eqtest R(sin(sin(sin(x + 1)))) == cos(cos(cos(x - 1)))
    #@eqtest R(sin(sin(sin(x + 1))), depth=2) == cos(cos(sin(x + 1)))
end

pred(x) = error("Fail")
@testset "RuleRewriteError" begin
    @syms a b

    rs = Rewriters.Postwalk(Rewriters.Chain(([@rule ~x + ~y::pred => ~x])))
    @test_throws SymbolicUtils.RuleRewriteError rs(a + b)
    err = try
        rs(a + b)
    catch err
        err
    end
    @test sprint(io -> Base.showerror(io, err)) == "Failed to apply rule ~x + ~(y::pred) => ~x on expression a + b"
end

@testset "Threading" begin
    @syms a b c d
    ex = (
        ((0.6666666666666666 / (c / 1)) + ((1 * a) / (c / 1))) +
            (1.0 / (((1 * d) / (1 + b)) * (1 / b)))
    ) +
        (
        (((1 * a) + (1 * a)) / ((2.0 * (d + 1)) / 1.0)) +
            ((((d * 1) / (1 + c)) * 2.0) / ((1 / d) + (1 / c)))
    )
    @eqtest simplify(ex) == simplify(ex, threaded = true, thread_subtree_cutoff = 3)
    @test SymbolicUtils.node_count(a + b * c / d) == 7
end

@testset "Threaded simplify with getindex (#856)" begin
    # Threaded Walk must keep the original node when the rewriter returns
    # `nothing` (same as serial); otherwise Const{nothing} breaks getindex rebuilds.
    @syms T[1:2] Ca[1:2] CO3[1:2] Ω[1:2]
    @syms atmtoPa aspₐ bsp csp dsp rsp sal_val pressure
    eq = Ω[2] - (
        Ca[2] * CO3[2] * exp(
            (
                -atmtoPa * (aspₐ - bsp * (T[2])) * pressure +
                    (atmtoPa^2) * (csp - dsp * (T[2])) * (pressure^2)
            ) /
                (rsp * (T[2]))
        )
    ) /
        (
        1.5 * exp(
            316.9463 + sqrt(sal_val) * (1.6233 + -118.64 / (T[2])) -
                0.06999 * sal_val - 48.7537 * log((T[2])) + -13348.09 / (T[2])
        )
    )
    serial = simplify(eq; expand = false, threaded = false)
    threaded = simplify(eq; expand = false, threaded = true, thread_subtree_cutoff = 3)
    @eqtest serial == threaded
end

@testset "Threaded Prewalk/Postwalk (#856)" begin
    @syms a b Ω[1:1]
    r = @rule(sin(~x) => cos(~x))
    ex = sin(a) + b * sin(Ω[1])
    for Walk in (Rewriters.Prewalk, Rewriters.Postwalk)
        serial = Walk(r; threaded = false)(ex)
        threaded = Walk(r; threaded = true, thread_cutoff = 1)(ex)
        @eqtest serial == threaded
        @eqtest serial == cos(a) + b * cos(Ω[1])
    end
end

_g(y) = sin
@testset "interpolation" begin
    @syms a

    # Computed heads with no slots are evaluated (same as `$`-interpolation).
    @test @rule(_g(1)(a) => 2)(sin(a)) == 2
    @test @rule($(_g(1))(a) => 2)(sin(a)) == 2
end

@testset "where" begin

    @syms a b
    _f(x) = x === a
    r = @rule ~x => ~x where {_f(~x)}
    @eqtest r(a) == a
    @test isnothing(r(b))

    r = @acrule ~x => ~x where {_f(~x)}
    @eqtest r(a) == a
    @test r(b) === nothing
end

@testset "ACRule with fewer args than rule arity" begin
    @syms U A B
    # (-U)^2 builds a single-argument Mul; an arity-2 rule must simply not match it
    single = (-U)^2
    @test length(arguments(single)) == 1
    r = @acrule ~x * ~y => ~x
    @test r(single) === nothing
    # the returned factor follows the term's argument order, which varies
    # across sessions, so only require that it is one of the two factors
    @test any(s -> isequal(r(A * B), s), (A, B))
    # end to end: simplify must not throw, and the value must be preserved
    @test isequal(expand(simplify(single)), U^2)
end
@testset "Fractional powers of products ($vartype)" for vartype in (SymReal, SafeReal)
    x, y, w = map(n -> SymbolicUtils.Sym{vartype}(n; type = Number), (:x, :y, :w))
    value(ex, d, fold) = unwrap_const(evaluate(substitute(ex, d; fold)))
    close(a, b) = abs(a - b) <= 4eps(Float64) * abs(b)
    # `simplify` of a half power errors for `SafeReal`, whatever the base
    simplified(ex) = vartype === SymReal ? simplify(ex) : ex

    # `x^(1//2) * y^(1//2)` is not the principal root when both factors are negative
    for p in ((x * y)^(1 // 2), (x * y)^0.5, (2x * y)^(1 // 2)),
            f in (identity, simplified), fold in (Val(true), Val(false))

        c = isequal(p, (2x * y)^(1 // 2)) ? 2 : 1
        @test close(unwrap_const(evaluate(substitute(f(p), Dict(x => -3, y => -8); fold))), sqrt(c * 24))
    end

    # the integer product overflows, the operands and the root do not
    ir_value(ex, d, ::Val{Fold}) where {Fold} = begin
        ir = SymbolicUtils.IRStructure{vartype}()
        i = SymbolicUtils.populate_ir!(ir, ex)
        rules = Dict(k => SymbolicUtils.Const{vartype}(v) for (k, v) in d)
        sub = SymbolicUtils.IRSubstituter{Fold}(ir, rules)
        unwrap_const(evaluate(ir[SymbolicUtils.substitute_ir!(sub, i)]))
    end
    p = (x * y)^(1 // 2)
    for v in (Int32(100_000), Int32(-100_000), 4_000_000_000, -4_000_000_000),
            fold in (Val(true), Val(false)), ev in (value, ir_value)

        d = Dict(x => v, y => v)
        @test close(ev(p, d, fold), abs(Float64(v)))
        @test close(ev(3p + 1, d, fold), 3abs(Float64(v)) + 1)
        @test close(unwrap_const(evaluate(ev(simplified(p), d, fold))), abs(Float64(v)))
        @test close(ev((x * y)^w, Dict(x => v, y => v, w => 1 // 2), fold), abs(Float64(v)))
        @test close(ev((x * y * w)^(1 // 2), Dict(x => v, y => v, w => 4), fold), 2abs(Float64(v)))
        @test close(ev((x^2 * y^2)^(1 // 2), d, fold), Float64(v)^2)
        @test close(ev((x * y)^(1 // 3), d, fold), Float64(cbrt(big(v)^2)))
    end

    # signed and complex scales
    for fold in (Val(true), Val(false))
        n = 4_000_000_000
        @test close(value(((-n) * x)^(1 // 2), Dict(x => -n), fold), Float64(n))
        @test close(value((-x * y)^(1 // 2), Dict(x => n, y => -n), fold), Float64(n))
        c = complex(n, n)
        reference = ComplexF64(sqrt(complex(big(n), big(n)) * n))
        @test close(value((c * x)^(1 // 2), Dict(x => n), fold), reference)
        @test_throws DomainError value(p, Dict(x => -n, y => n), fold)
    end

    # partial substitution keeps the exact product of the known factors
    partial = substitute((x * y * w)^(1 // 2), Dict(x => 4_000_000_000, y => 4_000_000_000))
    @test close(value(partial, Dict(w => 4), Val(true)), 8.0e9)

    # whole powers of a grouped radicand give back the product
    r = (x * y)^(1 // 2)
    @test isequal(r * r, x * y)
    @test _iszero(3 * r * r - 3x * y)
    # `SafeReal` does not cancel, `SymReal` does
    @test isequal(r * r / x, (x * y) / x)
    @test isequal((w * r)^2, w^2 * x * y)
    @test _iszero(simplified(((-2x)^(1 // 2))^2 + 2x))
    @test _iszero(simplified(((-2x)^(1 // 2))^4 - 4x^2))
    @test _iszero(simplified(((2x * y)^(1 // 2))^2 - 2x * y))
    # the coefficient of a negated radicand keeps its sign inside a sum
    s = ((-2x)^0.5)^2 + 2x
    @test abs(value(s, Dict(x => -3), Val(true))) <= 4eps(Float64) * 6
end

@testset "Grouped root range and precision" begin
    @syms x y z
    root = (x * y)^(1 // 2)
    at(expr, rules; fold = Val(true)) = unwrap_const(evaluate(substitute(expr, rules; fold)))
    for fold in (Val(false), Val(true)), v in (Float16(256), Float16(2.0^-14), 1.0e200, 1.0e-200)
        @test at(root, Dict(x => v, y => v); fold) === v
    end
    for v in (Float16(256), Float16(2.0^-14))
        @test at(sqrt(x * y), Dict(x => v, y => v)) === v
    end
    @test at((x * y)^0.5f0, Dict(x => 4, y => 9)) === 6.0f0
    setprecision(BigFloat, 256) do
        @test at(sqrt(x * y), Dict(x => BigFloat(2), y => BigFloat(3))) == sqrt(BigFloat(6))
        @test at(sqrt(x * y), Dict(x => BigFloat(2), y => BigFloat(3))) isa BigFloat
        for v in (big(2), big(2)^80 + 1)
            expected = sqrt(BigFloat(3v))
            @test at(sqrt(x * y), Dict(x => v, y => 3)) ≈ expected rtol = 4eps(BigFloat)
            @test at(sqrt(x * y), Dict(x => v, y => 3)) isa BigFloat
        end
        for (a, b) in ((big(2), 3), (2, 3))
            partial = substitute((x * y * z)^(1 // 2), Dict(x => a, y => b))
            @test at(partial, Dict(z => 4)) isa (a isa BigInt ? BigFloat : Float64)
        end
    end
    @test at(root, Dict(x => -1.0e200, y => -1.0e200)) === 1.0e200
    @test_throws DomainError at(root, Dict(x => -1.0e200, y => 1.0e200))
    value = complex(-1.0e200, 1.0e200)
    @test at(root, Dict(x => value, y => value)) ≈ -value rtol = 4eps(Float64)
end

@testset "Substitution preserves grouped root branches, precision and tangents" begin
    @syms x y e
    root = sqrt(x * y)
    at(ex, a, b) = unwrap_const(substitute(ex, Dict{Any, Any}(x => a, y => b); fold = Val(true)))
    for imzero in (0.0, -0.0)
        a, b = -2.0, complex(3.0, imzero)
        result = at(root, a, b)
        @test result === sqrt(a * b)
        @test signbit(imag(result)) == !signbit(imzero)
    end
    setprecision(BigFloat, 32) do
        n = 4_000_000_003
        for (a, b, expected) in ((2, 3, sqrt(6.0)), (n, n, Float64(n)))
            @test at(root, a, b) ≈ expected atol = 4eps(expected) rtol = 0
        end
    end
    for n in (2 // 1, 2.0f0, 2.0), (a, b) in ((Float16(1.1), Float16(3)), (3, Float16(3)))
        @test at(sqrt(x^n * y), a, b) === sqrt(a^n * b)
    end
    for v in (Float16(4), Float16(256), 1.0f20), dy in (zero(v), one(v))
        a, b = ForwardDiff.Dual(v, one(v)), ForwardDiff.Dual(v, dy)
        result = at((x * y)^(1 // 2), a, b)
        @test ForwardDiff.value(result) ≈ v rtol = 2eps(v) / v
        @test only(ForwardDiff.partials(result)) ≈ (one(v) + dy) / 2 rtol = 2eps(typeof(v))
    end
    for (base, exponent) in (((x * y)^(1 // 2), 1 // 2), ((x * y)^e, 1 // 2), ((x * y)^0.5, 0.5))
        for (a, b, expected) in ((4, 9, 6.0), (big(2), big(3), sqrt(BigFloat(6))))
            rules = Dict{Any, Any}(x => a, y => b, e => exponent)
            result = substitute(base, rules; fold = Val(false))
            @test iscall(result) && operation(result) === (^)
            @test unwrap_const(evaluate(result)) == expected
        end
    end
end

@testset "Exact coefficients of whole grouped powers" begin
    @syms x y z
    at(expr) = unwrap_const(substitute(expr, Dict(x => 2, y => 3, z => 2); fold = Val(true)))
    n = Int64(1) << 32
    root = (n * x * y)^(1 // 2)
    @test at(n * root * root) == 6 * big(n)^2
    @test at(((1 << 24) * z * ((1 << 16) * x * y)^(1 // 2))^2) == 24 * big(1 << 24)^2 * (1 << 16)
    @test at((4_000_000_003x * y)^(2 // 1)) == 36 * big(4_000_000_003)^2

    root = (x * y)^(1 // 2)
    scaled = 3root
    saved_args = collect(arguments(scaled))
    rebuild() = begin
        result = scaled * root
        x * y * z
        return result
    end
    local_result = rebuild()
    @test isequal(local_result, 3x * y)
    @test isequal(rebuild(), local_result)
    tasks = [Threads.@spawn(rebuild()) for _ in 1:4]
    @test all(task -> isequal(fetch(task), local_result), tasks)
    @test isequal(arguments(scaled), saved_args)
end

@testset "Equivalent square roots of literals cancel" begin
    p(n) = SymbolicUtils.Const{SymReal}(n)^(1 // 2)
    @test _iszero(simplify(p(8) - 2p(2)))
end
