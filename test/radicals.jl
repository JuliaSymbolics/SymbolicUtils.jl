using Test, SymbolicUtils
import NaNMath
using SymbolicUtils: Const, unwrap_const
using SymbolicUtils.Code: toexpr

C(x) = Const{SymReal}(x)

# an integer type that offers no checked arithmetic
struct Coeff <: Integer
    val::Int
end
Base.promote_rule(::Type{Coeff}, ::Type{<:Integer}) = Coeff
Base.convert(::Type{Coeff}, x::Coeff) = x
Base.convert(::Type{Coeff}, x::Integer) = Coeff(x)
Base.convert(::Type{Int}, x::Coeff) = x.val
Base.Int(x::Coeff) = x.val
Base.:*(a::Coeff, b::Coeff) = Coeff(a.val * b.val)
Base.:-(a::Coeff) = Coeff(-a.val)
Base.:(==)(a::Coeff, b::Coeff) = a.val == b.val
Base.hash(a::Coeff, h::UInt) = hash(a.val, h)
Base.big(a::Coeff) = big(a.val)

@testset "symbolic roots and rational powers" begin
    @syms x y z::ComplexF64
    @test isequal(sqrt(x) * sqrt(x), x)
    @test isequal(x / sqrt(x), sqrt(x))
    @test isequal(sqrt(x) / x, 1 / sqrt(x))
    @test isequal(cbrt(x)^3, x)
    @test isequal((x^(1 // 2))^(1 // 2), x^(1 // 4))
    @test isequal(sqrt(x)^(2 // 3), x^(1 // 3))
    @test operation(sqrt(z)) === sqrt
end

@testset "non-integer powers do not distribute over products" begin
    @syms x y
    # sqrt(x*y) is defined for x, y < 0 where sqrt(x)*sqrt(y) is not
    @test !isequal(sqrt(x * y), sqrt(x) * sqrt(y))
    @test isequal(sqrt(x * y)^2, x * y)
    @test isequal((4x)^(1 // 2), 2x^(1 // 2))
    @test isequal((3x)^(1 // 2), sqrt(C(3)) * x^(1 // 2))
end

@testset "numeric radicals" begin
    s3 = sqrt(C(3))
    @test operation(s3) === (^)
    @test isequal(s3, C(3)^(1 // 2))
    @test isequal(C(3) / s3, s3)
    @test isequal(3 / s3, s3)
    @test unwrap_const(s3 * s3) == 3
    @test isequal(1 / s3, (1 // 3) * s3)
    @test isequal(s3 / 3, (1 // 3) * s3)
    @test isequal(sqrt(C(12)), 2 * s3)
    @test unwrap_const(sqrt(C(4))) === 2
    @test unwrap_const(sqrt(C(9 // 4))) === 3 // 2
    @test unwrap_const(cbrt(C(27))) === 3
    @test isequal(cbrt(C(-6)), -cbrt(C(6)))
    @test unwrap_const(cbrt(C(-27))) === -3
    @test isequal(sqrt(C(6)) / sqrt(C(2)), s3)
    @test isequal(sqrt(C(2)) * s3, sqrt(C(6)))
    @test isequal(sqrt(C(7 // 2)), (1 // 2) * sqrt(C(14)))
    @test isequal(C(3)^(3 // 2), 3 * s3)
    @test isequal(C(3)^(-1 // 2), (1 // 3) * s3)
    @test unwrap_const(sqrt(C(3.0))) === sqrt(3.0)
    @test unwrap_const(sqrt(C(0))) == 0
    # no DomainError at construction
    @test operation(sqrt(C(-1))) === sqrt

    @syms x
    @test isequal(6 / (s3 * x), 2 * s3 / x)
    @test isequal((s3 * x) / 3, (1 // 3) * s3 * x)
    @test isequal((s3 * x)^2, 3x^2)
    @test isequal((s3 * x)^2.0, 3.0 * x^2.0)

    @syms w vartype = SafeReal
    ss3 = Const{SafeReal}(3)^(1 // 2)
    @test isequal(3 / ss3, ss3)
    @test isequal(w / ss3, (1 // 3) * ss3 * w)
end

@testset "simplification of root terms" begin
    @syms x
    @test isequal(simplify(term(sqrt, x)), sqrt(x))
    @test isequal(simplify(term(cbrt, x)), cbrt(x))
    @test isequal(simplify(term(sqrt, 12)), 2 * sqrt(C(3)))
    @test unwrap_const(simplify(3 / term(sqrt, 3) - sqrt(C(3)))) == 0
end

@testset "printing" begin
    @syms x y
    @test repr(sqrt(x)) == "sqrt(x)"
    @test repr(x^(1 // 2)) == "sqrt(x)"
    @test repr(cbrt(x + y)) == "cbrt(x + y)"
    @test repr(sqrt(C(3))) == "sqrt(3)"
    @test repr(x^(2 // 3)) == "x^(2//3)"
    @test repr(x^(1 // 3)) == "x^(1//3)"
    @test repr(x^(3 // 2)) == "sqrt(x)^3"
    @test repr(x * x * x^(1 // 2)) == "sqrt(x)^5"
    @test repr((x + y)^(3 // 2)) == "sqrt(x + y)^3"
    @test repr(x^(3 // 2) * y) == "(sqrt(x)^3)*y"
    @test repr(2 * sqrt(C(3))) == "2sqrt(3)"
    @test repr(sqrt(x) * y) == "sqrt(x)*y"
end

@testset "codegen" begin
    @syms x
    @test toexpr(x^(1 // 2)) == :($(^)(x, $(1 // 2)))
    @test toexpr(cbrt(x)) == :($cbrt(x))
    @test toexpr(x^(1 // 3)) == :($(^)(x, $(1 // 3)))
    @test toexpr(x^(3 // 2)) == :($(^)(x, $(3 // 2)))
    @test toexpr(x^(5 // 2)) == :($(^)(x, $(5 // 2)))
    k = eval(toexpr(SymbolicUtils.Code.Func([x], [], (x + 1)^(5 // 2))))
    @test @invokelatest(k(3.0)) ≈ 32.0
    # cbrt(x)^2 must stay defined for negative x
    f = eval(toexpr(SymbolicUtils.Code.Func([x], [], cbrt(x)^2)))
    @test @invokelatest(f(-8.0)) ≈ 4.0
    g = eval(toexpr(SymbolicUtils.Code.Func([x], [], 1 / sqrt(x))))
    @test @invokelatest(g(4.0)) ≈ 0.5
    ir = SymbolicUtils.IRStructure{SymReal}()
    h = eval(SymbolicUtils.Code.fast_toexpr(SymbolicUtils.Code.Func([x], [], cbrt(x)^2 + sqrt(x^2)), ir, Dict{Any, Any}()))
    @test @invokelatest(h(-8.0)) ≈ 12.0
end

@testset "radical regression cases" begin
    @syms x i::Int z::ComplexF64

    @testset "colliding radicands" begin
        a, b, c = sqrt(C(2)), cbrt(C(6)), sqrt(C(3))
        expected = sqrt(6.0) * cbrt(6.0)
        @test eval(toexpr((a * b) * c)) ≈ expected
        @test eval(toexpr((a * c) * b)) ≈ expected
    end

    @testset "symbolic root calls" begin
        @test operation(sqrt(x)) === sqrt
        @test isequal(simplify(term(sqrt, x)), term(sqrt, x))
        @test unwrap_const(substitute(cbrt(x), Dict(x => -8.0); fold = Val(true))) == -2.0
        root_argument = @rule cbrt(~a) => ~a
        @test isequal(root_argument(cbrt(x)), x)
    end

    @testset "wide coefficients in colliding radicands" begin
        p, k = 1_000_000_007, 5_000_000_000
        a, b, c = k * sqrt(C(2)), C(2p)^(3 // 4), sqrt(C(p))
        expected = k * sqrt(2.0) * (2.0p)^(3 // 4) * sqrt(p)
        for product in ((a * b) * c, (a * c) * b)
            @test unwrap_const(arguments(product)[1]) == big(k) * 2p
            for generator in (toexpr, f -> SymbolicUtils.Code.fast_toexpr(f, SymbolicUtils.IRStructure{SymReal}(), Dict{Any, Any}()))
                @test eval(generator(product)) ≈ expected
            end
        end
    end

    @testset "wide exponent sums" begin
        q = typemax(Int) - 2
        a, b, c = sqrt(C(2)), C(6)^(1 // q), sqrt(C(3))
        for product in ((a * b) * c, (a * c) * b)
            @test eval(toexpr(product)) ≈ sqrt(6.0) * 6.0^(1 // q)
        end
        d = C(2)^(1 // q)
        @test eval(toexpr((a * d) / C(2)^(1 // (q - 2)))) ≈ sqrt(2.0)
        @test eval(toexpr((cbrt(C(2))^2)^typemax(Int))) == Inf
    end

    @testset "oversized powers of numbers stay unevaluated" begin
        wide = (3 * big(typemax(Int)) + 4) // 3
        @test unwrap_const(C(1)^wide) == 1
        @test eval(toexpr(C(1)^wide)) == 1
        s2 = sqrt(C(2))
        for power in (C(2)^wide, C(2)^(Int64(10)^12 + 1 // 2), s2^(Int64(10)^12), (s2 * x)^(Int64(10)^12))
            @test operation(power) === (^)
            @test isequal(power / power, C(1))
            @test isequal(arguments(power * x), [x, power]) || isequal(arguments(power * x), [power, x])
        end
        @test unwrap_const(s2^128) == big(2)^64
        @test unwrap_const((s2 * x)^128 / x^128) == big(2)^64
    end

    @testset "roots require numeric arguments" begin
        @syms s::String
        for root in (sqrt, cbrt, NaNMath.sqrt)
            @test_throws ArgumentError root(s)
        end
    end

    @testset "large root index" begin
        exponent = 1 // typemax(Int)
        @test eval(toexpr(C(2)^exponent)) == 2^exponent
    end

    @testset "exact radical arithmetic widens on overflow" begin
        a, b = 3_000_000_019, 3_000_000_033
        prod1 = C(a)^(3 // 2) * C(b)^(3 // 2)
        @test unwrap_const(arguments(prod1)[1]) == big(a) * big(b) * 3
        @test eval(toexpr(prod1)) ≈ Float64(a)^1.5 * Float64(b)^1.5

        c, d = 10^10 + 3, 10^10 + 7
        prod2 = C(c)^(3 // 2) * C(d)^(3 // 2)
        @test unwrap_const(arguments(prod2)[1]) == big(c) * big(d)
        @test eval(toexpr(prod2)) ≈ Float64(c)^1.5 * Float64(d)^1.5

        prod3 = C(c)^(-1 // 2) * C(d)^(-1 // 2)
        @test eval(toexpr(prod3)) ≈ Float64(c)^(-0.5) * Float64(d)^(-0.5)

        quot1 = 1 / (sqrt(C(c)) * C(d)^(1 // 3) * x)
        f1 = eval(toexpr(SymbolicUtils.Code.Func([x], [], quot1)))
        @test @invokelatest(f1(2.0)) ≈ 1 / (sqrt(Float64(c)) * cbrt(Float64(d)) * 2.0)

        quot2 = (C(a)^(1 // 2) * C(b)^(1 // 3))^(-3)
        @test eval(toexpr(quot2)) ≈ (sqrt(Float64(a)) * cbrt(Float64(b)))^(-3)

        first_20_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)
        exps = 3:2:41
        quot3 = 1 / (prod(C(p)^(1 // q) for (p, q) in zip(first_20_primes, exps)) * x)
        f3 = eval(toexpr(SymbolicUtils.Code.Func([x], [], quot3)))
        expected3 = 1 / (prod(Float64(p)^(1 / q) for (p, q) in zip(first_20_primes, exps)) * 2.0)
        @test @invokelatest(f3(2.0)) ≈ expected3
    end

    @testset "division by a radical times a large coefficient" begin
        @syms y
        @syms w vartype = SafeReal
        c, d = 10^10 + 3, 10^10 + 7
        cf, df = Float64(c), Float64(d)
        evaluate(expr, vars, vals...) = @invokelatest(eval(toexpr(SymbolicUtils.Code.Func(vars, [], expr)))(vals...))
        @test evaluate(1 / (sqrt(C(d)) * C(c) * x), [x], 2.0) ≈ 1 / (sqrt(df) * cf * 2.0)
        @test evaluate(1 / (C(d)^(1 // 3) * C(c) * x), [x], 2.0) ≈ 1 / (cbrt(df) * cf * 2.0)
        @test evaluate(sqrt(C(c)) / (sqrt(C(d)) * C(c) * x), [x], 2.0) ≈ sqrt(cf) / (sqrt(df) * cf * 2.0)
        @test evaluate((x / sqrt(C(d))) / (C(c) * y), [x, y], 2.0, 3.0) ≈ (2.0 / sqrt(df)) / (cf * 3.0)
        @test evaluate(1 / (sqrt(C(big(d))) * C(c) * x), [x], 2.0) ≈ 1 / (sqrt(df) * cf * 2.0)
        safe = 1 / (Const{SafeReal}(d)^(1 // 2) * Const{SafeReal}(c) * w)
        @test evaluate(safe, [w], 2.0) ≈ 1 / (sqrt(df) * cf * 2.0)
        @test unwrap_const(C(1 // d) / C(c)) == 1 // (big(c) * big(d))
        @test evaluate(C(1 // d) / (C(c) * x), [x], 2.0) ≈ 1 / (df * cf * 2.0)
        @test SymbolicUtils.safe_div(typemin(Int), -1) == -big(typemin(Int))
    end

    @testset "radical products with complex integer coefficients" begin
        radical = C(2)^(125 // 2)
        reference = big(2)^62 * sqrt(big(2))
        for k in (4im, 2im, 3 + 4im, Complex{Int}(typemax(Int), 1))
            for generator in (toexpr, f -> SymbolicUtils.Code.fast_toexpr(f, SymbolicUtils.IRStructure{SymReal}(), Dict{Any, Any}()))
                f = eval(generator(SymbolicUtils.Code.Func([], [], k * radical)))
                result = @invokelatest(f())
                @test real(result) ≈ real(k) * reference rtol = 1.0e-12
                @test imag(result) ≈ imag(k) * reference rtol = 1.0e-12
            end
        end
        @test SymbolicUtils._checked_exact_mul(Complex{Int}(typemax(Int), 1), 2) == Complex(2 * big(typemax(Int)), 2)
        @test SymbolicUtils._checked_exact_mul(Complex{Int}(3, 4), 2) isa Complex{Int}
    end

    @testset "unsigned and extreme rational exponents" begin
        unsigned = UInt(1) // UInt(2)
        @test eval(toexpr(C(1 // 2)^unsigned)) ≈ sqrt(0.5)
        @test eval(toexpr(C(2)^unsigned)) ≈ sqrt(2.0)
        @test eval(toexpr(1 / (C(2)^unsigned))) ≈ 1 / sqrt(2.0)
        @test eval(toexpr(C(2)^(1 // 2))) ≈ sqrt(2.0)
        extreme = -typemax(Int) // (typemax(Int) - 1)
        @test eval(toexpr(C(2)^extreme)) ≈ 0.5
        @test eval(toexpr(1 / C(2)^extreme)) ≈ 2.0
    end

    @testset "external integer coefficients" begin
        @test isequal(Coeff(2) * x, 2x)
        @test isequal(x * Coeff(2), 2x)
        @test isequal(Coeff(2) * sqrt(C(3)) * x, 2 * sqrt(C(3)) * x)
        big_product = typemax(Int) * x * 2
        @test unwrap_const(arguments(big_product)[1]) == big(typemax(Int)) * 2
    end

    @testset "non-finite rational bases" begin
        @test unwrap_const(C(1 // 0)^(1 // 2)) == Inf
        @test eval(toexpr(C(1 // 0)^(1 // 2))) == Inf
        @test unwrap_const(C(1 // 0)^(1 // 3)) == Inf
        @test unwrap_const(C(1 // 0)^(-1 // 2)) == 0.0
        @test unwrap_const(C(1 // 0)^(-1 // 3)) == 0.0
        @test operation(C(-1 // 0)^(1 // 2)) === (^)
        @test SymbolicUtils._radical_parts(0, 1 // 2) == (0, 1, 0 // 1)
        @test_throws ArgumentError SymbolicUtils._radical_parts(0, -1 // 2)
    end

    for generator in (toexpr, f -> SymbolicUtils.Code.fast_toexpr(f, SymbolicUtils.IRStructure{SymReal}(), Dict{Any, Any}()))
        @testset "runtime powers" begin
            for (var, expr, input, expected) in (
                    (i, i^(5 // 2), Int64(10)^12, 1.0e30),
                    (x, cbrt(cbrt(x)), -512.0, -2.0),
                    (z, z^(1 // 3), -8.0 + 0.0im, (-8.0 + 0.0im)^(1 // 3)),
                    (x, x^((big(typemax(Int)) + 3) // 3), 1.0, 1.0),
                )
                @test begin
                    f = eval(generator(SymbolicUtils.Code.Func([var], [], expr)))
                    @invokelatest(f(input)) ≈ expected
                end
            end
            f = eval(generator(SymbolicUtils.Code.Func([x], [], x^(1 // 3))))
            @test_throws DomainError @invokelatest(f(-8.0))
        end
    end
end
