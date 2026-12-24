using Test
using LinearAlgebra: norm
using SymbolicUtils
using SymbolicUtils: BasicSymbolic, SymReal, SafeReal, TreeReal, ShapeVecT, Unknown,
    symtype, shape, operation, arguments, iscall, unwrap_const, promote_symtype,
    promote_shape
using SymbolicUtils.Code: toexpr, fast_toexpr, NameState

evalat(ex, bindings) = unwrap_const(substitute(ex, bindings; fold = Val(true)))

function count_expr_nodes(ex)
    ex isa Expr || return 1
    return 1 + sum(count_expr_nodes, ex.args; init = 0)
end

@testset "raw atomic complex domain semantics" begin
    @syms x::Real y::Real z::Complex{Real} n::Number m::Number

    @test conj(x) === x
    @test real(x) === x
    @test SymbolicUtils._iszero(imag(x))

    cz = conj(z)
    @test !isequal(cz, z)
    @test operation(cz) === conj
    @test symtype(cz) == symtype(z)
    @test symtype(real(z)) <: Real
    @test symtype(imag(z)) <: Real
    @test isequal(conj(cz), z)
    @test isequal(real(cz), real(z))
    @test isequal(imag(cz), -imag(z))

    cn = conj(n)
    @test !isequal(cn, n)
    @test operation(cn) === conj
    @test symtype(cn) == Number

    @test operation(exp(z)) === exp
    @test operation(sin(z)) === sin
    @test operation(cos(z)) === cos
    @test operation(log(z)) === log
    @test operation(sqrt(z)) === sqrt

    phase = exp(im * x)
    @test operation(phase) === exp
    @test Set(SymbolicUtils.search_variables(phase)) == Set([x])
    @test isequal(simplify(conj(phase)), exp(-im * x))

    @testset "real-valued projections are stable under rebuild" begin
        rn = real(n)
        in_ = imag(n)
        @test symtype(rn) <: Real
        @test symtype(in_) <: Real

        rn2 = substitute(rn, Dict(n => m))
        in2 = substitute(in_, Dict(n => m))
        @test symtype(rn2) <: Real
        @test symtype(in2) <: Real
        @test operation(rn2) === real
        @test operation(in2) === imag
    end

    @testset "promote_symtype and promote_shape for complex-relevant ops" begin
        for v in (z, n)
            @test symtype(abs(v)) <: Real
            @test symtype(abs2(v)) <: Real
            @test symtype(angle(v)) <: Real
            @test shape(angle(v)) == ShapeVecT()
            @test symtype(hypot(v)) <: Real
            @test shape(hypot(v)) == ShapeVecT()
            @test symtype(hypot(v, x)) <: Real
            @test shape(hypot(v, x)) == ShapeVecT()
            @test symtype(norm(v)) <: Real
            @test symtype(cis(v)) <: Complex
            @test symtype(cispi(v)) <: Complex
            @test shape(cis(v)) == ShapeVecT()
            @test shape(cispi(v)) == ShapeVecT()
        end
        @test symtype(cis(x)) <: Complex
        @test symtype(cispi(x)) <: Complex
        @test promote_symtype(reim, Complex{Real}) == Tuple{Real, Real}
        @test promote_symtype(reim, ComplexF64) == Tuple{Float64, Float64}
        @test promote_shape(reim, ShapeVecT()) == ShapeVecT((1:2,))
        @test promote_symtype(complex, Number) == Complex{Real}
        @test promote_symtype(complex, Matrix{Float64}) == Matrix{ComplexF64}
        @test promote_symtype(real, Matrix{ComplexF64}) == Matrix{Float64}
        @test promote_symtype(imag, Matrix{ComplexF64}) == Matrix{Float64}
        @test promote_symtype(norm, Number) == Real
        @test promote_symtype(norm, Vector{Number}) == Real
    end

    @testset "bare Complex UnionAll normalization" begin
        s = SymbolicUtils.Sym{SymReal}(:zc; type = Complex)
        @test symtype(s) === Complex{Real}
        t = SymbolicUtils.Term{SymReal}(identity, [s]; type = Complex)
        @test symtype(t) === Complex{Real}
        @test promote_symtype(real, Complex) === Real
        @test promote_symtype(imag, Complex) === Real
        @test promote_symtype(abs, Complex) === Real
        @test promote_symtype(abs2, Complex) === Real
        @test promote_symtype(angle, Complex) === Real
        @test promote_symtype(+, Complex, Real) === Complex{Real}
        @test promote_symtype(+, Real, Complex) === Complex{Real}
        @test promote_symtype(+, Complex, Complex) === Complex{Real}
    end

    @testset "explicit Cartesian complex terms stay intact in polyform and conj" begin
        c = SymbolicUtils.term(complex, x, y; type = Complex{Real})
        @test symtype(c) == Complex{Real}
        @test shape(c) == ShapeVecT()
        @test isequal(real(c), x)
        @test isequal(imag(c), y)
        @test isequal(conj(c), SymbolicUtils.term(complex, x, -y; type = Complex{Real}))
        @test isequal(simplify(c), c)

        # Zero imaginary part and signed-zero branch cuts survive expand/simplify.
        @syms a::Float64
        c_pos0 = SymbolicUtils.term(complex, a, 0.0; type = ComplexF64)
        c_neg0 = SymbolicUtils.term(complex, a, -0.0; type = ComplexF64)
        @test isequal(evalat(expand(sqrt(c_pos0)), Dict(a => -4.0)), 0.0 + 2.0im)
        @test isequal(evalat(simplify(sqrt(c_pos0); expand = true), Dict(a => -4.0)), 0.0 + 2.0im)
        @test isequal(evalat(expand(log(c_neg0)), Dict(a => -4.0)), log(ComplexF64(-4.0, -0.0)))

        # TreeReal Cartesian terms stay evaluable under expand.
        ta = SymbolicUtils.Sym{TreeReal}(:a; type = Float64)
        tb = SymbolicUtils.Sym{TreeReal}(:b; type = Float64)
        tc = SymbolicUtils.Term{TreeReal}(complex, [ta, tb]; type = ComplexF64, shape = ShapeVecT())
        @test evalat(expand(tc), Dict(ta => -4.0, tb => 3.0)) === ComplexF64(-4.0, 3.0)
    end

    @testset "real-basis projection and safe simplification" begin
        @syms r1::Real r2::Real i1::Real i2::Real z1::Complex{Real} z2::Complex{Real}
        x1 = r1 + i1 * im
        x2 = r2 + i2 * im

        @test isequal(real(im * r1), SymbolicUtils.zero_of_vartype(SymReal))
        @test isequal(imag(im * r1), r1)
        @test isequal(conj(im * r1), -im * r1)
        @test isequal(real(x1), r1)
        @test isequal(imag(x1), i1)
        @test isequal(conj(x1), r1 - i1 * im)

        direct_im = imag((1 - im) * r1 + (1 + im) * r2)
        direct_re = real((1 // 5 - (3 // 5) * im) * r1 + ((3 // 5) + (1 // 5) * im) * r2)
        @test isequal(direct_im, -r1 + r2)
        @test isequal(direct_re, (1 // 5) * r1 + (3 // 5) * r2)

        # expand distributes real-keyed products into a real-keyed Add, so simplify resolves them.
        @test SymbolicUtils._iszero(simplify(real(x1 * x2) - (r1 * r2 - i1 * i2); expand = true))
        @test SymbolicUtils._iszero(simplify(imag(x1 * x2) - (r1 * i2 + i1 * r2); expand = true))

        # Linear Add and strictly-Complex real-factor Mul simplify safely.
        @test isequal(simplify(real(z1 + z2)), real(z1) + real(z2))
        @test isequal(simplify(imag(z1 + z2)), imag(z1) + imag(z2))
        @test isequal(simplify(real(r1 * z1)), r1 * real(z1))
        @test isequal(simplify(imag(r1 * z1)), r1 * imag(z1))

        # conj homomorphism and Schwarz reflection.
        @test isequal(simplify(conj(z1 + z2)), conj(z1) + conj(z2))
        @test isequal(simplify(conj(z1 * z2)), conj(z1) * conj(z2))
        @test isequal(simplify(conj(z1 / z2)), conj(z1) / conj(z2))
        @test isequal(simplify(conj(z1^3)), conj(z1)^3)
        @test isequal(simplify(conj(sin(z1))), sin(conj(z1)))
        @test isequal(simplify(conj(cos(z1))), cos(conj(z1)))
        @test isequal(simplify(conj(exp(z1))), exp(conj(z1)))
        @test SymbolicUtils._iszero(simplify(imag(z1 + conj(z1))))

        # General complex products stay opaque (no O(2^n) blowup or NaN on Number).
        @test iscall(real(z1 * z2)) && operation(real(z1 * z2)) === real
        @test iscall(simplify(real(z1 * z2))) && operation(simplify(real(z1 * z2))) === real
        @test iscall(simplify(real(exp(z1)))) && operation(simplify(real(exp(z1)))) === real
    end

    @testset "IEEE-754 safety for Number products, TreeReal signed zero, and linear code size" begin
        @syms p::Number q::Number r::Number
        for ex in (imag(n * m), simplify(SymbolicUtils.term(imag, n * m)))
            @test isequal(evalat(ex, Dict(n => Inf, m => 1.0)), imag(Inf * 1.0))
        end
        @test isequal(evalat(imag(p * q * r), Dict(p => 1.0e308, q => 1.0e308, r => 2.0)), 0.0)
        @test isequal(evalat(simplify(SymbolicUtils.term(imag, p * q * r)), Dict(p => 1.0e308, q => 1.0e308, r => 2.0)), 0.0)

        # TreeReal preserves -0.0.
        tc1 = SymbolicUtils.Const{TreeReal}(ComplexF64(-0.0, 2.0))
        tc2 = SymbolicUtils.Const{TreeReal}(ComplexF64(-0.0, 3.0))
        @test isequal(evalat(real(tc1 + tc2), Dict()), -0.0)

        # Linear code size for long complex products (no 2^n explosion).
        for V in (SymReal, TreeReal)
            syms_12 = [SymbolicUtils.Sym{V}(Symbol(:z, i); type = ComplexF64) for i in 1:12]
            prod_12 = foldl(*, syms_12)
            @test count_expr_nodes(toexpr(imag(prod_12))) <= 100
        end
    end

    @testset "projections of real sums and products stay symbolic ($V)" for V in (SymReal, SafeReal, TreeReal)
        a = SymbolicUtils.Sym{V}(:a; type = Real)
        b = SymbolicUtils.Sym{V}(:b; type = Real)
        for e in (a + b, a * b)
            @test real(e) === e
            @test imag(e) isa BasicSymbolic{V}
            @test SymbolicUtils._iszero(imag(e))
        end
        @test simplify(SymbolicUtils.Term{V}(imag, [a]; type = Real)) isa BasicSymbolic{V}
    end
end

@testset "array projection shapes and matrix product order" begin
    for V in (SymReal, SafeReal)
        sh = ShapeVecT((1:2, 1:2))
        a = SymbolicUtils.Sym{V}(:A; type = Matrix{ComplexF64}, shape = sh)
        b = SymbolicUtils.Sym{V}(:B; type = Matrix{ComplexF64}, shape = sh)
        ar = SymbolicUtils.Sym{V}(:Ar; type = Matrix{Float64}, shape = sh)

        @test real(ar) === ar
        @test conj(ar) === ar
        @test shape(imag(ar)) == sh
        @test symtype(imag(ar)) == Matrix{Float64}

        @test shape(real(a)) == sh
        @test shape(imag(a)) == sh
        @test symtype(real(a)) == Matrix{Float64}
        @test symtype(imag(a)) == Matrix{Float64}

        av = ComplexF64[1 + 2im 3 - im; -2 + im 4 + 3im]
        bv = ComplexF64[2 - im -1 + im; 3 + 2im 1 - im]
        for f in (real, imag)
            result = evalat(f(a * b), Dict(a => av, b => bv))
            @test result == f.(av * bv)
        end
    end
end

@testset "complex Pow, Div, branch cuts, exponents, and poly_to_gcd_form" begin
    @syms x::Real z::Complex{Real}

    # Type-shadowing regressions in Pow and Div.
    @test symtype((2 * x)^(0.5 + 0.5im)) <: Complex
    @test symtype((2 * x) / (1 + im)) <: Complex
    @test symtype(1 / (2 * z)) <: Complex

    # Unsound branch-cut regressions.
    @test !isequal(simplify(exp(z)^0.5), exp(0.5 * z))
    @test isequal(simplify(exp(z)^2), exp(2 * z))
    @test isequal(simplify(exp(x)^0.5), exp(0.5 * x))
    @test isequal(evalat((im * z)^0.5, Dict(z => -1.0 + 0.0im)), (-im)^0.5)

    # Complex constant exponents must not throw isless(::Complex, ::Complex).
    @test iscall((x^(1 + im)) / (x^(2 + im)))
    @test isequal(simplify_fractions((x^(1 + im)) / (x^(1 + im))), SymbolicUtils.one_of_vartype(SymReal))
    @test isequal(SymbolicUtils.pow(2.0, 1 + im), 2.0^(1 + im))
    @test evalat(((x^(1 + im)) * (1 / x^(2 + im))), Dict(x => 2.0)) ≈ 2.0^(-1.0 + 0.0im)

    # poly_to_gcd_form with zero-imaginary complex coefficients (including rational mix).
    @syms u
    sf1 = simplify_fractions(u / ((1 + 0im) * u^2 - (2 + 0im) * u + (1 + 0im)))
    @test evalat(sf1, Dict(u => 3.0)) ≈ 0.75
    sf2 = simplify_fractions(((1 // 2) * u + (1 + 0im)) / ((1 // 2) * u^2 + (1 + 0im) * u))
    @test evalat(sf2, Dict(u => 3.0)) ≈ 1 / 3
end

@testset "nanmath codegen skips Complex expressions" begin
    @syms z::Complex{Real} x::Real
    st = NameState()
    st.rewrites[:nanmath] = true

    for f in (sqrt, log, sin, cos, tan)
        ex = toexpr(f(z), st)
        @test !occursin("NaNMath", string(ex))
        f_eval = eval(:(z -> $ex))
        @test Base.invokelatest(f_eval, 1.0 + 2.0im) ≈ f(1.0 + 2.0im)

        ir = SymbolicUtils.IRStructure{SymReal}()
        fex = fast_toexpr(f(z), ir, Dict{Any, Any}(:nanmath => true))
        @test !occursin("NaNMath", string(fex))
        ff_eval = eval(:(z -> $fex))
        @test Base.invokelatest(ff_eval, 1.0 + 2.0im) ≈ f(1.0 + 2.0im)
    end

    # Complex power and complex-from-real (sin(im * x)).
    for (expr, sym, val, expected) in (
            (z^0.5, :z, 1.0 + 2.0im, (1.0 + 2.0im)^0.5),
            (sin(im * x), :x, 1.0, sin(im)),
            (sqrt(im * x), :x, 2.0, sqrt(2.0im)),
        )
        ex = toexpr(expr, st)
        @test !occursin("NaNMath", string(ex))
        @test Base.invokelatest(eval(:($sym -> $ex)), val) ≈ expected

        ir = SymbolicUtils.IRStructure{SymReal}()
        fex = fast_toexpr(expr, ir, Dict{Any, Any}(:nanmath => true))
        @test !occursin("NaNMath", string(fex))
        @test Base.invokelatest(eval(:($sym -> $fex)), val) ≈ expected
    end
end
