using Test
using Combinatorics
using SymbolicUtils
using SymbolicUtils: <ₑ, arguments, Term, Const, get_degrees

@syms a b c

function istotal(x, y)
    #either
    if x <ₑ y
        return !(y <ₑ x)
    elseif y <ₑ x
        return !(x <ₑ y) # already tested
    else
        # neither, equal
        return isequal(x, y)
    end
end

@test istotal(a, a)
@test istotal(a, b)
@test istotal(2, a)
@test 2 <ₑ Const{SymReal}(2)
@test Const{SymReal}(2) <ₑ Const{SymReal}(3)
@test Const{SymReal}(2) <ₑ a
@test !(Const{SymReal}(3) <ₑ Const{SymReal}(2))
@test 2 <ₑ a
@test a <ₑ b
@test istotal(a, 2a)
@test a <ₑ 2a
@test istotal(b * a, a)
@test istotal(a, b * a)
@test !(b * a <ₑ b + a)
@test Term{SymReal}(^, [1, -1]) <ₑ a
@test istotal(a, Term{SymReal}(^, [1, -1]))

@testset "operator order" begin
    fs = (*, -, +)
    for i in 1:length(fs)
        f = fs[i]
        @test f(a, b) <ₑ f(b, c)
        @test istotal(f(a, b), f(b, c))
        @test !(f(b, b) <ₑ f(b, b))
        @test istotal(f(b, b), f(b, b))
        @test !(f(b, c) <ₑ f(a, b))
        @test istotal(f(b, c), f(a, b))

        @test f(1, b) <ₑ f(2, b)
        @test !(f(2, b) <ₑ f(1, b))
        @test istotal(f(1, b), f(2, b))
        @test istotal(f(2, b), f(1, b))
        @test b <ₑ f(2, b) && !(f(2, b) <ₑ b)

        for j in (i + 1):length(fs)
            g = fs[j]
            @test istotal(f(a, b), g(a, b))
        end
    end
end
@testset "callable variable order" begin
    @syms z() ρ()

    @test istotal(ρ(), -1z())

    @syms b(t) a(t) t
    @test istotal(a(t), b(t))

    @syms y() x()
    @test istotal(x(), y())
end

@testset "Sym vs Term" begin
    @syms x y

    @test x <ₑ (3 + x) && !((3 + x) <ₑ x)
    @test istotal(y, x^2)
end

@testset "small terms" begin
    # this failing was a cause of a nasty stackoverflow #82
    @syms a
    istotal(Term{SymReal}(^, [a, -1]), (a + 2))
end

@testset "transitivity" begin
    # issue #160
    @syms σ x y z
    expr = σ * sin(x + -1y) * (sin(z)^2) * (-1x + y)
    # Note that arguments(expr) no more uses <ₑ
    args = sort(arguments(expr), lt = <ₑ)
    @test all(((a, b),) -> a <ₑ b, combinations(args, 2))
end

@testset "ordering of array-valued constants" begin
    @syms x[1:2, 1:3]
    A = [0.0 1.0; 1.0 0.0]
    B = [1.0 0.0; 0.0 1.0]
    ex = A * x + B * x
    @test isequal(ex, B * x + A * x)
    @test !(SymbolicUtils.:<ₑ(A, A))
    @test SymbolicUtils.:<ₑ(A, B) != SymbolicUtils.:<ₑ(B, A)
    @test string(ex) isa String
end

@testset "ordering of function-valued constants" begin
    @syms x[1:3] y[1:3]
    @test SymbolicUtils.:<ₑ(/, x)
    @test !SymbolicUtils.:<ₑ(x, /)
    ex = (x ./ y) .+ (x .- y)
    @test string(ex) isa String
    @test SymbolicUtils.:<ₑ("a", :b) != SymbolicUtils.:<ₑ(:b, "a")
end

@testset "ordering of held numeric terms" begin
    @syms x
    h = SymbolicUtils.term(^, 4, 1 // 2)
    @test isempty(get_degrees(h))
    @test isempty(get_degrees(1 + h))
    @test isempty(get_degrees((1 + h) / 3))
    @test isempty(get_degrees(3 / (1 + h)))
    @test get_degrees(h + 1 / x) == get_degrees(1 + 1 / x)
    @test get_degrees(1 / x + h) == get_degrees(1 + 1 / x)
    @test istotal((1 + h) / 3, x)
    @test (1 + h) / 3 <ₑ x
    @test istotal((1 + h) / 3, (2 + h) / 3)
    @test istotal((1 + h) * x, x^2)
    @test (1 + h) * x <ₑ x^2
    @test_nowarn @inferred get_degrees(1 + h)
    @test_nowarn @inferred get_degrees((1 + h) / 3 + x)
end
