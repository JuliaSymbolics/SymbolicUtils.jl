using Test, SymbolicUtils
using SymbolicUtils: Rewriters

@testset "Powers of sums" begin
    @syms a::Int b::Int c::Int d::Int
    evaluate(ex, values) = unwrap_const(substitute(ex, Dict(zip((a, b, c), values))))
    function expansion(bases, signs, degree, subtract)
        powers = Iterators.product(ntuple(_ -> 0:degree, length(bases))...)
        result = 0
        for p in powers
            sum(p) == degree || continue
            coefficient = factorial(degree) ÷ prod(factorial, p)
            coefficient *= prod(s^e for (s, e) in zip(signs, p))
            monomial = prod(x^e for (x, e) in zip(bases, p) if e > 0)
            result = if subtract && coefficient < 0
                result - abs(coefficient) * monomial
            else
                result + coefficient * monomial
            end
        end
        return result
    end

    cases = vcat(
        [((a, b), (1, s), n) for n in 2:5 for s in (1, -1)],
        [((a, b, c), s, n) for n in 2:3 for s in ((1, 1, 1), (1, 1, -1), (1, -1, -1))],
    )
    @testset "$signs, degree $degree" for (bases, signs, degree) in cases
        base = sum(s * x for (s, x) in zip(signs, bases))
        expected = base^degree
        for subtract in (false, true)
            ex = expansion(bases, signs, degree, subtract)
            factored = simplify(ex)
            @test isequal(factored, expected)
            for values in ((1, 2, 3), (2, 3, 5), (0, -3, 4))
                @test evaluate(factored, values) == sum(s * x for (s, x) in zip(signs, values))^degree
            end
        end
    end

    corrected = a^2 - 2*a*b - 2*a*c + b^2 + 2*b*c + c^2
    @test isequal(simplify(corrected), (a - b - c)^2)
    @test evaluate(simplify(corrected), (2, 3, 5)) == 36
    near_miss = a^2 + 2*a*b - 2*a*c + b^2 + 2*b*c + c^2
    @test !isequal(simplify(near_miss), (a - b - c)^2)
    @test evaluate(simplify(near_miss), (1, 2, 3)) == 24
    @test evaluate(simplify(near_miss), (2, 3, 5)) == 60
    @test isequal(simplify(a^2 + 2*a*b + b^2 + d + 7), (a + b)^2 + d + 7)
    @test isequal(simplify(a^2 + b^2 + 2*a*b - 2*a*b - a^2), b^2)
    @test isequal(simplify((a + b)^3; expand=true), expand((a + b)^3))
    @test isequal(simplify(corrected; rewriter=Rewriters.Empty()), corrected)
    @test isequal(simplify(corrected; threaded=true), (a - b - c)^2)

    symbols = [SymbolicUtils.Sym{SymReal}(Symbol(:power_sum_test_, i); type=Int) for i in 1:10]
    for terms in (symbols, symbols .^ 2)
        sums = (+(terms[1:9]...), +(terms...))
        @test all(ex -> isequal(simplify(ex), ex), sums)
        allocated = map(ex -> @allocated(simplify(ex)), sums)
        @test allocated[2] <= 4 * allocated[1]
        @test allocated[2] <= 16 * 1024^2
    end
end

@testset "Power-sum candidates and disjoint matches" begin
    @syms center::Int
    leaves = [SymbolicUtils.Sym{SymReal}(Symbol(:power_sum_leaf_, i); type=Int) for i in 1:32]
    star = center^2 + sum(y^2 + 2 * center * y for y in leaves)
    edges = Dict(0 => Dict(i => 1 for i in eachindex(leaves)))
    for i in eachindex(leaves)
        edges[i] = Dict(0 => 1)
    end
    SymbolicUtils._orient_power_sum_edges!(edges)
    @test isempty(edges[0])
    @test all(i -> edges[i] == Dict(0 => 1), eachindex(leaves))
    @test isequal(expand(SymbolicUtils._factor_power_sum(star)), star)

    pairs = collect(zip(leaves[1:2:end], leaves[2:2:end]))
    disjoint = sum(x^2 + 2 * x * y + y^2 for (x, y) in pairs)
    expected = sum((x + y)^2 for (x, y) in pairs)
    @test isequal(SymbolicUtils._factor_power_sum(disjoint), expected)
    @test isequal(simplify(disjoint), expected)
end

@testset "Dense inconsistent square signs" begin
    symbols = [SymbolicUtils.Sym{SymReal}(Symbol(:power_sum_dense_, i); type=Int) for i in 1:32]
    for count in (8, 16, 32)
        xs = symbols[1:count]
        squares = Dict(x^2 => 1 for x in xs)
        edges = Dict(x => Dict(y => -1 for y in xs if !isequal(x, y)) for x in xs)
        SymbolicUtils._orient_power_sum_edges!(edges)
        anchor = first(x for x in xs if length(edges[x]) == count - 1)
        match, budget = SymbolicUtils._match_trinomial_square(squares, edges, anchor, edges[anchor], 3)
        @test match === nothing
        @test iszero(budget)

        near_miss = sum(keys(squares)) - sum(2 * xs[i] * xs[j] for i in 1:count for j in (i + 1):count)
        rewritten = SymbolicUtils._factor_power_sum(near_miss)
        @test isequal(expand(rewritten), near_miss)
    end
end

@testset "Trigonometric identities before partial powers" begin
    @syms a::Real t::Real
    expr = a^2 + 2 * a * sin(t) + sin(t)^2 + cos(t)^2 - 1
    expected = a^2 + 2 * a * sin(t)
    @test isequal(simplify(expr), expected)
end
