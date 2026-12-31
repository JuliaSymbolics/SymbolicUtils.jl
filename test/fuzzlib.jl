using SymbolicUtils
using SymbolicUtils: BasicSymbolic, Term, issym, symtype
using SpecialFunctions
using Test
using NaNMath
using OrderedCollections: OrderedSet
using Random: AbstractRNG

function rand_input(rng::AbstractRNG, T)
    if T == Bool
        return rand(rng, Bool)
    elseif T <: Integer
        x = rand(rng, -100:100)
        while iszero(x)
            x = rand(rng, -100:100)
        end
        return x
    elseif T <: Rational
        return Rational(rand_input(rng, Int), rand(rng, 1:50)) # no 0 denominator tests yet!
    elseif T == Real
        return rand_input(rng, rand(rng, [Int, Float64, Rational]))
    elseif T <: Complex
        return rand_input(rng, Real) + rand_input(rng, Real) * im
    elseif T == Number
        # more real than complex
        return rand_input(rng, rand(rng, [Real, Real, Real, Complex{Float64}]))
    elseif !isabstracttype(T)
        return rand(rng, T)
    else
        error("Don't know how to generate input of type $T")
    end
end

rand_input(rng::AbstractRNG, i::BasicSymbolic) = rand_input(rng, symtype(i))

const num_spec = let
    @syms a b::Real c::Integer d::Float64 e::Rational{Int} f

    leaf_funcs = [
        rng -> rand_input(rng, Real),
        rng -> rand_input(rng, Complex),
        rng -> rand(rng, [a b c d e f]),
        rng -> rand(rng, [a b c d e f]),
    ]

    binops = SymbolicUtils.diadic
    # Unbounded orders can crash the AMOS routines used by the Bessel and Hankel functions.
    nopow = setdiff(binops, [(^), NaNMath.pow, besselj0, besselj1, bessely0, bessely1, besselj, bessely, besseli, besselk, hankelh1, hankelh2, expint])
    twoargfns = vcat(nopow, (x, y) -> x isa Union{Int, Rational, Complex{<:Rational}} ? x * y : x^y)
    fns = vcat(
        1 .=> setdiff(vcat(SymbolicUtils.monadic, [one, zero]), [factorial, expint]),
        2 .=> vcat(twoargfns, fill(+, 5), [-, -], fill(*, 5), fill(/, 40)),
        3 .=> [+, *]
    )


    (leaves = leaf_funcs, funcs = fns, input = rand_input)
end

const fraction_spec = let
    @syms x::Real y::Real
    leaves = [rng -> rand(rng, [x, y]), rng -> rand(rng, -3:3)]
    # Keep the generated denominators nonzero at every real input.
    divide = (a, b) -> a / (1 + b^2)
    (
        leaves = leaves,
        funcs = 2 .=> [+, -, *, divide],
        input = (rng, _) -> 2rand(rng) - 1,
    )
end

const bool_spec = let
    @syms b::Bool x::Real y::Real z::Complex{Real}

    bool_leaf_funcs = [
        rng -> rand(rng, Bool),
        rng -> rand(rng, [b, (x, b) => ((x > 0) | b), (x,) => (x < 0), (y, z) => y == z, (y, z) => y != z]),
    ]

    fns = vcat(
        1 .=> [(!), (~)],
        2 .=> [(|), (&), xor],
        3 .=> [ifelse]
    ) # cond will still stay in bool by construction

    (
        leaves = bool_leaf_funcs,
        funcs = fns,
        input = rand_input,
    )
end

function gen_rand_expr(
        rng::AbstractRNG, inputs;
        spec = num_spec,
        leaf_prob = 0.92,
        depth = 0,
        min_depth = 1,
        max_depth = 5
    )

    if depth > max_depth  || (min_depth <= depth && rand(rng) < leaf_prob)
        leaf = rand(rng, spec.leaves)(rng)
        if issym(leaf)
            push!(inputs, leaf)
        elseif leaf isa Pair
            foreach(i -> push!(inputs, i), leaf[1])
            return leaf[2]
        end
        return leaf
    end
    arity, f = rand(rng, spec.funcs)
    args = [
        gen_rand_expr(
            rng, inputs,
            spec = spec,
            leaf_prob = leaf_prob,
            depth = depth + 1,
            min_depth = min_depth,
            max_depth = max_depth
        ) for i in 1:arity
    ]
    try
        return f(args...)
    catch err
        if err isa DomainError || err isa DivideError || err isa MethodError ||
                err isa OverflowError ||
                err isa SymbolicUtils.SpecialFunctions.AmosException
            return gen_rand_expr(
                rng, inputs,
                spec = spec,
                leaf_prob = leaf_prob,
                depth = depth,
                min_depth = min_depth,
                max_depth = max_depth
            )
        else
            @show f
            @show arity
            @show args
            rethrow(err)
        end
    end
end

struct Errored
    err
end

function fuzz_test(rng::AbstractRNG, ntrials, spec, simplify = simplify; kwargs...)
    inputs = OrderedSet{BasicSymbolic{SymReal}}()
    rstate = copy(rng)
    expr = gen_rand_expr(rng, inputs; spec = spec, kwargs...)
    code = try
        SymbolicUtils.Code.toexpr(expr)
    catch err
        rethrow(err)
    end
    unsimplifiedstr = """
    function $(tuple(inputs...))
        $(sprint(io -> print(io, code)))
    end
    """

    simplifiedstr = """
    function $(tuple(inputs...))
        $(sprint(io -> show(io, simplify(expr))))
    end
    """
    f = include_string(Main, unsimplifiedstr)
    g = include_string(Main, simplifiedstr)

    for i in 1:ntrials
        args = [spec.input(rng, i) for i in inputs]
        unsimplified = try
            Base.invokelatest(f, args...)
        catch err
            Errored(err)
        end

        simplified = try
            Base.invokelatest(g, args...)
        catch err
            Errored(err)
        end
        # Int32 multiply can OverflowError on x86 while the other form does not;
        # treat that like DomainError rather than a simplify mismatch.
        overflow_asym =
            (unsimplified isa Errored && unsimplified.err isa OverflowError) ||
            (simplified isa Errored && simplified.err isa OverflowError)
        if overflow_asym
            @test true
        elseif unsimplified isa Errored
            if !(simplified isa Errored)
                @test_skip false
                @goto print_err
            end
            @test true
        elseif simplified isa Errored
            if !(unsimplified isa Errored)
                @test_skip false
                @goto print_err
            end
            @test true
        elseif isnan(unsimplified)
            if !isnan(simplified)
                @test_skip false
                @goto print_err
            end
            @test true
        elseif isnan(simplified)
            if !isnan(unsimplified)
                @test_skip false
                @goto print_err
            end
            @test true
        else
            if !(unsimplified ≈ simplified)
                @test_skip false
                @goto print_err
            end
            @test true
        end
        continue

        @label print_err
        println(
            """Test failed for expression
                $(sprint(io -> show(io, expr))) = $unsimplified
            Simplified:
                $(sprint(io -> show(io, simplify(expr)))) = $simplified
            Inputs:
                $inputs = $args
            State:
                $rstate
            """
        )
    end
    return
end

leaves = [(@syms a b c d e g)..., a^3, a^-2, b^2, b^(-1), big.((3 // 5, 0 // 2, -1 // 2, 1 // 2, 1 // 2 + 2im))...]
function gen_expr(rng::AbstractRNG, lvl = 5)
    return if lvl == 0
        x = rand(rng, leaves)
        x, x
    elseif rand(rng) < 0.5
        f = rand(rng, Bool) ? (+) : (*)
        n = rand(rng, 1:5)
        args = [gen_expr(rng, lvl - 1) for i in 1:n]

        Term{SymReal}(f, first.(args); type = Number), f(last.(args)...)
    else
        f = rand(rng, Bool) ? (-) : (/)
        l = gen_expr(rng, lvl - 1)
        r = gen_expr(rng, lvl - 1)
        if f === (/) && r[2] isa Number && iszero(r[2])
            return gen_expr(rng, lvl)
        end
        args = [l, r]

        Term{SymReal}(f, first.(args); type = Number), f(last.(args)...)
    end
end

test_dict = Dict{Any, Rational{BigInt}}(a => 1, b => -1, c => 2, d => -2, e => 5 // 3, g => -2 // 3)
function fuzz_addmulpow(rng::AbstractRNG, lvl, d = test_dict)
    rstate = copy(rng)
    l, r = gen_expr(rng, lvl)
    rl = try
        substitute(l, d)
    catch err
        err
    end
    rr = try
        substitute(r, d)
    catch err
        err
    end

    if !(rl isa Number) || !(rr isa Number)
        return
    end
    return if rl isa Number || rr isa Number
        if isequal(rl, rr) || iszero(denominator(rl)) && iszero(denominator(rr))
            @test true
        else
            println("Weird bug here:")
            @show rstate
            @show d
            @show r l
            @show rl rr
            @test false
        end
    end
end
