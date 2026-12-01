_power_sum_unit(x) = x isa Integer && (x == 1 || x == -1)

function _match_power_sum(terms, bases::NTuple{N, S}, degree) where {N, S}
    all(x -> symtype(x) <: Real && !is_array_shape(shape(x)), bases) || return nothing
    pure_coeffs = map(x -> get(terms, x^degree, 0), bases)
    all(_power_sum_unit, pure_coeffs) || return nothing
    if iseven(degree)
        all(==(1), pure_coeffs) || return nothing
        # Fix the global sign of an even power by making its first base positive.
        bases = Tuple(sort!(collect(bases); lt = <ₑ))
        anchor = first(bases)^(degree - 1)
        signs = ntuple(N) do i
            i == 1 && return 1
            coeff = get(terms, anchor * bases[i], 0)
            coeff isa Integer && (coeff == degree || coeff == -degree) ?
                Int(coeff) ÷ degree : 0
        end
        any(iszero, signs) && return nothing
    else
        signs = map(Int, pure_coeffs)
    end

    matched = S[]
    for i in 0:degree, j in 0:(degree - i)
        k = degree - i - j
        N == 2 && k != 0 && continue
        exponents = (i, j, k)
        key = *(ntuple(t -> bases[t]^exponents[t], N)...)
        coefficient = binomial(degree, i) * binomial(degree - i, j)
        coefficient *= prod(ntuple(t -> signs[t]^exponents[t], N))
        actual = get(terms, key, 0)
        actual isa Integer && actual == coefficient || return nothing
        # Algebraically dependent bases can give the same key for distinct monomials.
        any(isequal(key), matched) && return nothing
        push!(matched, key)
    end
    base = +(ntuple(i -> signs[i] * bases[i], N)...)
    return matched, base^degree
end

function _replace_power_sum(ex::BasicSymbolic{T}, terms, coeff, (matched, power)) where {T}
    rest = copy(terms)
    for key in matched
        delete!(rest, key)
    end
    isempty(rest) && iszero(coeff) && return power
    return Add{T}(coeff, rest; type = symtype(ex), shape = shape(ex)) + power
end

_factor_power_sum(ex) = nothing

function _factor_power_sum(ex::BasicSymbolic{T}) where {T <: Union{SymReal, SafeReal}}
    isadd(ex) && symtype(ex) <: Real && !is_array_shape(shape(ex)) || return nothing
    terms, coeff = @match ex begin
        BSImpl.AddMul(; dict, coeff) => (dict, coeff)
    end
    length(terms) >= 3 && count(ispow, keys(terms)) >= 2 || return nothing

    # Only mixed monomials can nominate bases. The canonical Add dictionary
    # already combines like terms and supplies exact coefficient lookups.
    square_edges = Dict{BasicSymbolic{T}, Set{BasicSymbolic{T}}}()
    best_pair = nothing
    best_degree = 0
    for (monomial, coefficient) in terms
        coefficient isa Integer && ismul(monomial) || continue
        factors = @match monomial begin
            BSImpl.AddMul(; dict) => dict
        end
        if length(factors) == 3 && (coefficient == 6 || coefficient == -6) &&
                all(p -> p isa Integer && p == 1, values(factors))
            match = _match_power_sum(terms, Tuple(keys(factors)), 3)
            match === nothing || return _replace_power_sum(ex, terms, coeff, match)
        elseif length(factors) == 2
            p, q = values(factors)
            p isa Integer && q isa Integer && 1 <= p <= 4 && 1 <= q <= 4 || continue
            min(p, q) == 1 || continue
            degree = Int(p + q)
            (coefficient == degree || coefficient == -degree) || continue
            degree == 2 || degree > best_degree || continue
            bases = Tuple(keys(factors))
            match = _match_power_sum(terms, bases, degree)
            match === nothing && continue
            if degree == 2 && length(terms) >= 6
                x, y = bases
                push!(get!(Set{BasicSymbolic{T}}, square_edges, x), y)
                push!(get!(Set{BasicSymbolic{T}}, square_edges, y), x)
            end
            if degree > best_degree
                best_pair = match
                best_degree = degree
            end
        end
    end

    # A trinomial square has no three-factor monomial. Its complete binomial
    # subsets form a triangle, but their signs must agree around that triangle.
    for (x, neighbors) in square_edges, y in neighbors, z in square_edges[y]
        z in neighbors || continue
        match = _match_power_sum(terms, (x, y, z), 2)
        match === nothing || return _replace_power_sum(ex, terms, coeff, match)
    end
    best_pair === nothing && return nothing
    return _replace_power_sum(ex, terms, coeff, best_pair)
end
