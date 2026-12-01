_power_sum_unit(x) = x isa Integer && (x == 1 || x == -1)
_power_sum_scalar_base(x) = symtype(x) <: Real && !is_array_shape(shape(x))

function _match_power_sum(terms, bases::NTuple{N, S}, degree) where {N, S}
    all(_power_sum_scalar_base, bases) || return nothing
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

function _take_power_sum!(remaining, powers, match)
    match === nothing && return remaining
    matched, power = match
    isempty(powers) && (remaining = copy(remaining))
    for key in matched
        delete!(remaining, key)
    end
    push!(powers, power)
    return remaining
end

function _power_sum_candidates(terms::ACDict{T}) where {T}
    pairs = ntuple(_ -> NTuple{2, BasicSymbolic{T}}[], 4)
    cubes = NTuple{3, BasicSymbolic{T}}[]
    # Only mixed monomials can nominate bases. The canonical Add dictionary
    # already combines like terms and supplies exact coefficient lookups.
    for (monomial, coefficient) in terms
        coefficient isa Integer && ismul(monomial) || continue
        factors = @match monomial begin
            BSImpl.AddMul(; dict) => dict
        end
        if length(factors) == 3 && (coefficient == 6 || coefficient == -6) &&
                all(p -> p isa Integer && p == 1, values(factors))
            push!(cubes, Tuple(keys(factors)))
        elseif length(factors) == 2
            p, q = values(factors)
            p isa Integer && q isa Integer && 1 <= p <= 4 && 1 <= q <= 4 || continue
            min(p, q) == 1 || continue
            degree = Int(p + q)
            (coefficient == degree || coefficient == -degree) || continue
            push!(pairs[degree - 1], Tuple(keys(factors)))
        end
    end
    return pairs, cubes
end

function _orient_power_sum_edges!(edges)
    # Orient by degree to bound each forward neighbor set by O(√E).
    # Break ties by vertex index so each triangle is proposed once.
    order = Dict(x => (length(neighbors), i) for (i, (x, neighbors)) in enumerate(edges))
    for (x, neighbors) in edges
        filter!(y -> order[x] < order[y], neighbors)
    end
    return edges
end

function _has_unit_square(terms, x)
    coeff = get(terms, x^2, 0)
    return coeff isa Integer && coeff == 1
end

function _square_power_sum_edges(terms::ACDict{T}, pairs) where {T}
    edges = Dict{BasicSymbolic{T}, Set{BasicSymbolic{T}}}()
    for (x, y) in pairs
        all(_power_sum_scalar_base, (x, y)) || continue
        _has_unit_square(terms, x) && _has_unit_square(terms, y) || continue
        push!(get!(Set{BasicSymbolic{T}}, edges, x), y)
        push!(get!(Set{BasicSymbolic{T}}, edges, y), x)
    end
    return _orient_power_sum_edges!(edges)
end

function _match_trinomial_square(terms, edges, x, neighbors)
    isempty(neighbors) && return nothing
    _has_unit_square(terms, x) || return nothing
    for y in neighbors
        _has_unit_square(terms, y) || continue
        for z in edges[y]
            z in neighbors || continue
            match = _match_power_sum(terms, (x, y, z), 2)
            match === nothing || return match
        end
    end
    return nothing
end

_factor_power_sum(ex) = nothing

function _factor_power_sum(ex::BasicSymbolic{T}) where {T <: Union{SymReal, SafeReal}}
    isadd(ex) && symtype(ex) <: Real && !is_array_shape(shape(ex)) || return nothing
    terms, coeff = @match ex begin
        BSImpl.AddMul(; dict, coeff) => (dict, coeff)
    end
    length(terms) >= 3 && count(ispow, keys(terms)) >= 2 || return nothing

    pairs, cubes = _power_sum_candidates(terms)
    powers = BasicSymbolic{T}[]
    remaining = terms
    for bases in cubes
        remaining = _take_power_sum!(remaining, powers, _match_power_sum(remaining, bases, 3))
    end
    if length(remaining) >= 6 && !isempty(pairs[1])
        edges = _square_power_sum_edges(remaining, pairs[1])
        for (x, neighbors) in edges
            match = _match_trinomial_square(remaining, edges, x, neighbors)
            remaining = _take_power_sum!(remaining, powers, match)
        end
    end
    for degree in 5:-1:2, bases in pairs[degree - 1]
        remaining = _take_power_sum!(remaining, powers, _match_power_sum(remaining, bases, degree))
    end
    isempty(powers) && return nothing
    if !isempty(remaining) || !iszero(coeff)
        push!(powers, Add{T}(coeff, remaining; type = symtype(ex), shape = shape(ex)))
    end
    return length(powers) == 1 ? only(powers) : add_worker(T, powers)
end
