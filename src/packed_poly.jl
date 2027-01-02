# Packed sparse polynomial backend for `expand`.
#
# DynamicPolynomials stores each monomial as a `Vector{Int64}` exponent vector
# plus a `Vector{PolyVar}` and a boxed `Number` coefficient inside `Pair`/`Term`
# /`StarAlgebra` wrappers — an n-term product allocates once per operand term.
# This file implements the same algebra over flat arrays: a monomial is a
# sorted `Vector{UInt64}` where each element packs a variable id (high 32 bits)
# and its exponent (low 32 bits), coefficients live in one `Vector{Number}`,
# and a `Dict{UInt64,Int}` maps `hash(monomial)` to term index for combines.
# Variables are integer indices into a per-expression table.

"""
    PackedPolyTable

Per-`expand` variable table mapping `BasicSymbolic` atoms to small integer
variable ids and back. Atoms are subexpressions that are opaque to the
polynomial structure (symbols, non-algebraic terms, non-constant-power terms,
non-constant denominators).
"""
struct PackedPolyTable{T}
    sym_to_id::Dict{BasicSymbolic{T}, Int}
    id_to_sym::Vector{BasicSymbolic{T}}
end
PackedPolyTable{T}() where {T} = PackedPolyTable{T}(Dict{BasicSymbolic{T}, Int}(), BasicSymbolic{T}[])

function var_id!(t::PackedPolyTable{T}, x::BasicSymbolic{T})::Int where {T}
    return get!(t.sym_to_id, x) do
        push!(t.id_to_sym, x)
        length(t.id_to_sym)
    end
end

# Pack (varid, exp) into one UInt64: varid in the high 32 bits, exp in the low
# 32. varid is bounded by distinct atoms; exp is non-negative (negative powers
# are routed to atoms by _to_ppoly!). Must throw rather than mask on e > 2^32:
# a masked exponent silently drops or corrupts the variable.
@inline function _pack_var(vid::Integer, e::Integer)::UInt64
    (e < 0 || e > 0xffffffff) && throw(OverflowError("monomial exponent out of range"))
    return (UInt64(vid) << 32) | UInt64(e)
end
@inline _unpack_var(u::UInt64)::Int = Int(u >> 32)
@inline _unpack_exp(u::UInt64)::Int = Int(u & 0xffffffff)

"""
    PackedPoly{T}

Sparse polynomial over the atoms of one `expand` call. `monos[i]` is term `i`'s
monomial — a sorted `Vector{UInt64}` of packed (varid, exp) pairs, only nonzero
exponents stored — `coeffs[i]` its coefficient, `keys[i]` the `hash` of its
monomial. `_poly_add_into!` tracks colliding hashes in auxiliary buckets.

`pmul`/`ppow`/`pscale` may return an input unchanged (`p^1`, `p*1`).
`_poly_add_into!` requires an owned accumulator, but can share monomials with
the addend because monomials are not mutated.

A `keys` collision in `pmul` can leave duplicate terms, which `add_worker`
merges when `_from_ppoly` converts back.
"""
mutable struct PackedPoly{T}
    monos::Vector{Vector{UInt64}}
    coeffs::Vector{Number}
    keys::Vector{UInt64}
end

PackedPoly{T}() where {T} = PackedPoly{T}(Vector{UInt64}[], Number[], UInt64[])
pzero(::Type{T}) where {T} = PackedPoly{T}()
@inline nterms(p::PackedPoly) = length(p.coeffs)

# constant polynomial: the empty monomial is degree 0.
const _EMPTY_MONO = UInt64[]
const _EMPTY_MONO_HASH = hash(_EMPTY_MONO)
function pconst(::Type{T}, c) where {T}
    _iszero(c) && return pzero(T)
    return PackedPoly{T}([copy(_EMPTY_MONO)], Number[c], UInt64[_EMPTY_MONO_HASH])
end

# A single atom with unit coefficient in the current integer type.
function pvar(::Type{T}, vid::Integer, unit::Integer) where {T}
    mono = UInt64[_pack_var(vid, 1)]
    return PackedPoly{T}([mono], Number[unit], UInt64[hash(mono)])
end

mutable struct _PolyAddIndex
    slots::Dict{UInt64, Int}
    collisions::Dict{UInt64, Vector{Int}}
    live::Int
end

function _insert_poly_add_slot!(index::_PolyAddIndex, key::UInt64, slot::Int, idx::Int)
    if slot == 0
        index.slots[key] = idx
    elseif slot > 0
        index.slots[key] = -1
        index.collisions[key] = Int[slot, idx]
    else
        push!(index.collisions[key], idx)
    end
    index.live += 1
    return nothing
end

function _poly_add_index(p::PackedPoly)
    slots = Dict{UInt64, Int}()
    sizehint!(slots, nterms(p))
    index = _PolyAddIndex(slots, Dict{UInt64, Vector{Int}}(), 0)
    for (idx, key) in enumerate(p.keys)
        _insert_poly_add_slot!(index, key, get(slots, key, 0), idx)
    end
    return index
end

# In-place add: r += b. Slot -1 denotes a collision bucket.
function _poly_add_into!(r::PackedPoly, index::_PolyAddIndex, b::PackedPoly)
    canceled_keys = nothing
    for j in 1:nterms(b)
        key = b.keys[j]
        mono = b.monos[j]
        slot = get(index.slots, key, 0)
        idx = slot > 0 ? slot : (slot < 0 ? last(index.collisions[key]) : 0)
        if idx != 0 && r.monos[idx] == mono
            was_zero = _iszero(r.coeffs[idx])
            r.coeffs[idx] = _coeff_add(r.coeffs[idx], b.coeffs[j])
            if _iszero(r.coeffs[idx])
                if !was_zero
                    index.live -= 1
                    canceled_keys === nothing && (canceled_keys = UInt64[])
                    push!(canceled_keys, key)
                end
            elseif was_zero
                index.live += 1
            end
        else
            push!(r.monos, mono)
            push!(r.coeffs, b.coeffs[j])
            push!(r.keys, key)
            _insert_poly_add_slot!(index, key, slot, nterms(r))
        end
    end
    if canceled_keys !== nothing
        for key in canceled_keys
            slot = get(index.slots, key, 0)
            if slot > 0 && _iszero(r.coeffs[slot])
                delete!(index.slots, key)
            elseif slot < 0
                bucket = index.collisions[key]
                while !isempty(bucket) && _iszero(r.coeffs[last(bucket)])
                    pop!(bucket)
                end
                if length(bucket) == 1
                    index.slots[key] = only(bucket)
                    delete!(index.collisions, key)
                elseif isempty(bucket)
                    delete!(index.collisions, key)
                    delete!(index.slots, key)
                end
            end
        end
    end
    return r
end

function _compact_poly_add!(p::PackedPoly, index::_PolyAddIndex)
    nterms(p) <= max(64, 2 * index.live) && return index
    _pdrop_zeros!(p)
    return _poly_add_index(p)
end

# multiply all coefficients by `c` (fresh coeff vector)
function pscale(::Type{T}, p::PackedPoly, c) where {T}
    _isone(c) && return p
    r = PackedPoly{T}(copy(p.monos), Number[_coeff_mul(x, c) for x in p.coeffs], copy(p.keys))
    _pdrop_zeros!(r)
    return r
end

# Sum two sorted packed-var lists into `tmp` (merge-join; same var sums exps).
function _mono_mul!(tmp::Vector{UInt64}, am::Vector{UInt64}, bm::Vector{UInt64})
    empty!(tmp)
    pa = 1; pb = 1
    na = length(am); nb = length(bm)
    while pa <= na && pb <= nb
        va = am[pa]; vb = bm[pb]
        av = _unpack_var(va); bv = _unpack_var(vb)
        if av < bv
            push!(tmp, va); pa += 1
        elseif bv < av
            push!(tmp, vb); pb += 1
        else
            push!(tmp, _pack_var(av, _unpack_exp(va) + _unpack_exp(vb)))
            pa += 1; pb += 1
        end
    end
    while pa <= na
        push!(tmp, am[pa]); pa += 1
    end
    while pb <= nb
        push!(tmp, bm[pb]); pb += 1
    end
    return tmp
end

function _pmul_square_reserve(p::PackedPoly, cap::Int)
    min_id = typemax(Int)
    max_id = 0
    max_degree = 0
    for mono in p.monos
        isempty(mono) && continue
        min_id = min(min_id, _unpack_var(first(mono)))
        max_id = max(max_id, _unpack_var(last(mono)))
        max_id - min_id >= 4 && return cap

        degree = 0
        for u in mono
            exp = _unpack_exp(u)
            exp > 127 - degree && return cap
            degree += exp
        end
        max_degree = max(max_degree, degree)
    end
    max_degree == 0 && return cap
    nvars = max_id - min_id + 1
    # A square of degree ≤ 2d in k variables has at most binomial(2d + k, k) terms.
    return min(cap, binomial(2 * max_degree + nvars, nvars))
end

# out-of-place multiply: r = a * b via merge-join of sorted packed monomials.
function pmul(::Type{T}, a::PackedPoly, b::PackedPoly) where {T}
    na = nterms(a); nb = nterms(b)
    (na == 0 || nb == 0) && return pzero(T)
    if na == 1 && isempty(a.monos[1])
        return pscale(T, b, a.coeffs[1])
    end
    if nb == 1 && isempty(b.monos[1])
        return pscale(T, a, b.coeffs[1])
    end
    r = PackedPoly{T}()
    cap = na * nb
    if a === b && na > 32
        cap = _pmul_square_reserve(a, cap)
    end
    sizehint!(r.monos, cap)
    sizehint!(r.coeffs, cap)
    sizehint!(r.keys, cap)
    index = Dict{UInt64, Int}()
    sizehint!(index, cap)
    tmp = UInt64[]
    for i in 1:na
        ca = a.coeffs[i]
        for j in 1:nb
            _mono_mul!(tmp, a.monos[i], b.monos[j])
            key = hash(tmp)
            c = _coeff_mul(ca, b.coeffs[j])
            idx = get(index, key, 0)
            if idx != 0 && r.monos[idx] == tmp
                r.coeffs[idx] = _coeff_add(r.coeffs[idx], c)
            else
                push!(r.monos, copy(tmp))
                push!(r.coeffs, c)
                push!(r.keys, key)
                index[key] = length(r.coeffs)
            end
        end
    end
    _pdrop_zeros!(r)
    return r
end

# r = p^n for integer n >= 0 via binary exponentiation.
function ppow(::Type{T}, p::PackedPoly, n::Integer, widen::Bool) where {T}
    n == 0 && return pconst(T, _maybe_widen(1, widen))
    n == 1 && return p
    n < 0 && throw(ArgumentError("negative polynomial power"))
    result = pconst(T, 1)
    base = p
    e = n
    while e > 1
        if isodd(e)
            result = pmul(T, result, base)
        end
        base = pmul(T, base, base)
        e >>= 1
    end
    return pmul(T, result, base)
end

# Drop terms whose coefficient collapsed to zero (in place).
function _pdrop_zeros!(p::PackedPoly)
    n = nterms(p)
    w = 0  # write index
    for i in 1:n
        _iszero(p.coeffs[i]) && continue
        w += 1
        if w != i
            p.monos[w] = p.monos[i]
            p.coeffs[w] = p.coeffs[i]
            p.keys[w] = p.keys[i]
        end
    end
    w == n && return p
    resize!(p.monos, w)
    resize!(p.coeffs, w)
    resize!(p.keys, w)
    return p
end

# --- coefficient arithmetic over a small concrete union --------------------
# `coeffs` is `Vector{Number}`, so `a * b` on its elements dispatches on the
# abstract `Number` signature. Each op union-splits the common pairs
# `(Int64, Rational{Int64}, Float64)` and calls the concrete op directly;
# other combinations fall through to generic `*`/`+`. `@nospecialize` avoids
# one specialization per runtime type pair.
#
# Checked fixed-width integer operations trigger the same widened retry as
# overflowing rational operations. Other coefficient types use normal arithmetic.
const PackedFixedInteger = Union{
    Int8, Int16, Int32, Int64, Int128, UInt8, UInt16, UInt32, UInt64, UInt128, Bool,
}

Base.@nospecializeinfer function _coeff_mul(
        @nospecialize(a::Number), @nospecialize(b::Number)
    )
    if a isa Int64
        b isa Int64 && return Base.Checked.checked_mul(a, b)
        b isa Rational{Int64} && return a * b
        b isa Float64 && return a * b
    elseif a isa Rational{Int64}
        b isa Int64 && return a * b
        b isa Rational{Int64} && return a * b
        b isa Float64 && return a * b
    elseif a isa Float64
        b isa Int64 && return a * b
        b isa Rational{Int64} && return a * b
        b isa Float64 && return a * b
    end
    if a isa PackedFixedInteger && b isa PackedFixedInteger
        try
            return Base.Checked.checked_mul(a, b)
        catch e
            if e isa InexactError && ((a isa Signed) != (b isa Signed))
                throw(OverflowError("mixed signed/unsigned coefficient promotion"))
            end
            rethrow()
        end
    end
    return a * b
end

Base.@nospecializeinfer function _coeff_add(
        @nospecialize(a::Number), @nospecialize(b::Number)
    )
    if a isa Int64
        b isa Int64 && return Base.Checked.checked_add(a, b)
        b isa Rational{Int64} && return a + b
        b isa Float64 && return a + b
    elseif a isa Rational{Int64}
        b isa Int64 && return a + b
        b isa Rational{Int64} && return a + b
        b isa Float64 && return a + b
    elseif a isa Float64
        b isa Int64 && return a + b
        b isa Rational{Int64} && return a + b
        b isa Float64 && return a + b
    end
    if a isa PackedFixedInteger && b isa PackedFixedInteger
        try
            return Base.Checked.checked_add(a, b)
        catch e
            if e isa InexactError && ((a isa Signed) != (b isa Signed))
                throw(OverflowError("mixed signed/unsigned coefficient promotion"))
            end
            rethrow()
        end
    end
    return a + b
end

# --- BasicSymbolic <-> PackedPoly conversion -------------------------------
# `_to_ppoly!` must classify subexpressions as polynomial structure or opaque
# atoms exactly as `_to_poly!` does; the two must change together.

function _commutative_product(args)
    seen_array = false
    for arg in args
        if is_array_shape(shape(arg))
            seen_array && return false
            seen_array = true
        end
    end
    return true
end

function _add_summands(expr::BasicSymbolic{T}) where {T}
    summands = Tuple{Number, BasicSymbolic{T}}[]
    @match expr begin
        BSImpl.AddMul(; coeff, dict, variant) && if variant === AddMulVariant.ADD end => begin
            _iszero(coeff) || push!(summands, (1, Const{T}(coeff)))
            for (k, v) in dict
                push!(summands, (v, k))
            end
        end
        BSImpl.Term(; f, args) && if f === (+) end => begin
            for arg in args
                push!(summands, (1, arg))
            end
        end
        _ => push!(summands, (1, expr))
    end
    return summands
end

function _ordered_product_parts(::Type{T}, expr::BasicSymbolic{T}) where {T}
    is_array_shape(shape(expr)) || return one_of_vartype(T), expr
    return _split_arrterm_scalar_coeff(T, expr)
end

function _ordered_products(rest::BasicSymbolic{T}) where {T}
    args = arguments(rest)
    # Explicit buffers keep generic array shape inference out of polynomial conversion.
    expanded = ArgsT{T}()
    for arg in args
        push!(expanded, expand(arg))
    end
    !any(is_operation(+)(arg) for arg in expanded) && isequal(expanded, args) && return nothing
    summands = Vector{Tuple{Number, BasicSymbolic{T}}}[]
    for arg in expanded
        push!(summands, _add_summands(arg))
    end
    return Iterators.product(summands...)
end

function _ordered_product!(factors::ArgsT{T}, coeffs::ArgsT{T}, summands) where {T}
    empty!(factors)
    empty!(coeffs)
    for (weight, term) in summands
        _isone(weight) || push!(coeffs, Const{T}(weight))
        if is_array_shape(shape(term))
            coeff, factor = _split_arrterm_scalar_coeff(T, term)
            push!(factors, factor)
        else
            coeff = term
        end
        _isone(coeff) || push!(coeffs, coeff)
    end
    return mul_worker(T, factors)
end

function _atom_ppoly!(tab::PackedPolyTable{T}, expr::BasicSymbolic{T}, widen::Bool) where {T}
    vid = var_id!(tab, expr)
    return pvar(T, vid, _maybe_widen(1, widen))
end

function _to_ppoly!(tab::PackedPolyTable{T}, expr::BasicSymbolic{T}, recurse::Bool, widen::Bool) where {T}
    return @match expr begin
        BSImpl.Const(; val) => pconst(T, _maybe_widen(val, widen))
        BSImpl.Sym() => _atom_ppoly!(tab, expr, widen)
        BSImpl.AddMul(; coeff, dict, variant) => begin
            @match variant begin
                AddMulVariant.ADD => begin
                    poly = pconst(T, _maybe_widen(coeff, widen))
                    index = _poly_add_index(poly)
                    for (k, v) in dict
                        tpoly = _to_ppoly!(tab, k, recurse, widen)
                        cv = _maybe_widen(v, widen)
                        _isone(cv) || (tpoly = pscale(T, tpoly, cv))
                        _poly_add_into!(poly, index, tpoly)
                        index = _compact_poly_add!(poly, index)
                    end
                    return _pdrop_zeros!(poly)
                end
                AddMulVariant.MUL => begin
                    poly = pconst(T, _maybe_widen(coeff, widen))
                    for (k, v) in dict
                        if v isa Real && safe_isinteger(v) && 0 <= v
                            tpoly = _to_ppoly!(tab, k, recurse, widen)
                            _isone(v) || (tpoly = ppow(T, tpoly, Int(v), widen))
                        else
                            tpoly = _to_ppoly!(tab, k^v, recurse, widen)
                        end
                        poly = pmul(T, poly, tpoly)
                    end
                    return poly
                end
            end
        end
        BSImpl.Term(; f, args, type, shape) => begin
            if f === (^) && !is_array_shape(shape) && isconst(args[2]) && (exp = unwrap_const(args[2]); exp isa Real) && safe_isinteger(exp) && 0 <= exp
                base = args[1]
                poly = _to_ppoly!(tab, base, true, widen)
                return ppow(T, poly, Int(exp), widen)
            elseif f === (+) || (f === (*) && _commutative_product(args))
                arg1, restargs = Iterators.peel(args)
                poly = _to_ppoly!(tab, arg1, true, widen)
                if f === (+)
                    isempty(restargs) && return poly
                    index = _poly_add_index(poly)
                    for arg in restargs
                        _poly_add_into!(poly, index, _to_ppoly!(tab, arg, true, widen))
                        index = _compact_poly_add!(poly, index)
                    end
                    return _pdrop_zeros!(poly)
                end
                for arg in restargs
                    argpoly = _to_ppoly!(tab, arg, true, widen)
                    poly = pmul(T, poly, argpoly)
                end
                return poly
            elseif f === (*)
                coeff, rest = _ordered_product_parts(T, expr)
                rpoly = if recurse && (products = _ordered_products(rest)) !== nothing
                    poly = pzero(T)
                    index = _poly_add_index(poly)
                    factors = ArgsT{T}()
                    coeffs = ArgsT{T}()
                    for summands in products
                        product = _ordered_product!(factors, coeffs, summands)
                        tpoly = _to_ppoly!(tab, product, false, widen)
                        for c in coeffs
                            tpoly = pmul(T, tpoly, _to_ppoly!(tab, c, false, widen))
                        end
                        _poly_add_into!(poly, index, tpoly)
                    end
                    _pdrop_zeros!(poly)
                else
                    _atom_ppoly!(tab, rest, widen)
                end
                _isone(coeff) && return rpoly
                return pmul(T, _to_ppoly!(tab, coeff, recurse, widen), rpoly)
            else
                if recurse
                    expr = BSImpl.Term{T}(f, map(expand, args); type, shape)
                end
                return _atom_ppoly!(tab, expr, widen)
            end
        end
        BSImpl.Div(; num, den, type, shape) => begin
            if isconst(den)
                npoly = _to_ppoly!(tab, num, recurse, widen)
                d = _maybe_widen(unwrap_const(den), widen)
                c = d isa Integer ? safe_div(1, d) : (1 / d)
                return pscale(T, npoly, c)
            end
            if recurse
                expr = BSImpl.Div{T}(expand(num), expand(den), false; type, shape)
            end
            return _atom_ppoly!(tab, expr, widen)
        end
        _ => _atom_ppoly!(tab, expr, widen)
    end
end

function _narrow_ppoly!(p::PackedPoly, keep_big::Bool)
    # Keep a widened integer coefficient domain when a term still needs it.
    keep_bigint = any(c -> c isa BigInt && !(typemin(Int) <= c <= typemax(Int)), p.coeffs)
    for i in 1:nterms(p)
        c = p.coeffs[i]
        keep_bigint && c isa BigInt && continue
        p.coeffs[i] = _narrow_coeff(c, keep_big)
    end
    return p
end

# Reconstruct a `BasicSymbolic` from a `PackedPoly`. Mirrors `subs_poly`.
function _from_ppoly(tab::PackedPolyTable{T}, p::PackedPoly)::BasicSymbolic{T} where {T}
    add_buffer = ArgsT{T}()
    mul_buffer = ArgsT{T}()
    id_to_sym = tab.id_to_sym
    # `mul_worker` rejects atoms with a non-numeric symtype, so a lone one is returned as
    # is. Numeric atoms take the general path, which normalizes them.
    if nterms(p) == 1 && isone(p.coeffs[1]) && length(p.monos[1]) == 1
        u = only(p.monos[1])
        v = id_to_sym[_unpack_var(u)]
        isone(_unpack_exp(u)) && !_is_array_of_symbolics(v) && !_numeric_or_arrnumeric_symtype(v) && return v
    end
    for i in 1:nterms(p)
        empty!(mul_buffer)
        push!(mul_buffer, Const{T}(p.coeffs[i]))
        for u in p.monos[i]
            v = id_to_sym[_unpack_var(u)]
            e = _unpack_exp(u)
            push!(mul_buffer, isone(e) ? v : v^e)
        end
        push!(add_buffer, mul_worker(T, mul_buffer))
    end
    return add_worker(T, add_buffer)
end
