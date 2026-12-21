# Packed sparse polynomial backend for `expand`.
#
# DynamicPolynomials stores each monomial as a `Vector{Int64}` exponent vector
# plus a `Vector{PolyVar}` and a boxed `Number` coefficient inside `Pair`/`Term`
# /`StarAlgebra` wrappers — an n-term product allocates once per operand term.
# This file implements the same algebra over flat arenas: monomials are sorted
# `(varid, exp)` pairs laid out in flat `Int32`/`Int64` arenas, coefficients
# live in one `Vector{Number}`, and monomial identity is a `UInt64` hash of the
# pair list. Variables are integer indices into a per-expression table.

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

"""
    PackedPoly{T}

Sparse polynomial over the atoms of one `expand` call. Term `i`'s monomial is
the sorted pair list `(mvars[j], mexps[j])` for `j in mstart[i]:mend[i]` — only
nonzero exponents are stored. `coeffs[i]` is term `i`'s coefficient and
`keys[i]` a `UInt64` hash of its pair list, used for combine lookups.
Invariant: every term has a distinct monomial (no duplicate pair lists),
maintained by the hash index in `pmul`/`_padd_into!`.

`padd`/`pmul`/`ppow`/`pscale` build fresh polynomials but may return an input
unchanged (`p^1`, `p*1`), so treat returned values as borrowed: only
`_pdrop_zeros!`/`_narrow_ppoly!` mutate a `PackedPoly`, and only on freshly
built results before `_from_ppoly` reads them.

A `keys` collision between two different pair lists appends the second as a
separate term and can leave duplicate monomials; `_from_ppoly` runs every term
through `add_worker`, which merges duplicates into the canonical ADD dict, so
collisions cost work but not correctness. The only hazard is that a duplicate
surviving into a subsequent `ppow`/`pmul` inflates the term count until the
next `_pdrop_zeros!`/conversion pass — bounded by collision probability, not
by expression size.
"""
mutable struct PackedPoly{T}
    mvars::Vector{Int32}    # arena: var id per nonzero exponent
    mexps::Vector{Int64}    # arena: exponent per nonzero entry
    mstart::Vector{Int32}   # term i pairs live at mstart[i]..mend[i]
    mend::Vector{Int32}
    coeffs::Vector{Number}
    keys::Vector{UInt64}    # monomial hash per term
end

PackedPoly{T}() where {T} = PackedPoly{T}(Int32[], Int64[], Int32[], Int32[], Number[], UInt64[])
pzero(::Type{T}) where {T} = PackedPoly{T}()
@inline nterms(p::PackedPoly) = length(p.coeffs)

# FNV-1a over the (varid,exp) pair list of a term.
const _FNV_OFFSET_BASIS = UInt64(1469598103934665603)
const _FNV_PRIME = UInt64(1099511628211)
@inline function _mono_hash(mvars::Vector{Int32}, mexps::Vector{Int64}, lo::Integer, hi::Integer)::UInt64
    h = _FNV_OFFSET_BASIS
    for j in lo:hi
        h = (h ⊻ UInt64(mvars[j])) * _FNV_PRIME
        h = (h ⊻ UInt64(mexps[j])) * _FNV_PRIME
    end
    return h
end

@inline function _pairs_equal(
        mvars::Vector{Int32}, mexps::Vector{Int64}, lo::Integer, hi::Integer,
        v2::Vector{Int32}, e2::Vector{Int64}, lo2::Integer, hi2::Integer
    )::Bool
    hi - lo == hi2 - lo2 || return false
    for k in 0:(hi - lo)
        (mvars[lo + k] == v2[lo2 + k] && mexps[lo + k] == e2[lo2 + k]) || return false
    end
    return true
end

# constant polynomial: the empty pair list is the degree-0 monomial.
const _EMPTY_MONO_HASH = _mono_hash(Int32[], Int64[], 1, 0)
function pconst(::Type{T}, c) where {T}
    _iszero(c) && return pzero(T)
    return PackedPoly{T}(
        Int32[], Int64[], Int32[1], Int32[0], Number[c],
        UInt64[_EMPTY_MONO_HASH]
    )
end

# single atom^e as a polynomial
function pvar(::Type{T}, vid::Integer, e::Integer = 1) where {T}
    iszero(e) && return pconst(T, 1)
    return PackedPoly{T}(
        Int32[vid], Int64[e], Int32[1], Int32[1], Number[1],
        UInt64[_mono_hash(Int32[vid], Int64[e], 1, 1)]
    )
end

# Append a term given its pair list slice; caller guarantees the monomial is new.
function _ppush_term!(p::PackedPoly, v::Vector{Int32}, e::Vector{Int64}, lo::Integer, hi::Integer, coeff, key::UInt64)
    start = length(p.mvars) + 1
    append!(p.mvars, view(v, lo:hi))
    append!(p.mexps, view(e, lo:hi))
    push!(p.mstart, start)
    push!(p.mend, length(p.mvars))
    push!(p.coeffs, coeff)
    push!(p.keys, key)
    return p
end

# out-of-place add: r = a + b.
function padd(::Type{T}, a::PackedPoly, b::PackedPoly) where {T}
    r = PackedPoly{T}()
    sizehint!(r.mvars, length(a.mvars) + length(b.mvars))
    sizehint!(r.mexps, length(a.mexps) + length(b.mexps))
    sizehint!(r.coeffs, nterms(a) + nterms(b))
    index = Dict{UInt64, Int}()
    sizehint!(index, nterms(a) + nterms(b))
    for i in 1:nterms(a)
        _ppush_term!(r, a.mvars, a.mexps, a.mstart[i], a.mend[i], a.coeffs[i], a.keys[i])
        index[a.keys[i]] = i
    end
    _padd_into!(r, index, b)
    _pdrop_zeros!(r)
    return r
end

# In-place add: r += b. `index` maps r's monomial hash -> term index.
function _padd_into!(r::PackedPoly, index::Dict{UInt64, Int}, b::PackedPoly)
    for j in 1:nterms(b)
        idx = get(index, b.keys[j], 0)
        if idx != 0 && _pairs_equal(
                r.mvars, r.mexps, r.mstart[idx], r.mend[idx],
                b.mvars, b.mexps, b.mstart[j], b.mend[j]
            )
            r.coeffs[idx] = _coeff_add(r.coeffs[idx], b.coeffs[j])
        else
            _ppush_term!(r, b.mvars, b.mexps, b.mstart[j], b.mend[j], b.coeffs[j], b.keys[j])
            index[b.keys[j]] = length(r.coeffs)
        end
    end
    return r
end

# multiply all coefficients by `c` (fresh coeff vector; exps shared via copy)
function pscale(::Type{T}, p::PackedPoly, c) where {T}
    _isone(c) && return p
    r = PackedPoly{T}(
        copy(p.mvars), copy(p.mexps), copy(p.mstart), copy(p.mend),
        Number[_coeff_mul(x, c) for x in p.coeffs], copy(p.keys)
    )
    _pdrop_zeros!(r)
    return r
end

# out-of-place multiply: r = a * b via merge-join of sorted pair lists.
function pmul(::Type{T}, a::PackedPoly, b::PackedPoly) where {T}
    na = nterms(a); nb = nterms(b)
    (na == 0 || nb == 0) && return pzero(T)
    if na == 1 && a.mstart[1] > a.mend[1]
        return pscale(T, b, a.coeffs[1])
    end
    if nb == 1 && b.mstart[1] > b.mend[1]
        return pscale(T, a, b.coeffs[1])
    end
    r = PackedPoly{T}()
    cap = na * nb
    sizehint!(r.mvars, min(cap * 2, length(a.mvars) * nb + length(b.mvars) * na))
    sizehint!(r.mexps, cap * 2)
    sizehint!(r.coeffs, cap)
    index = Dict{UInt64, Int}()
    sizehint!(index, cap)
    tmpv = Int32[]
    tmpe = Int64[]
    for i in 1:na
        a_lo, a_hi = a.mstart[i], a.mend[i]
        ca = a.coeffs[i]
        for j in 1:nb
            b_lo, b_hi = b.mstart[j], b.mend[j]
            empty!(tmpv); empty!(tmpe)
            # merge-join the two sorted pair lists
            pa = a_lo; pb = b_lo
            while pa <= a_hi && pb <= b_hi
                va = a.mvars[pa]; vb = b.mvars[pb]
                if va < vb
                    push!(tmpv, va); push!(tmpe, a.mexps[pa]); pa += 1
                elseif vb < va
                    push!(tmpv, vb); push!(tmpe, b.mexps[pb]); pb += 1
                else
                    push!(tmpv, va); push!(tmpe, a.mexps[pa] + b.mexps[pb]); pa += 1; pb += 1
                end
            end
            while pa <= a_hi
                push!(tmpv, a.mvars[pa]); push!(tmpe, a.mexps[pa]); pa += 1
            end
            while pb <= b_hi
                push!(tmpv, b.mvars[pb]); push!(tmpe, b.mexps[pb]); pb += 1
            end
            key = _mono_hash(tmpv, tmpe, 1, length(tmpv))
            idx = get(index, key, 0)
            c = _coeff_mul(ca, b.coeffs[j])
            if idx != 0 && _pairs_equal(
                    r.mvars, r.mexps, r.mstart[idx], r.mend[idx],
                    tmpv, tmpe, 1, length(tmpv)
                )
                r.coeffs[idx] = _coeff_add(r.coeffs[idx], c)
            else
                _ppush_term!(r, tmpv, tmpe, 1, length(tmpv), c, key)
                index[key] = length(r.coeffs)
            end
        end
    end
    _pdrop_zeros!(r)
    return r
end

# r = p^n for integer n >= 0 via binary exponentiation.
function ppow(::Type{T}, p::PackedPoly, n::Integer) where {T}
    n == 0 && return pconst(T, 1)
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
            p.mstart[w] = p.mstart[i]
            p.mend[w] = p.mend[i]
            p.coeffs[w] = p.coeffs[i]
            p.keys[w] = p.keys[i]
        end
    end
    w == n && return p
    resize!(p.mstart, w)
    resize!(p.mend, w)
    resize!(p.coeffs, w)
    resize!(p.keys, w)
    # The monomial arenas keep their dead slices — `mstart`/`mend` still point
    # at the right ranges, and the whole `PackedPoly` is a per-call temporary.
    return p
end

# --- coefficient arithmetic over a small concrete union --------------------
Base.@nospecializeinfer function _coeff_mul(
        @nospecialize(a::Number), @nospecialize(b::Number)
    )
    if a isa Int64
        b isa Int64 && return a * b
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
    return a * b
end

Base.@nospecializeinfer function _coeff_add(
        @nospecialize(a::Number), @nospecialize(b::Number)
    )
    if a isa Int64
        b isa Int64 && return a + b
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
    return a + b
end

# --- BasicSymbolic <-> PackedPoly conversion -------------------------------
# `_to_ppoly!` must classify subexpressions as polynomial structure or opaque
# atoms exactly as `_to_poly!` does; the two must change together.

function _atom_ppoly!(tab::PackedPolyTable{T}, expr::BasicSymbolic{T}) where {T}
    vid = var_id!(tab, expr)
    return pvar(T, vid, 1)
end

function _to_ppoly!(tab::PackedPolyTable{T}, expr::BasicSymbolic{T}, recurse::Bool, widen::Bool) where {T}
    return @match expr begin
        BSImpl.Const(; val) => pconst(T, _maybe_widen(val, widen))
        BSImpl.Sym() => _atom_ppoly!(tab, expr)
        BSImpl.AddMul(; coeff, dict, variant) => begin
            @match variant begin
                AddMulVariant.ADD => begin
                    poly = pconst(T, _maybe_widen(coeff, widen))
                    for (k, v) in dict
                        tpoly = _to_ppoly!(tab, k, recurse, widen)
                        cv = _maybe_widen(v, widen)
                        _isone(cv) || (tpoly = pscale(T, tpoly, cv))
                        poly = padd(T, poly, tpoly)
                    end
                    return poly
                end
                AddMulVariant.MUL => begin
                    poly = pconst(T, _maybe_widen(coeff, widen))
                    for (k, v) in dict
                        if safe_isinteger(v) && v >= 0
                            tpoly = _to_ppoly!(tab, k, recurse, widen)
                            _isone(v) || (tpoly = ppow(T, tpoly, Int(v)))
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
            if f === (^) && isconst(args[2]) && (exp = unwrap_const(args[2]); exp isa Real) && safe_isinteger(exp) && exp >= 0
                base = args[1]
                poly = _to_ppoly!(tab, base, true, widen)
                return ppow(T, poly, Int(exp))
            elseif f === (*) || f === (+)
                arg1, restargs = Iterators.peel(args)
                poly = _to_ppoly!(tab, arg1, true, widen)
                for arg in restargs
                    argpoly = _to_ppoly!(tab, arg, true, widen)
                    poly = f === (*) ? pmul(T, poly, argpoly) : padd(T, poly, argpoly)
                end
                return poly
            else
                if recurse
                    expr = BSImpl.Term{T}(f, map(expand, args); type, shape)
                end
                return _atom_ppoly!(tab, expr)
            end
        end
        BSImpl.Div(; num, den, type, shape) => begin
            if isconst(den)
                npoly = _to_ppoly!(tab, num, recurse, widen)
                d = _maybe_widen(unwrap_const(den), widen)
                c = d isa Union{Integer, Rational} ? (1 // d) : (1 / d)
                return pscale(T, npoly, c)
            end
            if recurse
                expr = BSImpl.Div{T}(expand(num), expand(den), false; type, shape)
            end
            return _atom_ppoly!(tab, expr)
        end
        _ => _atom_ppoly!(tab, expr)
    end
end

# Narrow every coefficient in place on the widen path (mirrors `_narrow_coeffs`).
function _narrow_ppoly!(p::PackedPoly, keep_big::Bool)
    for i in 1:nterms(p)
        p.coeffs[i] = _narrow_coeff(p.coeffs[i], keep_big)
    end
    return p
end

# Reconstruct a `BasicSymbolic` from a `PackedPoly`. Mirrors `subs_poly`
function _from_ppoly(tab::PackedPolyTable{T}, p::PackedPoly)::BasicSymbolic{T} where {T}
    add_buffer = ArgsT{T}()
    mul_buffer = ArgsT{T}()
    id_to_sym = tab.id_to_sym
    for i in 1:nterms(p)
        empty!(mul_buffer)
        push!(mul_buffer, Const{T}(p.coeffs[i]))
        for j in p.mstart[i]:p.mend[i]
            v = id_to_sym[p.mvars[j]]
            e = p.mexps[j]
            push!(mul_buffer, isone(e) ? v : v^e)
        end
        push!(add_buffer, mul_worker(T, mul_buffer))
    end
    return add_worker(T, add_buffer)
end
