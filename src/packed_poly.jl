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
monomial. Invariant: every term has a distinct monomial, maintained by the
hash index in `pmul`/`_padd_into!`.

`padd`/`pmul`/`ppow`/`pscale` may return an input unchanged (`p^1`, `p*1`), so
returned values alias their operands. Only `_pdrop_zeros!`/`_narrow_ppoly!`
mutate a `PackedPoly`, and only before `_from_ppoly` reads it.

A `keys` collision between two different monomials can leave duplicate terms;
`add_worker` merges them when `_from_ppoly` converts back, so collisions cost
work but not correctness.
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

# single atom^e as a polynomial
function pvar(::Type{T}, vid::Integer, e::Integer = 1) where {T}
    iszero(e) && return pconst(T, 1)
    mono = UInt64[_pack_var(vid, e)]
    return PackedPoly{T}([mono], Number[1], UInt64[hash(mono)])
end

# out-of-place add: r = a + b.
function padd(::Type{T}, a::PackedPoly, b::PackedPoly) where {T}
    r = PackedPoly{T}()
    sizehint!(r.monos, nterms(a) + nterms(b))
    sizehint!(r.coeffs, nterms(a) + nterms(b))
    sizehint!(r.keys, nterms(a) + nterms(b))
    index = Dict{UInt64, Int}()
    sizehint!(index, nterms(a) + nterms(b))
    for i in 1:nterms(a)
        push!(r.monos, a.monos[i])
        push!(r.coeffs, a.coeffs[i])
        push!(r.keys, a.keys[i])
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
        if idx != 0 && r.monos[idx] == b.monos[j]
            r.coeffs[idx] = _coeff_add(r.coeffs[idx], b.coeffs[j])
        else
            push!(r.monos, b.monos[j])
            push!(r.coeffs, b.coeffs[j])
            push!(r.keys, b.keys[j])
            index[b.keys[j]] = length(r.coeffs)
        end
    end
    return r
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
# Plain `*`/`+` matches DynamicPolynomials' overflow behavior: Rational{Int64}
# arithmetic is checked and throws OverflowError (caught by `_retry_widened`);
# Int64 wraps silently in both.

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
    summands = BasicSymbolic{T}[]
    @match expr begin
        BSImpl.AddMul(; coeff, dict, variant) && if variant === AddMulVariant.ADD end => begin
            _iszero(coeff) || push!(summands, Const{T}(coeff))
            for (k, v) in dict
                push!(summands, _isone(v) ? k : mul_worker(T, (Const{T}(v), k)))
            end
        end
        _ => push!(summands, expr)
    end
    return summands
end

function _collect_ordered_products!(
        products::Vector{BasicSymbolic{T}}, buf::Vector{BasicSymbolic{T}},
        summands::Vector{Vector{BasicSymbolic{T}}}, idx::Int, ::Type{T}
    ) where {T}
    if idx > length(summands)
        push!(products, mul_worker(T, buf))
        return products
    end
    for s in summands[idx]
        buf[idx] = s
        _collect_ordered_products!(products, buf, summands, idx + 1, T)
    end
    return products
end

function _distribute_ordered_arrprod(::Type{T}, rest::BasicSymbolic{T}) where {T}
    return @match rest begin
        BSImpl.Term(; f, args) && if f === (*) end => begin
            has_sum = false
            changed = false
            expanded = Vector{BasicSymbolic{T}}(undef, length(args))
            for i in eachindex(args)
                arg = args[i]
                earg = expand(arg)
                expanded[i] = earg
                isequal(earg, arg) || (changed = true)
                isadd(earg) && (has_sum = true)
            end
            if !has_sum
                changed || return nothing
                return BasicSymbolic{T}[mul_worker(T, expanded)]
            end
            summands = Vector{Vector{BasicSymbolic{T}}}(undef, length(expanded))
            total = 1
            for i in eachindex(expanded)
                s = _add_summands(expanded[i])
                summands[i] = s
                total *= length(s)
            end
            total == 0 && return BasicSymbolic{T}[]
            products = Vector{BasicSymbolic{T}}()
            sizehint!(products, total)
            buf = Vector{BasicSymbolic{T}}(undef, length(summands))
            return _collect_ordered_products!(products, buf, summands, 1, T)
        end
        _ => nothing
    end
end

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
                        if v isa Real && safe_isinteger(v) && v >= 0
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
            if f === (^) && !is_array_shape(shape) && isconst(args[2]) && (exp = unwrap_const(args[2]); exp isa Real) && safe_isinteger(exp) && exp >= 0
                base = args[1]
                poly = _to_ppoly!(tab, base, true, widen)
                return ppow(T, poly, Int(exp))
            elseif f === (+) || (f === (*) && _commutative_product(args))
                arg1, restargs = Iterators.peel(args)
                poly = _to_ppoly!(tab, arg1, true, widen)
                for arg in restargs
                    argpoly = _to_ppoly!(tab, arg, true, widen)
                    poly = f === (*) ? pmul(T, poly, argpoly) : padd(T, poly, argpoly)
                end
                return poly
            elseif f === (*)
                coeff, rest = _split_arrterm_scalar_coeff(T, expr)
                rpoly = if recurse && (products = _distribute_ordered_arrprod(T, rest)) !== nothing
                    if isempty(products)
                        pzero(T)
                    else
                        acc = _to_ppoly!(tab, products[1], false, widen)
                        for i in 2:length(products)
                            acc = padd(T, acc, _to_ppoly!(tab, products[i], false, widen))
                        end
                        acc
                    end
                else
                    _atom_ppoly!(tab, rest)
                end
                _isone(coeff) && return rpoly
                cpoly = _to_ppoly!(tab, coeff, recurse, widen)
                return pmul(T, cpoly, rpoly)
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

# Reconstruct a `BasicSymbolic` from a `PackedPoly`. Mirrors `subs_poly`.
function _from_ppoly(tab::PackedPolyTable{T}, p::PackedPoly)::BasicSymbolic{T} where {T}
    add_buffer = ArgsT{T}()
    mul_buffer = ArgsT{T}()
    id_to_sym = tab.id_to_sym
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
