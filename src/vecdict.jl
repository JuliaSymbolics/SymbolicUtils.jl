"""
    $(TYPEDSIGNATURES)

Key equality inside `VecDict` lookups.
"""
@inline _vecdict_isequal(a, b) = isequal(a, b)

###
### VecDict: flat sorted-vector dictionary for `AddMul` storage. Keys are sorted
### by ascending `hash(key)`; ties are disambiguated at lookup time. Mutation is
### insertion-sort style shifting (O(n) near the front), so bulk construction
### accumulates flat and sorts once instead of inserting entry-by-entry.
###

"""
    $(TYPEDEF)

Maximum size at which `VecDict` lookups use a linear scan instead of binary search.
"""
const VECDICT_LINEAR_SCAN_MAX = 8

"""
    $(TYPEDEF)

An `AbstractDict{K, V}` storing keys and values in parallel flat vectors,
sorted by `hash` of the key. This is the storage type of [`BSImpl.AddMul`](@ref)
dictionaries (see [`ACDict`](@ref)), where `K = BasicSymbolic{T}`.

# Fields

$(TYPEDFIELDS)

# Details

Sort order is `hash(k)` ascending, ties disambiguated by `_vecdict_isequal`.
Lookups are `O(log n)`, merging two sorted dicts is linear-time, and per-key
insertion/deletion is `O(n)` from vector shifting — bulk construction and sorted
merges are the intended fast paths.

!!! note
    `BasicSymbolic` keys are not stored or sorted using the full
    (metadata-including) hash: `keyhashes` holds only the metadata-free structural
    hash, and key equality is `isequal_bsimpl(a, b, false)`. A `VecDict` cannot
    distinguish keys differing only in metadata.
"""
struct VecDict{K, V} <: AbstractDict{K, V}
    keyhashes::Vector{UInt}
    keys::Vector{K}
    vals::Vector{V}
end

# capacity 4 up front: most AC dicts are small
function VecDict{K, V}() where {K, V}
    return VecDict{K, V}(sizehint!(UInt[], 4), sizehint!(K[], 4), sizehint!(V[], 4))
end
VecDict{K}() where {K} = VecDict{K, Number}()

"""
    $(TYPEDSIGNATURES)

Sort parallel key/value vectors by key hash into a `VecDict`, deduplicating
repeated keys (last value wins).
"""
function (::Type{VecDict{K, V}})(keys::Vector{K}, vals::Vector{V}) where {K, V}
    length(keys) == length(vals) ||
        throw(ArgumentError("Keys and values must have the same length."))
    n = length(keys)
    n == 0 && return VecDict{K, V}(UInt[], K[], V[])
    if n == 1
        return VecDict{K, V}(UInt[hash(keys[1])], copy(keys), copy(vals))
    end
    # duplicate keys combine last-wins, matching `Dict` semantics — the stable
    # sort keeps ties in input order so the last occurrence folds in last; inputs
    # are copied before combining since `VecDict_combine` permutes them in place
    return VecDict_combine(
        copy(keys), copy(vals), Vector{UInt}(undef, n), Vector{Int}(undef, n);
        combine = (a, b) -> b, alg = Base.DEFAULT_STABLE
    )
end
VecDict{K}(keys::Vector{K}, vals::Vector{Number}) where {K} = VecDict{K, Number}(keys, vals)

function (::Type{VecDict{K, V}})(p::Pair) where {K, V}
    k, v = p
    return VecDict{K, V}(UInt[hash(k)], K[k], V[v])
end

function (::Type{VecDict{K, V}})(p1::Pair, ps::Pair...) where {K, V}
    return VecDict{K, V}((p1, ps...))
end
VecDict{K}(p::Pair, ps::Pair...) where {K} = VecDict{K, Number}(p, ps...)

"""
    $(TYPEDSIGNATURES)

Construct a `VecDict` of key type `K` from key-value pairs.
"""
function (::Type{VecDict{K, V}})(kvpairs) where {K, V}
    ks = K[]
    vs = V[]
    for (k, v) in kvpairs
        push!(ks, k)
        push!(vs, v isa V ? v : convert(V, v)::V) # see `setindex!`
    end
    if length(ks) <= 1
        keyhashes = Vector{UInt}(undef, length(ks))
        @inbounds for i in eachindex(ks)
            keyhashes[i] = hash(ks[i])
        end
        return VecDict{K, V}(keyhashes, ks, vs)
    end
    # ks/vs are owned here, so combine them in place without the copying
    # constructor — same last-wins semantics (stable sort for tie order)
    return VecDict_combine(
        ks, vs, Vector{UInt}(undef, length(ks)), Vector{Int}(undef, length(ks));
        combine = (a, b) -> b, alg = Base.DEFAULT_STABLE
    )
end
VecDict{K}(kvpairs) where {K} = VecDict{K, Number}(kvpairs)

Base.IteratorSize(::Type{<:VecDict}) = Base.HasLength()
Base.length(d::VecDict) = length(d.keys)
Base.isempty(d::VecDict) = isempty(d.keys)

@inline function Base.iterate(d::VecDict{K, V}, i::Int = 1) where {K, V}
    i > length(d.keys) && return nothing
    return (@inbounds(Pair{K, V}(d.keys[i], d.vals[i])), i + 1)
end

Base.keys(d::VecDict) = d.keys
Base.values(d::VecDict) = d.vals

function Base.copy(d::VecDict{K, V}) where {K, V}
    return VecDict{K, V}(copy(d.keyhashes), copy(d.keys), copy(d.vals))
end

function Base.empty!(d::VecDict)
    empty!(d.keyhashes)
    empty!(d.keys)
    empty!(d.vals)
    return d
end

function Base.sizehint!(d::VecDict, n::Integer)
    sizehint!(d.keyhashes, n)
    sizehint!(d.keys, n)
    sizehint!(d.vals, n)
    return d
end

"""
    $(TYPEDSIGNATURES)

Returns `(idx, found)`: `idx` is the index of `k` if `found`, else the sorted
insertion point.
"""
@inline function _vecdict_search(d::VecDict, k)
    return _vecdict_search_hashed(d, k, hash(k)::UInt)
end

function Base.haskey(d::VecDict, k)
    return _vecdict_search(d, k)[2]
end

function Base.getindex(d::VecDict, k)
    idx, found = _vecdict_search(d, k)
    found || throw(KeyError(k))
    return @inbounds d.vals[idx]
end

function Base.get(d::VecDict, k, default)
    idx, found = _vecdict_search(d, k)
    return found ? @inbounds(d.vals[idx]) : default
end

function Base.setindex!(d::VecDict{K, V}, v, k) where {K, V}
    k = convert(K, k)::K
    # Like `Dict`, a value that is a `V` already is stored as it is. Calling `convert` on it
    # would tie every caller to the `convert(Number, x)` methods that packages add.
    v = v isa V ? v : convert(V, v)::V
    h = hash(k)::UInt
    idx, found = _vecdict_search_hashed(d, k, h)
    if found
        @inbounds d.vals[idx] = v
        return d
    end
    insert!(d.keyhashes, idx, h)
    insert!(d.keys, idx, k)
    insert!(d.vals, idx, v)
    return d
end

# `_vecdict_search` with the key hash precomputed.
@inline function _vecdict_search_hashed(d::VecDict, k, h::UInt)
    hashes = d.keyhashes
    ks = d.keys
    n = length(hashes)
    if n <= VECDICT_LINEAR_SCAN_MAX
        @inbounds for i in 1:n
            hi = hashes[i]
            hi < h && continue
            hi > h && return (i, false)
            j = i
            while j <= n && hashes[j] == h
                kj = ks[j]
                kj === k && return (j, true)
                _vecdict_isequal(kj, k) && return (j, true)
                j += 1
            end
            return (i, false)
        end
        return (n + 1, false)
    end
    lo = 1
    hi = n + 1
    @inbounds while lo < hi
        mid = (lo + hi) >>> 1
        if hashes[mid] < h
            lo = mid + 1
        else
            hi = mid
        end
    end
    j = lo
    @inbounds while j <= n && hashes[j] == h
        kj = ks[j]
        kj === k && return (j, true)
        _vecdict_isequal(kj, k) && return (j, true)
        j += 1
    end
    return (lo, false)
end

function Base.delete!(d::VecDict, k)
    idx, found = _vecdict_search(d, k)
    if found
        deleteat!(d.keyhashes, idx)
        deleteat!(d.keys, idx)
        deleteat!(d.vals, idx)
    end
    return d
end

# Like `Base.filter!` but the predicate is called as `f(key, value)` — no `Pair`
# allocation per entry.
function _vecdict_filter!(f, d::VecDict)
    n = length(d.keys)
    # entries only move after the first drop, so the no-drop case scans once
    firstdrop = 0
    @inbounds for i in 1:n
        if !f(d.keys[i], d.vals[i])
            firstdrop = i
            break
        end
    end
    firstdrop == 0 && return d
    out = firstdrop - 1
    @inbounds for i in firstdrop:n
        f(d.keys[i], d.vals[i]) || continue
        out += 1
        if out != i
            d.keyhashes[out] = d.keyhashes[i]
            d.keys[out] = d.keys[i]
            d.vals[out] = d.vals[i]
        end
    end
    resize!(d.keyhashes, out)
    resize!(d.keys, out)
    resize!(d.vals, out)
    return d
end

function Base.filter!(f, d::VecDict)
    return _vecdict_filter!((k, v) -> f(k => v), d)
end


# Linear pairwise scan of two sorted VecDicts. Tie runs are compared as multisets
# since insertion order within a run can differ; runs are practically length 1.
function _vecdict_pairs_isequal(d1::VecDict, d2::VecDict, keyeq, valeq)
    n = length(d1)
    n == length(d2) || return false
    kh1 = d1.keyhashes
    kh2 = d2.keyhashes
    i = 1
    @inbounds while i <= n
        h = kh1[i]
        kh2[i] == h || return false
        # tie run extents (length-1 fast path)
        e1 = i + 1
        while e1 <= n && kh1[e1] == h
            e1 += 1
        end
        e2 = i + 1
        while e2 <= n && kh2[e2] == h
            e2 += 1
        end
        (e1 - i) == (e2 - i) || return false
        if e1 - i == 1
            keyeq(d1.keys[i], d2.keys[i]) || return false
            valeq(d1.vals[i], d2.vals[i]) || return false
        else
            matched = falses(e1 - i)
            for ii in i:(e1 - 1)
                k1 = d1.keys[ii]
                v1 = d1.vals[ii]
                found = false
                for jj in i:(e2 - 1)
                    matched[jj - i + 1] && continue
                    if keyeq(k1, d2.keys[jj]) && valeq(v1, d2.vals[jj])
                        matched[jj - i + 1] = true
                        found = true
                        break
                    end
                end
                found || return false
            end
        end
        i = e1
    end
    return true
end

function Base.isequal(d1::VecDict, d2::VecDict)
    return _vecdict_pairs_isequal(d1, d2, isequal, isequal)
end
Base.isequal(d1::VecDict, d2::AbstractDict) = invoke(isequal, Tuple{AbstractDict, AbstractDict}, d1, d2)
Base.isequal(d1::AbstractDict, d2::VecDict) = invoke(isequal, Tuple{AbstractDict, AbstractDict}, d1, d2)

function Base.:(==)(d1::VecDict, d2::VecDict)
    length(d1) == length(d2) || return false
    for (k1, v1) in d1
        idx, found = _vecdict_search(d2, k1)
        found || return false
        (@inbounds(d2.vals[idx]) == v1) === true || return false
    end
    return true
end
Base.:(==)(d1::VecDict, d2::AbstractDict) = invoke(==, Tuple{AbstractDict, AbstractDict}, d1, d2)
Base.:(==)(d1::AbstractDict, d2::VecDict) = invoke(==, Tuple{AbstractDict, AbstractDict}, d1, d2)

###
### Merging
###

"""
    $(TYPEDSIGNATURES)

Merge two sorted `VecDict`s into a freshly-allocated result by paired linear
iteration. `combine(vA, vB)` computes values for shared keys, `combineright(vB)`
transforms values of keys only in `B` (defaults to identity). Keys whose combined
value `_iszero` are dropped when `dropzeros` is true. If `zref` is given it counts
the combine-produced zeros, so callers can skip a zero-scan of the result when no
key cancelled.
"""
function merge_vecdicts(
        A::VecDict{K, V}, B::VecDict{K, V};
        combine = +, combineright = identity, dropzeros = false,
        zref::Union{Base.RefValue{Int}, Nothing} = nothing
    ) where {K, V}
    na = length(A)
    nb = length(B)
    keyhashes = Vector{UInt}(undef, na + nb)
    keys = Vector{K}(undef, na + nb)
    vals = Vector{V}(undef, na + nb)
    ah = A.keyhashes
    ak = A.keys
    av = A.vals
    bh = B.keyhashes
    bk = B.keys
    bv = B.vals
    i = 1
    j = 1
    out = 0
    @inbounds while i <= na && j <= nb
        ha = ah[i]
        hb = bh[j]
        if ha < hb
            out += 1
            keyhashes[out] = ha
            keys[out] = ak[i]
            vals[out] = av[i]
            i += 1
        elseif hb < ha
            out += 1
            keyhashes[out] = hb
            keys[out] = bk[j]
            vals[out] = combineright(bv[j])
            j += 1
        else
            # equal hashes: merge the two tie runs pairwise — singleton-run fast
            # path below, multiset matching in the general case
            h = ha
            iend = i + 1
            while iend <= na && ah[iend] == h
                iend += 1
            end
            jstart = j
            jend = j + 1
            while jend <= nb && bh[jend] == h
                jend += 1
            end
            if iend - i == 1 && jend - jstart == 1
                # fast path: singleton runs
                ka = ak[i]
                kb = bk[jstart]
                if ka === kb || _vecdict_isequal(ka, kb)
                    v = combine(av[i], bv[jstart])
                    vzero = (dropzeros || zref !== nothing) && _iszero(v)
                    vzero && zref !== nothing && (zref[] += 1)
                    if !(dropzeros && vzero)
                        out += 1
                        keyhashes[out] = h
                        keys[out] = ka
                        vals[out] = v
                    end
                else
                    out += 1
                    keyhashes[out] = h
                    keys[out] = ka
                    vals[out] = av[i]
                    out += 1
                    keyhashes[out] = h
                    keys[out] = kb
                    vals[out] = combineright(bv[jstart])
                end
                i += 1
                j = jend
                continue
            end
            bmatched = falses(jend - jstart)
            while i < iend
                ka = ak[i]
                matchj = 0
                for jj in jstart:(jend - 1)
                    bmatched[jj - jstart + 1] && continue
                    kb = bk[jj]
                    ka === kb || _vecdict_isequal(ka, kb) || continue
                    matchj = jj
                    break
                end
                if matchj != 0
                    bmatched[matchj - jstart + 1] = true
                    v = combine(av[i], bv[matchj])
                    vzero = (dropzeros || zref !== nothing) && _iszero(v)
                    vzero && zref !== nothing && (zref[] += 1)
                    if !(dropzeros && vzero)
                        out += 1
                        keyhashes[out] = h
                        keys[out] = ka
                        vals[out] = v
                    end
                else
                    out += 1
                    keyhashes[out] = h
                    keys[out] = ka
                    vals[out] = av[i]
                end
                i += 1
            end
            for jj in jstart:(jend - 1)
                bmatched[jj - jstart + 1] && continue
                out += 1
                keyhashes[out] = h
                keys[out] = bk[jj]
                vals[out] = combineright(bv[jj])
            end
            j = jend
        end
    end
    @inbounds while i <= na
        out += 1
        keyhashes[out] = ah[i]
        keys[out] = ak[i]
        vals[out] = av[i]
        i += 1
    end
    @inbounds while j <= nb
        out += 1
        keyhashes[out] = bh[j]
        keys[out] = bk[j]
        vals[out] = combineright(bv[j])
        j += 1
    end
    resize!(keyhashes, out)
    resize!(keys, out)
    resize!(vals, out)
    return VecDict{K, V}(keyhashes, keys, vals)
end

"""
    $(TYPEDSIGNATURES)

Bulk-construct a `VecDict` from parallel vectors which may contain duplicate keys:
hash each key once into `keyhashes_buf`, sort, apply the permutation in place, and
combine duplicates in one linear pass. The input vectors are permuted in place and
captured by the result — callers reusing them as accumulation buffers must replace
them when the result survives (see the worker ownership protocol). Entries whose
combined value `_iszero` are dropped when `dropzeros`. The sort is unstable by
default; pass a stable `alg` when duplicate ordering matters to `combine` (ties
otherwise permute arbitrarily).
"""
function VecDict_combine(
        ks::Vector{K}, vs::Vector{V}, keyhashes_buf::Vector{UInt}, perm_buf::Vector{Int};
        combine = +, dropzeros = false, alg = Base.DEFAULT_UNSTABLE
    ) where {K, V}
    n = length(ks)
    length(vs) == n || throw(ArgumentError("Keys and values must have the same length."))
    if n == 0
        return VecDict{K, V}(UInt[], K[], V[])
    end
    resize!(keyhashes_buf, n)
    resize!(perm_buf, n)
    keyhashes = keyhashes_buf
    perm = perm_buf
    @inbounds for i in 1:n
        keyhashes[i] = hash(ks[i])::UInt
    end
    sortperm!(perm, keyhashes; alg, initialized = false)
    # single cycle-following pass permutes all three arrays in place
    @inbounds for i in 1:n
        perm[i] == 0 && continue
        h0 = keyhashes[i]
        k0 = ks[i]
        v0 = vs[i]
        j = i
        while true
            src = perm[j]
            perm[j] = 0
            if src == i
                keyhashes[j] = h0
                ks[j] = k0
                vs[j] = v0
                break
            end
            keyhashes[j] = keyhashes[src]
            ks[j] = ks[src]
            vs[j] = vs[src]
            j = src
        end
    end
    # combine duplicates: walk tie runs, dedupe pairwise within each run,
    # compacting output in place. Runs are practically always length 1.
    out = 0
    i = 1
    @inbounds while i <= n
        h = keyhashes[i]
        jend = i + 1
        while jend <= n && keyhashes[jend] == h
            jend += 1
        end
        if jend - i == 1
            v = vs[i]
            if !dropzeros || !_iszero(v)
                out += 1
                keyhashes[out] = h
                ks[out] = ks[i]
                vs[out] = v
            end
        else
            consumed = falses(jend - i)
            for ii in i:(jend - 1)
                consumed[ii - i + 1] && continue
                k = ks[ii]
                v = vs[ii]
                for jj in (ii + 1):(jend - 1)
                    consumed[jj - i + 1] && continue
                    kj = ks[jj]
                    (kj === k || _vecdict_isequal(kj, k)) || continue
                    v = combine(v, vs[jj])
                    consumed[jj - i + 1] = true
                end
                if !dropzeros || !_iszero(v)
                    out += 1
                    keyhashes[out] = h
                    ks[out] = k
                    vs[out] = v
                end
            end
        end
        i = jend
    end
    resize!(keyhashes, out)
    resize!(ks, out)
    resize!(vs, out)
    return VecDict{K, V}(keyhashes, ks, vs)
end


"""
    $(TYPEDSIGNATURES)

Add `val` to the value at `key`, inserting if absent. `zref` counts entries whose
value is or becomes zero. Insertion is `O(n)` — appropriate only for small dicts.
"""
function _accumulate!(h::VecDict{K}, key::K, val, zref::Base.RefValue{Int}) where {K}
    kh = hash(key)::UInt
    idx, found = _vecdict_search_hashed(h, key, kh)
    if found
        v2 = @inbounds h.vals[idx] + val
        @inbounds h.vals[idx] = v2
        _iszero(v2) && (zref[] += 1)
    else
        _iszero(val) && (zref[] += 1)
        insert!(h.keyhashes, idx, kh)
        insert!(h.keys, idx, key)
        insert!(h.vals, idx, val)
    end
    return h
end
