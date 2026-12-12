"""
    $(TYPEDSIGNATURES)

Key equality inside `VecDict` lookups. Defined as a function so the method can be
overloaded for `BasicSymbolic` keys after `isequal_bsimpl` is available (the data
structure is included before the ADT to break the type circularity). The fallback is
plain `isequal`.
"""
@inline _vecdict_isequal(a, b) = isequal(a, b)

###
### VecDict: flat sorted-vector dictionary for `AddMul` storage.
###
### Keys are `BasicSymbolic{T}` terms sorted by ascending `hash(key)` (the cached
### metadata-free structural hash), with ties broken by object identity. Lookup is
### binary search. Small instances (at most `VECDICT_LINEAR_SCAN_MAX` entries) use
### a linear scan instead since the keys' hashes are monotonic anyway and the scan
### avoids binary search branch misprediction. Mutation is insertion-sort style
### shifting, so insertion is only cheap near the end. Large mutation-heavy
### workloads (built entry-by-entry, like `add_worker` over many terms) are
### therefore never stored directly in a `VecDict`; the workers accumulate in a
### flat unsorted buffer or a `Dict` and sort once at the end.
###

"""
    $(TYPEDEF)

Maximum number of entries for which `VecDict` lookups use a linear scan over the
hash array instead of binary search. Linear scan of up to 8 `UInt`s is cheaper than
binary search in practice and the hashes fit in a couple of cache lines.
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

The sort order is `hash(k)` ascending with ties grouped together (disambiguated at
lookup time by `isequal`). Iteration order is therefore deterministic but has no
mathematical meaning; it exists to make lookups `O(log n)` and merges of two sorted
dicts linear-time. Per-key insertion/deletion is `O(n)` from vector shifting — bulk
construction and sorted merges are the intended fast paths.

!!! note
    Key equality inside all lookups, merges and bulk construction goes through
    [`_vecdict_isequal`](@ref), which for `BasicSymbolic` keys is
    `isequal_bsimpl(a, b, false)` — the *non-full* comparison. Correspondingly,
    `BasicSymbolic` keys are NEVER stored or sorted using the full
    (metadata-including) hash: `keyhashes` always holds the metadata-free
    structural hash. A `VecDict` therefore cannot distinguish keys that differ
    only in metadata, and it is incorrect to use one in a context where such a
    distinction matters.
"""
struct VecDict{K, V} <: AbstractDict{K, V}
    keyhashes::Vector{UInt}
    keys::Vector{K}
    vals::Vector{V}
end

# inner constructor of the fully-parametrized type: hits the struct constructor
# directly. small initial capacity: most AC dicts in practice have a handful of
# entries, and growing an empty vector costs a geometric sequence of reallocations
function VecDict{K, V}() where {K, V}
    return VecDict{K, V}(sizehint!(UInt[], 4), sizehint!(K[], 4), sizehint!(V[], 4))
end
# convenience one-parameter form: defaults `V` to `Number` (the AC use case)
VecDict{K}() where {K} = VecDict{K, Number}()

"""
    $(TYPEDSIGNATURES)

Construct a `VecDict` from parallel key/value vectors, sorting them by key hash.
The input vectors are not copied; they must be freshly allocated.
"""
function (::Type{VecDict{K, V}})(keys::Vector{K}, vals::Vector{V}) where {K, V}
    length(keys) == length(vals) ||
        throw(ArgumentError("Keys and values must have the same length."))
    n = length(keys)
    keyhashes = Vector{UInt}(undef, n)
    @inbounds for i in 1:n
        keyhashes[i] = hash(keys[i])
    end
    perm = sortperm(keyhashes; alg = Base.DEFAULT_UNSTABLE)
    permute!(keyhashes, perm)
    permute!(keys, perm)
    permute!(vals, perm)
    return VecDict{K, V}(keyhashes, keys, vals)
end
VecDict{K}(keys::Vector{K}, vals::Vector{Number}) where {K} = VecDict{K, Number}(keys, vals)

# constructing from pairs: `V` is taken from the constructed type; values convert.
function (::Type{VecDict{K, V}})(p::Pair) where {K, V}
    k, v = p
    return VecDict{K, V}(UInt[hash(k)], K[k], V[v])
end

function (::Type{VecDict{K, V}})(p1::Pair, ps::Pair...) where {K, V}
    return VecDict{K, V}((p1, ps...))
end
# one-parameter convenience form: defaults `V` to `Number`
VecDict{K}(p::Pair, ps::Pair...) where {K} = VecDict{K, Number}(p, ps...)

"""
    $(TYPEDSIGNATURES)

Construct a `VecDict` of key type `K` from key-value pairs.
"""
function VecDict{K}(kvpairs) where {K}
    ks = K[]
    vs = Number[]
    for (k, v) in kvpairs
        push!(ks, k)
        push!(vs, v)
    end
    if length(ks) <= 1
        keyhashes = Vector{UInt}(undef, length(ks))
        @inbounds for i in eachindex(ks)
            keyhashes[i] = hash(ks[i])
        end
        return VecDict{K, Number}(keyhashes, ks, vs)
    end
    return VecDict{K, Number}(ks, vs)
end
# fully-parametrized form of the pairs constructor: values convert to `V`
function (::Type{VecDict{K, V}})(kvpairs) where {K, V}
    ks = K[]
    vs = V[]
    for (k, v) in kvpairs
        push!(ks, k)
        push!(vs, convert(V, v)::V)
    end
    if length(ks) <= 1
        keyhashes = Vector{UInt}(undef, length(ks))
        @inbounds for i in eachindex(ks)
            keyhashes[i] = hash(ks[i])
        end
        return VecDict{K, V}(keyhashes, ks, vs)
    end
    return VecDict{K, V}(ks, vs)
end

Base.IteratorSize(::Type{<:VecDict}) = Base.HasLength()
Base.length(d::VecDict) = length(d.keys)
Base.isempty(d::VecDict) = isempty(d.keys)

@inline function Base.iterate(d::VecDict, i::Int = 1)
    i > length(d.keys) && return nothing
    return (@inbounds(d.keys[i] => d.vals[i]), i + 1)
end

Base.keys(d::VecDict) = d.keys
Base.values(d::VecDict) = d.vals

function Base.copy(d::VecDict{K, V}) where {K, V}
    VecDict{K, V}(copy(d.keyhashes), copy(d.keys), copy(d.vals))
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

Find key `k` in the sorted vectors of `d`. Returns `(idx, found)`: if `found`, `idx`
is the index of `k`; otherwise `idx` is the insertion point that keeps the arrays
sorted (the index at which `k` should be inserted).
"""
@inline function _vecdict_search(d::VecDict{K}, k::K) where {K}
    return _vecdict_search_hashed(d, k, hash(k)::UInt)
end

function Base.haskey(d::VecDict{K}, k::K) where {K}
    _vecdict_search(d, k)[2]
end

function Base.getindex(d::VecDict{K}, k::K) where {K}
    idx, found = _vecdict_search(d, k)
    found || throw(KeyError(k))
    return @inbounds d.vals[idx]
end

function Base.get(d::VecDict{K}, k::K, default) where {K}
    idx, found = _vecdict_search(d, k)
    return found ? @inbounds(d.vals[idx]) : default
end

function Base.setindex!(d::VecDict{K, V}, v, k::K) where {K, V}
    v = convert(V, v)::V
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
@inline function _vecdict_search_hashed(d::VecDict{K}, k::K, h::UInt) where {K}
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

function Base.delete!(d::VecDict{K}, k::K) where {K}
    idx, found = _vecdict_search(d, k)
    if found
        deleteat!(d.keyhashes, idx)
        deleteat!(d.keys, idx)
        deleteat!(d.vals, idx)
    end
    return d
end

# Like `Base.filter!` but the predicate is called as `f(key, value)` — avoids
# materializing a `Pair` per entry, which is pure allocation churn in tight loops
# (the cancellation filter in `mul_worker`).
function _vecdict_filter!(f, d::VecDict)
    n = length(d.keys)
    # two-pass compaction without auxiliary storage: entries are only moved when
    # a drop was seen, so the common no-drop case touches memory once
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


# Compare two sorted VecDicts pairwise in linear time. Tie runs (equal hashes)
# are compared as multisets since insertion order within a run can differ between
# two otherwise-equal dicts. Runs are practically always length 1. `keyeq(a, b)`
# is the key equality predicate, `valeq(a, b)` the value equality predicate.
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
            matched = fill(false, e1 - i)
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
        (@inbounds(d2.vals[idx]) == v1)::Bool || return false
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

Merge two sorted `VecDict`s `A` and `B` into a freshly-allocated result using paired
linear iteration. `combine(vA, vB)` computes the value for keys present in both;
`combineright(vB)` transforms values of keys present only in `B` (defaults to
identity). Keys whose combined value `iszero` are dropped when `dropzeros` is true.
`op` selects addition- or multiplication-flavored behavior purely for dispatch
clarity; it does not change the merge itself.
"""
function merge_vecdicts(A::VecDict{K, V}, B::VecDict{K, V};
                          combine = +, combineright = identity, dropzeros = false) where {K, V}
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
            # equal hashes: merge the two tie runs pairwise. Runs are practically
            # always length 1 (the common case is handled without allocation);
            # equal keys combine, unmatched keys pass through. `isequal` keys in
            # the same dict cannot occur in canonical input, so cross-matching
            # ambiguity does not arise in practice.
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
                    if !dropzeros || !_iszero(v)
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
            bmatched = fill(false, jend - jstart)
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
                    if !dropzeros || !_iszero(v)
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

Construct a `VecDict` from parallel key/value vectors which may contain
duplicate keys, sorting by key hash and combining duplicates with `combine`.
Entries whose combined value `iszero` are dropped when `dropzeros` is true.
This is the core bulk-construction fast path: sorting `n` entries is
`O(n log n)` and the combine pass is linear, so no per-entry hash-table probing
is needed beyond the single hash computed per key. Input vectors are permuted
in place and captured, not copied.
"""
# In-place permutation: `v` becomes `v[perm]` (`new[i] == old[perm[i]]`), rotating
# cycles without allocating. `perm` is zeroed in the process. Verified against
# `v[perm]` for random permutations.
function _permute_inplace!(v::Vector, perm::Vector{Int})
    @inbounds for i in eachindex(perm)
        perm[i] == 0 && continue
        tmp = v[i]
        j = i
        while true
            src = perm[j]
            perm[j] = 0
            if src == i
                v[j] = tmp
                break
            end
            v[j] = v[src]
            j = src
        end
    end
    return v
end

function VecDict_combine(ks::Vector{K}, vs::Vector{V}, keyhashes_buf::Vector{UInt}, perm_buf::Vector{Int}; combine = +, dropzeros = false) where {K, V}
    n = length(ks)
    if n == 0
        return VecDict{K, V}(UInt[], K[], V[])
    end
    # Hash each key once into the scratch buffers, sort the permutation by hash,
    # then apply it in place to all three arrays. The input vectors are permuted
    # in place and captured in the result — with task-local buffer vectors this
    # means the buffers' capacity is genuinely reused (they are replaced only when
    # the result keeps them, exactly like the small-path dict protocol).
    resize!(keyhashes_buf, n)
    resize!(perm_buf, n)
    keyhashes = keyhashes_buf
    perm = perm_buf
    @inbounds for i in 1:n
        keyhashes[i] = hash(ks[i])::UInt
    end
    # NOTE: `sort!(perm, by = i -> keyhashes[i])` looks equivalent but is ~60x
    # slower at n ≈ 100 — the `by` key is re-evaluated per comparison through a
    # closure with a bounds-checked array lookup. `sortperm!` on the raw `UInt`
    # vector hits Julia's fast integer sort.
    sortperm!(perm, keyhashes; alg = Base.DEFAULT_UNSTABLE, initialized = false)
    # apply the permutation to all three arrays in a single cycle-following pass,
    # so `perm` is read once and no copies of it are needed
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
    # Combine duplicates. Duplicates are entries sharing a hash tie that compare
    # `isequal`. Walk tie runs; within a run dedupe pairwise (runs are practically
    # always length 1 for AC input, longer only when the same key is contributed
    # repeatedly). The write pointer compacts the output in place.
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
            consumed = fill(false, jend - i)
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

# Convenience wrapper allocating its own scratch (used outside the worker buffers).
function VecDict_combine(ks::Vector{K}, vs::Vector{V}; combine = +, dropzeros = false) where {K, V}
    n = length(ks)
    return VecDict_combine(ks, vs, Vector{UInt}(undef, n), Vector{Int}(undef, n); combine, dropzeros)
end


"""
    $(TYPEDSIGNATURES)

Convert a `Dict` into a sorted [`VecDict`](@ref) in one pass: entries are copied
into fresh vectors, hashes computed once per key, sorted once. Keys of a `Dict` are
already unique so no deduplication pass is needed; entries whose value `iszero` are
dropped when `dropzeros` is true (zero values arise from cancellation during
accumulation). The output arrays are exactly what the result dict needs, so the
conversion costs one iteration plus one sort.
"""
function VecDict_from_dict(::Type{K}, d::Dict{K, V}; dropzeros = false) where {K, V}
    n = length(d)
    n == 0 && return VecDict{K, V}()
    # Collect the keys, hash them once with `map`, then sort a permutation of the
    # hash vector and gather. `sort!(ks, by = hash)` is cleaner but evaluates
    # `hash` — which for `BasicSymbolic` keys is the whole cached-hash dispatch
    # chain — once per comparison, and costs ~5x more than the extra pass at
    # 100k-entry scale.
    pairs = collect(d)
    ks_unsorted = map(first, pairs)
    keyhashes_unsorted = map(hash, ks_unsorted)
    perm = sortperm(keyhashes_unsorted; alg = Base.DEFAULT_UNSTABLE)
    keyhashes = keyhashes_unsorted[perm]
    ks = ks_unsorted[perm]
    vs = map(last, pairs)[perm]
    result = VecDict{K, V}(keyhashes, ks, vs)
    dropzeros && _vecdict_filter!((k, v) -> !_iszero(v), result)
    return result
end

"""
    $(TYPEDSIGNATURES)

Copy the entries of `src` into `dst`, preserving sorted order when `dst` is empty.
`dst` must be empty; this is a bulk-load fast path mirroring `_dict_copy_into!`.
"""
function _vecdict_copy_into!(dst::VecDict{K}, src::VecDict{K}) where {K}
    isempty(dst) || throw(ArgumentError("Destination must be empty."))
    append!(dst.keyhashes, src.keyhashes)
    append!(dst.keys, src.keys)
    append!(dst.vals, src.vals)
    return dst
end

"""
    $(TYPEDSIGNATURES)

Add `val` to the value stored at `key` in `h`, inserting `val` if absent. `zref`, when
given, counts entries whose value is or becomes zero. Mutation of a `VecDict` is
O(n) due to insertion shifting; this is only appropriate for small dicts.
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
