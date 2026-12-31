*(a::BasicSymbolic) = a

@noinline function throw_expected_matrix(x)
    throw(ArgumentError(LazyString("Expected matrix in multiplication, got argument of shape ", x, ".")))
end
@noinline function throw_expected_matvec(x)
    throw(ArgumentError(LazyString("Expected matrix or vector in multiplication, got argument of shape ", x, ".")))
end
@noinline function throw_incompatible_shapes(x, y)
    throw(ArgumentError(LazyString("Encountered incompatible shapes ", x, " and ", y, " when multiplying.")))
end

"""
    is_array_shape(shape)

Return `true` when a symbolic shape represents an array rather than a scalar.
`Unknown` is considered an array shape because its rank may be nonzero; an empty
`ShapeVecT` is the scalar shape.
"""
is_array_shape(sh::ShapeT) = sh isa Unknown || _ndims_from_shape(sh) > 0
function _multiplied_shape(shapes)
    first_arr = findfirst(is_array_shape, shapes)
    first_arr === nothing && return ShapeVecT(), first_arr, nothing
    last_arr::Int = findlast(is_array_shape, shapes)
    first_arr == last_arr && return shapes[first_arr], first_arr, last_arr

    sh1::ShapeT = shapes[first_arr]
    shend::ShapeT = shapes[last_arr]
    ndims_1 = _ndims_from_shape(sh1)
    ndims_end = _ndims_from_shape(shend)
    # Vector * transpose(Vector) works
    ndims_1 == -1 || ndims_1 == 2 || ndims_1 == 1 || throw_expected_matrix(sh1)
    ndims_end <= 2 || throw_expected_matvec(shend)
    if ndims_end == 1
        # NOTE: This lies because the shape of a matvec mul isn't solely determined by the
        # shapes of inputs. If the first array is an adjoint or transpose, the result
        # is a scalar.
        result = sh1 isa Unknown ? Unknown(1) : ShapeVecT((sh1[1],))
    elseif sh1 isa Unknown || shend isa Unknown
        result = Unknown(ndims_end)
    else
        result = ShapeVecT((first(sh1), last(shend)))
    end
    cur_shape = sh1
    is_matmatmul = ndims_1 != 1
    for i in (first_arr + 1):last_arr
        sh = shapes[i]
        ndims_sh = _ndims_from_shape(sh)
        is_array_shape(sh) || continue
        ndims_sh <= 2 || throw_expected_matvec(shend)
        if is_matmatmul
            if cur_shape isa ShapeVecT && sh isa ShapeVecT
                if length(last(cur_shape)) != length(first(sh))
                    throw_incompatible_shapes(cur_shape, sh)
                end
            end
        else
            ndims_sh == 2 || throw_incompatible_shapes(cur_shape, sh)
            if cur_shape isa ShapeVecT && sh isa ShapeVecT
                length(first(sh)) == 1 || throw_incompatible_shapes(cur_shape, sh)
            end
        end
        is_matmatmul = ndims_sh != 1
        cur_shape = sh
    end

    return result, first_arr, last_arr
end

function promote_shape(::typeof(*), shs::ShapeT...)
    return _multiplied_shape(shs)[1]
end

const AdjointOrTranspose = Union{LinearAlgebra.Adjoint, LinearAlgebra.Transpose}

function _check_adjoint_or_transpose(terms, result::ShapeT, first_arr::Union{Int, Nothing}, last_arr::Union{Int, Nothing})
    @nospecialize first_arr result last_arr
    first_arr === nothing && return result
    last_arr = last_arr::Int
    first_arr == last_arr && return result
    farr = terms[first_arr]
    ndlarr = ndims(terms[last_arr])
    if result isa ShapeVecT && length(result) <= 2 && all(isone ∘ length, result) && (farr isa AdjointOrTranspose || iscall(farr) && (operation(farr) === adjoint || operation(farr) === transpose)) && ndlarr < 2
        return ShapeVecT()
    end
    return result
end

function _multiplied_terms_shape(terms::Tuple)
    result, first_arr, last_arr = _multiplied_shape(map(shape ∘ unwrap, terms))
    return _check_adjoint_or_transpose(terms, result, first_arr, last_arr)
end

function _multiplied_terms_shape(terms)
    shapes = SmallV{ShapeT}()
    sizehint!(shapes, length(terms))
    for t in terms
        push!(shapes, shape(t))
    end
    result, first_arr, last_arr = _multiplied_shape(shapes)
    return _check_adjoint_or_transpose(terms, result, first_arr, last_arr)
end

function _split_arrterm_scalar_coeff(::Type{T}, ex::BasicSymbolic{T}) where {T}
    sh = shape(ex)
    is_array_shape(sh) || return ex, one_of_vartype(T)
    return @match ex begin
        BSImpl.Term(; f, args, type) && if f === (*) && !is_array_shape(shape(first(args))) end => begin
            if length(args) == 2
                return args[1], args[2]
            end
            rest = ArgsT{T}()
            sizehint!(rest, length(args) - 1)
            coeff, restargs = Iterators.peel(args)
            for arg in restargs
                push!(rest, arg)
            end
            return coeff, Term{T}(f, rest; type, shape = sh)
        end
        BSImpl.ArrayOp(; output_idx, expr, reduce, term, ranges, shape, type) => begin
            coeff, rest = @match expr begin
                BSImpl.Term(; f, args, type, shape) && if f === (*) end => begin
                    if query(isequal(idxs_for_arrayop(T)), args[1])
                        one_of_vartype(T), expr
                    elseif length(args) == 2
                        args[1], args[2]
                    else
                        newargs = ArgsT{T}()
                        _coeff, rest = Iterators.peel(args)
                        append!(newargs, rest)
                        _coeff, BSImpl.Term{T}(*, newargs; type, shape)
                    end
                end
                _ => (one_of_vartype(T), expr)
            end
            if term === nothing
                termrest = nothing
            else
                termcoeff, termrest = _split_arrterm_scalar_coeff(T, term)
                @assert isequal(termcoeff, coeff)
            end
            return coeff, BSImpl.ArrayOp{T}(output_idx, rest, reduce, termrest, ranges; shape, type)
        end
        _ => (one_of_vartype(T), ex)
    end
end
_split_arrterm_scalar_coeff(::Type{T}, ex) where {T} = one_of_vartype(T), Const{T}(ex)

_is_whole_product_power(k, v) = ismul(k) && v isa Real && v > 0 && safe_isinteger(v)
_has_whole_product_power(dict) = any(kv -> _is_whole_product_power(kv[1], kv[2]), dict)

function _flatten_product_powers!(coeff::Ref{PolyCoeffT}, dict::ACDict{T}) where {T}
    _has_whole_product_power(dict) || return dict
    return _flatten_product_powers!(coeff, dict, ACDict{T}())
end

function _flatten_product_powers!(coeff::Ref{PolyCoeffT}, dict::ACDict{T}, result::ACDict{T}) where {T}
    zref = Ref(0)
    for (k, v) in dict
        if _is_whole_product_power(k, v)
            @match k begin
                BSImpl.AddMul(; coeff = inner, dict = factors) => begin
                    n = Int(v)
                    coeff[] = _exact_coeff_mul(coeff[], _exact_coeff_pow(inner, n))
                    for (factor, exponent) in factors
                        _accumulate!(result, factor, exponent * n, zref)
                    end
                end
            end
        else
            _accumulate!(result, k, v, zref)
        end
    end
    zref[] > 0 && _vecdict_filter!((k, v) -> !_iszero(v), result)
    return _flatten_product_powers!(coeff, result)
end

# Append the `(key, exp)` pairs of one factor to `keys`/`vals` (no dedup —
# `VecDict_combine` handles that). `Div` recurses with num/den sides swapped.
function _mul_accumulate_flat!(
        ::Type{T}, keys::Vector{BasicSymbolic{T}}, vals::Vector{Number},
        num_coeff::Ref{PolyCoeffT}, den_coeff::Ref{PolyCoeffT},
        dkeys::Vector{BasicSymbolic{T}}, dvals::Vector{Number}, term
    ) where {T}
    @nospecialize term
    if term isa BasicSymbolic{T}
        @match term begin
            BSImpl.Const(; val) => (num_coeff[] *= val)
            BSImpl.AddMul(; coeff, dict, variant) && if variant == AddMulVariant.MUL end => begin
                num_coeff[] *= coeff
                dk = dict.keys
                dv = dict.vals
                @inbounds for i in eachindex(dk)
                    push!(keys, dk[i])
                    push!(vals, dv[i])
                end
            end
            BSImpl.Term(; f, args) && if f === (^) && !isconst(args[1]) && isconst(args[2]) end => begin
                base, exp = args
                push!(keys, base)
                push!(vals, unwrap_const(exp))
            end
            BSImpl.Div(; num, den) => begin
                _mul_accumulate_flat!(T, keys, vals, num_coeff, den_coeff, dkeys, dvals, num)
                _mul_accumulate_flat!(T, dkeys, dvals, den_coeff, num_coeff, keys, vals, den)
            end
            x => begin
                push!(keys, x)
                push!(vals, 1)
            end
        end
    elseif term isa BasicSymbolic{SymReal} || term isa BasicSymbolic{SafeReal} || term isa BasicSymbolic{TreeReal}
        error(LazyString("Cannot operate on symbolics with different vartypes. Found `", T, "` and `", vartype(term), "`."))
    elseif term isa AbstractIrrational
        base = BSImpl.Term{T}(identity, ArgsT{T}((Const{T}(term),)); type = Real, shape = ShapeVecT())
        push!(keys, base)
        push!(vals, 1)
    else
        num_coeff[] *= term
    end
    return nothing
end

# Classify one factor for the small-input path: MUL children contribute their
# whole dict to `muls` as a merge operand, everything else a `(key, exp)` pair in
# `singles`. `Div` recurses with num/den sides swapped.
function _mul_classify!(
        ::Type{T}, muls::Vector{ACDict{T}}, singles::Vector{Tuple{BasicSymbolic{T}, Number}},
        denmuls::Vector{ACDict{T}}, densingles::Vector{Tuple{BasicSymbolic{T}, Number}},
        num_coeff::Ref{PolyCoeffT}, den_coeff::Ref{PolyCoeffT}, term
    ) where {T}
    @nospecialize term
    if term isa BasicSymbolic{T}
        @match term begin
            BSImpl.Const(; val) => (num_coeff[] *= val)
            BSImpl.AddMul(; coeff, dict, variant) && if variant == AddMulVariant.MUL end => begin
                num_coeff[] *= coeff
                push!(muls, dict)
            end
            BSImpl.Term(; f, args) && if f === (^) && !isconst(args[1]) && isconst(args[2]) end => begin
                base, exp = args
                push!(singles, (base, unwrap_const(exp)))
            end
            BSImpl.Div(; num, den) => begin
                _mul_classify!(T, muls, singles, denmuls, densingles, num_coeff, den_coeff, num)
                _mul_classify!(T, denmuls, densingles, muls, singles, den_coeff, num_coeff, den)
            end
            x => begin
                push!(singles, (x, 1))
            end
        end
    elseif term isa BasicSymbolic{SymReal} || term isa BasicSymbolic{SafeReal} || term isa BasicSymbolic{TreeReal}
        error(LazyString("Cannot operate on symbolics with different vartypes. Found `", T, "` and `", vartype(term), "`."))
    elseif term isa AbstractIrrational
        base = BSImpl.Term{T}(identity, ArgsT{T}((Const{T}(term),)); type = Real, shape = ShapeVecT())
        push!(singles, (base, 1))
    else
        num_coeff[] *= term
    end
    return nothing
end

# Merge the classified `muls` operands and insert `singles` into one result dict.
# `buf` is used as the result only when `muls` is empty, since merges produce
# fresh objects — the caller's ownership-transfer protocol depends on this.
function _mul_combine_small(::Type{T}, buf::ACDict{T}, muls::Vector{ACDict{T}}, singles::Vector{Tuple{BasicSymbolic{T}, Number}}) where {T}
    acc = nothing
    nmuls = length(muls)
    for idx in 1:nmuls
        md = muls[idx]
        if acc === nothing
            # merging never mutates its operands, so the first operand is only
            # copied when it is the final accumulation target — further merges
            # replace it wholesale, and singles insertion/cancellation mutate
            acc = nmuls == 1 ? copy(md) : md
        else
            acc = merge_vecdicts(acc, md; dropzeros = true)
        end
    end
    result = acc === nothing ? buf : acc::ACDict{T}
    zref = Ref(0)
    for (k, v) in singles
        _accumulate!(result, k, v, zref)
    end
    zref[] > 0 && _vecdict_filter!((k, v) -> !_iszero(v), result)
    return result
end

function _mul_worker!(
        ::Type{T}, num_coeff, den_coeff, num_dict, den_dict, term,
        zref::Base.RefValue{Int} = Ref(0)
    ) where {T}
    @nospecialize term
    if term isa BasicSymbolic{T}
        @match term begin
            BSImpl.Const(; val) => (num_coeff[] *= val)
            BSImpl.AddMul(; coeff, dict, variant) && if variant == AddMulVariant.MUL end => begin
                num_coeff[] *= coeff
                for (k, v) in dict
                    _accumulate!(num_dict, k, v, zref)
                end
            end
            BSImpl.Term(; f, args) && if f === (^) && !isconst(args[1]) && isconst(args[2]) end => begin
                base, exp = args
                _accumulate!(num_dict, base, unwrap_const(exp), zref)
            end
            BSImpl.Div(; num, den) => begin
                _mul_worker!(T, num_coeff, den_coeff, num_dict, den_dict, num, zref)
                _mul_worker!(T, den_coeff, num_coeff, den_dict, num_dict, den, zref)
            end
            x => begin
                _accumulate!(num_dict, x, 1, zref)
            end
        end
    elseif term isa BasicSymbolic{SymReal} || term isa BasicSymbolic{SafeReal} || term isa BasicSymbolic{TreeReal}
        error(LazyString("Cannot operate on symbolics with different vartypes. Found `", T, "` and `", vartype(term), "`."))
    elseif term isa AbstractIrrational
        base = BSImpl.Term{T}(identity, ArgsT{T}((Const{T}(term),)); type = Real, shape = ShapeVecT())
        _accumulate!(num_dict, base, 1, zref)
    else
        num_coeff[] *= term
    end
    return nothing
end

mutable struct MulWorkerBuffer{T}
    num_dict::ACDict{T}
    den_dict::ACDict{T}
    # flat accumulation buffers for large inputs — see `AddWorkerBuffer`; captured
    # by results through `VecDict_combine` and replaced when that happens
    nflatkeys::Vector{BasicSymbolic{T}}
    nflatvals::Vector{Number}
    nkeyhashes::Vector{UInt}
    nperm::Vector{Int}
    dflatkeys::Vector{BasicSymbolic{T}}
    dflatvals::Vector{Number}
    dkeyhashes::Vector{UInt}
    dperm::Vector{Int}
    const num_coeff::Base.RefValue{PolyCoeffT}
    const den_coeff::Base.RefValue{PolyCoeffT}
    busy::Bool
end

function MulWorkerBuffer{T}() where {T}
    return MulWorkerBuffer{T}(
        ACDict{T}(), ACDict{T}(),
        BasicSymbolic{T}[], Number[], UInt[], Int[],
        BasicSymbolic{T}[], Number[], UInt[], Int[],
        Ref{PolyCoeffT}(1), Ref{PolyCoeffT}(1), false
    )
end

function Base.empty!(mwb::MulWorkerBuffer{T}) where {T}
    empty!(mwb.num_dict)
    empty!(mwb.den_dict)
    empty!(mwb.nflatkeys)
    empty!(mwb.nflatvals)
    empty!(mwb.nkeyhashes)
    empty!(mwb.nperm)
    empty!(mwb.dflatkeys)
    empty!(mwb.dflatvals)
    empty!(mwb.dkeyhashes)
    empty!(mwb.dperm)
    mwb.num_coeff[] = 1
    mwb.den_coeff[] = 1
    return mwb
end

const SYMREAL_MULBUFFER = TaskLocalValue{MulWorkerBuffer{SymReal}}(MulWorkerBuffer{SymReal})
const SAFEREAL_MULBUFFER = TaskLocalValue{MulWorkerBuffer{SafeReal}}(MulWorkerBuffer{SafeReal})

# Large-input accumulation: collect `(key, exp)` pairs into the flat buffers and
# combine them once at the end. The result dicts capture the buffer vectors (see
# `VecDict_combine`), so the buffers are replaced when that happens.
function _mul_flat_terms(::Type{T}, mwb::MulWorkerBuffer{T}, terms, type::TypeT) where {T}
    nfk = mwb.nflatkeys
    nfv = mwb.nflatvals
    dfk = mwb.dflatkeys
    dfv = mwb.dflatvals
    num_coeff = mwb.num_coeff
    den_coeff = mwb.den_coeff
    arrterms = BasicSymbolic{T}[]
    type = type::TypeT
    for term in terms
        term = unwrap(term)
        if _is_array_of_symbolics(term)
            term = Const{T}(term)
        end
        type = promote_symtype(*, type, symtype(term))::TypeT
        if is_array_shape(shape(term))
            coeff, arrterm = _split_arrterm_scalar_coeff(T, term)
            _mul_accumulate_flat!(T, nfk, nfv, num_coeff, den_coeff, dfk, dfv, coeff)
            if iscall(arrterm) && operation(arrterm) === (*)
                append!(arrterms, arguments(arrterm))
            else
                push!(arrterms, arrterm)
            end
        else
            _mul_accumulate_flat!(T, nfk, nfv, num_coeff, den_coeff, dfk, dfv, term)
        end
    end
    num_dict = isempty(nfk) ? ACDict{T}() : VecDict_combine(nfk, nfv, mwb.nkeyhashes, mwb.nperm; dropzeros = true)::ACDict{T}
    den_dict = isempty(dfk) ? ACDict{T}() : VecDict_combine(dfk, dfv, mwb.dkeyhashes, mwb.dperm; dropzeros = true)::ACDict{T}
    return num_dict, den_dict, type, arrterms
end

# Small-input accumulation. Insertion directly into the buffer dicts is cheapest
# when no term contributes a whole dict (no MUL children with > 2 entries, no
# divisions); otherwise classify into merge operands and single entries — sorted
# merging is linear while per-entry insertion is quadratic in the number of entries.
function _mul_small_terms(::Type{T}, mwb::MulWorkerBuffer{T}, terms, type::TypeT) where {T}
    num_dict = mwb.num_dict
    den_dict = mwb.den_dict
    num_coeff = mwb.num_coeff
    den_coeff = mwb.den_coeff
    arrterms = BasicSymbolic{T}[]
    needs_merge = false
    for term in terms
        term = unwrap(term)
        if term isa BasicSymbolic{T}
            if (MData.isa_variant(term, BSImpl.AddMul{T}) && term.variant === AddMulVariant.MUL && length(term.dict) > 2) ||
                    MData.isa_variant(term, BSImpl.Div{T})
                needs_merge = true
                break
            end
        end
    end
    if !needs_merge
        # zero exponents arise when the same key accumulates to zero within one
        # side (e.g. x^2 * x^-2 with true negative-exponent ^ terms); zref tracks
        # them so they can be dropped — the num/den cancellation scan only zeros
        # entries across sides and its filtering is gated on `anycancelled`.
        zref = Ref(0)
        for term in terms
            term = unwrap(term)
            if _is_array_of_symbolics(term)
                term = Const{T}(term)
            end
            type = promote_symtype(*, type, symtype(term))::TypeT
            if is_array_shape(shape(term))
                coeff, arrterm = _split_arrterm_scalar_coeff(T, term)
                _mul_worker!(T, num_coeff, den_coeff, num_dict, den_dict, coeff, zref)
                if iscall(arrterm) && operation(arrterm) === (*)
                    append!(arrterms, arguments(arrterm))
                else
                    push!(arrterms, arrterm)
                end
                continue
            end
            _mul_worker!(T, num_coeff, den_coeff, num_dict, den_dict, term, zref)
        end
        if zref[] > 0
            _vecdict_filter!((k, v) -> !_iszero(v), num_dict)
            _vecdict_filter!((k, v) -> !_iszero(v), den_dict)
        end
    else
        nummuls = ACDict{T}[]
        denmuls = ACDict{T}[]
        numsingles = Tuple{BasicSymbolic{T}, Number}[]
        densingles = Tuple{BasicSymbolic{T}, Number}[]
        for term in terms
            term = unwrap(term)
            if _is_array_of_symbolics(term)
                term = Const{T}(term)
            end
            type = promote_symtype(*, type, symtype(term))::TypeT
            if is_array_shape(shape(term))
                coeff, arrterm = _split_arrterm_scalar_coeff(T, term)
                _mul_classify!(T, nummuls, numsingles, denmuls, densingles, num_coeff, den_coeff, coeff)
                if iscall(arrterm) && operation(arrterm) === (*)
                    append!(arrterms, arguments(arrterm))
                else
                    push!(arrterms, arrterm)
                end
                continue
            end
            _mul_classify!(T, nummuls, numsingles, denmuls, densingles, num_coeff, den_coeff, term)
        end
        num_dict = _mul_combine_small(T, num_dict, nummuls, numsingles)
        den_dict = _mul_combine_small(T, den_dict, denmuls, densingles)
    end
    return num_dict, den_dict, type, arrterms
end

function (mwb::MulWorkerBuffer{T})(terms) where {T}
    if terms isa ArgsT{T}
        @union_split_smallvec terms begin
            for x in terms
                _is_array_of_symbolics(x) && continue
                _numeric_or_arrnumeric_symtype(x) && continue
                throw(MethodError(*, Tuple(symtype.(terms))))
            end
        end
    else
        for x in terms
            _is_array_of_symbolics(x) && continue
            _numeric_or_arrnumeric_symtype(x) && continue
            throw(MethodError(*, Tuple(symtype.(terms))))
        end
    end
    isempty(terms) && return one_of_vartype(T)
    length(terms) == 1 && return Const{T}(terms[1])
    empty!(mwb)
    newshape = _multiplied_terms_shape(terms)
    num_dict = mwb.num_dict
    num_coeff = mwb.num_coeff
    den_dict = mwb.den_dict
    den_coeff = mwb.den_coeff
    arrterms = BasicSymbolic{T}[]
    # tracks whether the dicts in use are the task-local buffers (ownership
    # transfer applies) or fresh merge outputs/combined dicts (does not)
    flat_dicts = false

    # We're multiplying numbers here. If we don't take the `eltype`
    # and the first element is an array, `promote_symtype` may fail
    # so we take the eltype, since `scalar * scalar` and `scalar * array`
    # both give the correct result regardless of whether the first element
    # is a scalar or array.
    type::TypeT = safe_eltype(symtype(Const{T}(first(terms))))

    use_flat = length(terms) > AC_MERGE_SMALL_INPUT_MAX
    if use_flat
        num_dict, den_dict, type, arrterms = _mul_flat_terms(T, mwb, terms, type)
        flat_dicts = true
    else
        num_dict, den_dict, type, arrterms = _mul_small_terms(T, mwb, terms, type)
        flat_dicts = false
    end
    num_dict = _flatten_product_powers!(num_coeff, num_dict)
    den_dict = _flatten_product_powers!(den_coeff, den_dict)
    # Cancel common factors between numerator and denominator. Since both dicts are
    # sorted by the same key hash this is a paired linear scan; non-shared keys are
    # skipped without probing.
    nh = num_dict.keyhashes
    dh = den_dict.keyhashes
    anycancelled = false
    if !isempty(nh) && !isempty(dh)
        nk = num_dict.keys
        nv = num_dict.vals
        dk = den_dict.keys
        dv = den_dict.vals
        i = 1
        j = 1
        @inbounds while i <= length(nh) && j <= length(dh)
            hni = nh[i]
            hdj = dh[j]
            if hni < hdj
                i += 1
            elseif hdj < hni
                j += 1
            else
                # equal hashes: scan the denominator tie run for a key equal to
                # nk[i] (runs are practically always length 1)
                matchj = 0
                jj = j
                while jj <= length(dh) && dh[jj] == hni
                    if nk[i] === dk[jj] || _vecdict_isequal(nk[i], dk[jj])
                        matchj = jj
                        break
                    end
                    jj += 1
                end
                if matchj != 0
                    numexp = nv[i]
                    denexp = dv[matchj]
                    if numexp isa Real && denexp isa Real
                        if (denexp <= numexp)::Bool
                            nv[i] = numexp - denexp
                            dv[matchj] = 0
                        else
                            nv[i] = 0
                            dv[matchj] = denexp - numexp
                        end
                        anycancelled = true
                    elseif numexp == denexp
                        nv[i] = 0
                        dv[matchj] = 0
                        anycancelled = true
                    end
                end
                # den keys in this tie run that matched nothing are passed over
                # naturally once the numerator hash moves past them; matched keys
                # are zeroed regardless
                i += 1
            end
        end
    end
    if anycancelled
        _vecdict_filter!((k, v) -> !_iszero(v), num_dict)
        _vecdict_filter!((k, v) -> !_iszero(v), den_dict)
    end

    ntrivialcoeff = _isone(num_coeff[])::Bool
    dtrivialcoeff = _isone(den_coeff[])::Bool
    ntrivialdict = isempty(num_dict)
    dtrivialdict = isempty(den_dict)
    ntrivial = ntrivialcoeff && ntrivialdict
    dtrivial = dtrivialcoeff && dtrivialdict

    if ntrivialcoeff && ntrivialdict
        num = one_of_vartype(T)
    elseif ntrivialdict
        num = Const{T}(num_coeff[])
    else
        num = Mul{T}(num_coeff[], num_dict; type = safe_eltype(type)::TypeT)::BasicSymbolic{T}
        @match num begin
            BSImpl.AddMul(; dict) && if dict === num_dict end => begin
                if flat_dicts
                    mwb.nflatkeys = BasicSymbolic{T}[]
                    mwb.nflatvals = Number[]
                    mwb.nkeyhashes = UInt[]
                elseif num_dict === mwb.num_dict
                    mwb.num_dict = ACDict{T}()
                end
            end
            _ => nothing
        end
    end
    if dtrivialcoeff && dtrivialdict
        den = one_of_vartype(T)
    elseif dtrivialdict
        den = Const{T}(den_coeff[])
    else
        den = Mul{T}(den_coeff[], den_dict; type = safe_eltype(type)::TypeT)::BasicSymbolic{T}
        @match den begin
            BSImpl.AddMul(; dict) && if dict === den_dict end => begin
                if flat_dicts
                    mwb.dflatkeys = BasicSymbolic{T}[]
                    mwb.dflatvals = Number[]
                    mwb.dkeyhashes = UInt[]
                elseif den_dict === mwb.den_dict
                    mwb.den_dict = ACDict{T}()
                end
            end
            _ => nothing
        end
    end

    if ntrivial && dtrivial
        result = one_of_vartype(T)
    elseif dtrivial
        result = num
    else
        result = Div{T}(num, den, false; type = safe_eltype(type)::TypeT)::BasicSymbolic{T}
    end

    isempty(arrterms) && return result

    scalartrivial = ntrivial && dtrivial
    new_arrterms = ArgsT{T}()
    _nontrivial_coeff = !scalartrivial
    if _nontrivial_coeff
        push!(new_arrterms, result)
    end
    cur = 2
    acc_arrterm = arrterms[1]
    acc_pow = 1
    @match acc_arrterm begin
        BSImpl.Term(; f, args) && if f === (^) && isconst(args[2]) end => begin
            acc_arrterm = args[1]
            acc_pow = unwrap_const(args[2])::Number
        end
        _ => nothing
    end
    n_arrterms = length(arrterms)
    while cur <= n_arrterms
        cur_arrterm = arrterms[cur]
        cur += 1
        @match cur_arrterm begin
            BSImpl.Term(; f, args) && if f === (^) && isequal(args[1], acc_arrterm) && isconst(args[2]) end => begin
                acc_pow += unwrap_const(args[2])
            end
            _ => begin
                if isequal(acc_arrterm, cur_arrterm)
                    acc_pow += 1
                    continue
                end
                push!(new_arrterms, _isone(acc_pow) ? acc_arrterm : (acc_arrterm^acc_pow))
                acc_arrterm = cur_arrterm
                acc_pow = 1
            end
        end
    end
    push!(new_arrterms, _isone(acc_pow) ? acc_arrterm : (acc_arrterm^acc_pow))
    if length(new_arrterms) == 1
        return new_arrterms[1]
    end
    return Term{T}(*, new_arrterms; type, shape = newshape)
end

@inline function _run_mulbuffer(buf::MulWorkerBuffer{T}, terms) where {T}
    if buf.busy
        buf = MulWorkerBuffer{T}()
    end
    buf.busy = true
    try
        return buf(terms)
    finally
        buf.busy = false
    end
end

"""
    $METHODLIST

Multiply an indexable list or tuple of terms `terms` with the given vartype. Applicable
only for symbolic expressions with numeric or array of numeric symtype.
"""
mul_worker(::Type{SymReal}, terms) = _run_mulbuffer(SYMREAL_MULBUFFER[], terms)
mul_worker(::Type{SafeReal}, terms) = _run_mulbuffer(SAFEREAL_MULBUFFER[], terms)
function mul_worker(::Type{TreeReal}, terms)
    for t in terms
        _is_array_of_symbolics(t) && continue
        _numeric_or_arrnumeric_symtype(t) && continue
        throw(MethodError(*, Tuple(symtype.(terms))))
    end
    isempty(terms) && return one_of_vartype(TreeReal)
    if isone(length(terms))
        return Const{TreeReal}(only(terms))
    end
    sh = _multiplied_terms_shape(terms)
    args = ArgsT{TreeReal}()
    sizehint!(args, length(terms))
    for t in terms
        c = Const{TreeReal}(t)
        v = unwrap_const(c)
        if v isa Integer && isone(v)
            continue
        end
        push!(args, c)
    end
    isempty(args) && return one_of_vartype(TreeReal)
    length(args) == 1 && return args[1]
    type = _promote_symtype(*, args)
    return Term{TreeReal}(*, args; type, shape = sh)
end

function *(x::T, args::Union{Number, T, AbstractArray{<:Number}, AbstractArray{T}}...) where {T <: NonTreeSym}
    length(args) == 1 && args[1] isa Number && _isone(args[1]) && return x
    return mul_worker(vartype(T), (x, args...))
end

for T in [:(PolyadicNumericOpFirstArgT{T}), Int, Float64, Bool]
    @eval function *(a::$T, b::T, bs::Union{Number, T, AbstractArray{<:Number}, AbstractArray{T}}...) where {T <: NonTreeSym}
        isempty(bs) && a isa Number && _isone(a) && return b
        return mul_worker(vartype(T), (a, b, bs...))
    end
end
