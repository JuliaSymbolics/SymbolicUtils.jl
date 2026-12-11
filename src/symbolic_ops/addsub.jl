@noinline function throw_unequal_shape_error(x, y)
    throw(ArgumentError(LazyString("Cannot add arguments of different sizes - encountered shapes ", x, " and ", y, ".")))
end

promote_shape(::typeof(+), shape::ShapeT) = shape
function promote_shape(::typeof(+), sh1::ShapeT, sh2::ShapeT, shs::ShapeT...)
    @nospecialize sh1 sh2 shs
    nd1 = _ndims_from_shape(sh1)
    nd2 = _ndims_from_shape(sh2)
    nd1 == -1 || nd2 == -1 || nd1 == nd2 || throw_unequal_shape_error(sh1, sh2)
    if sh1 isa Unknown && sh2 isa Unknown
        promote_shape(+, Unknown(max(nd1, nd2)), shs...)
    elseif sh1 isa Unknown
        promote_shape(+, sh2, shs...)
    elseif sh2 isa Unknown
        promote_shape(+, sh1, shs...)
    elseif sh1 isa ShapeVecT && sh2 isa ShapeVecT
        if isempty(sh1)
            # `isempty(sh2)` guaranteed because `nd1 == nd2`
            all(s -> s isa ShapeVecT && isempty(s), shs) && return sh1
            return promote_shape(+, sh1, shs...)
        end
        new_shape = ShapeVecT()
        sizehint!(new_shape, length(sh1))
        for (shi, shj) in zip(sh1, sh2)
            length(shi) == length(shj) || throw_unequal_shape_error(sh1, sh2)
            # resultant shape is always 1-indexed for consistency
            push!(new_shape, 1:length(shi))
        end
        promote_shape(+, new_shape, shs...)
    end
end
promote_shape(::typeof(-), args::ShapeT...) = promote_shape(+, args...)

function +(x::T, args::Union{Number, T, AbstractArray{<:Number}, AbstractArray{T}}...) where {T <: NonTreeSym}
    add_worker(vartype(T), (x, args...))
end

@noinline Base.@nospecializeinfer function promoted_symtype(op, terms)
    a, bs = Iterators.peel(terms)
    type::TypeT = symtype(a)
    for b in bs
        type = promote_symtype(op, type, symtype(b))
    end
    return type
end

"""
Maximum number of input terms for which `add_worker`/`mul_worker` accumulate their
result in a sorted `ACVecDict` directly (per-entry insertion is cheap for small
dicts since vectors stay cache-local). Above this, accumulation uses a flat
unsorted buffer with a positional index (a `Dict`), sorted once at the end —
the SymJ.jl-style fallback. Within the small path, merging an existing sorted
`AddMul` dict is a linear-time merge-sort-style paired iteration instead of
per-entry insertion.
"""
const AC_MERGE_SMALL_INPUT_MAX = 3

mutable struct AddWorkerBuffer{T}
    dict::ACDict{T}
    # flat accumulation buffers for large inputs. They are captured by the result
    # dict (`ACVecDict_combine` permutes them in place), in which case they are
    # replaced — the same ownership-transfer protocol as the small-path `dict`.
    flatkeys::Vector{BasicSymbolic{T}}
    flatvals::Vector{Number}
    keyhashes::Vector{UInt}
    perm::Vector{Int}
    busy::Bool
end

function AddWorkerBuffer{T}() where {T}
    AddWorkerBuffer{T}(ACDict{T}(), BasicSymbolic{T}[], Number[], UInt[], Int[], false)
end

function Base.empty!(awb::AddWorkerBuffer{T}) where {T}
    empty!(awb.dict)
    empty!(awb.flatkeys)
    empty!(awb.flatvals)
    empty!(awb.keyhashes)
    empty!(awb.perm)
    return awb
end

const SYMREAL_ADDBUFFER = TaskLocalValue{AddWorkerBuffer{SymReal}}(AddWorkerBuffer{SymReal})
const SAFEREAL_ADDBUFFER = TaskLocalValue{AddWorkerBuffer{SafeReal}}(AddWorkerBuffer{SafeReal})

@inline function _run_addbuffer(buf::AddWorkerBuffer{T}, terms) where {T}
    if buf.busy
        buf = AddWorkerBuffer{T}()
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

Add an indexable list or tuple of terms `terms` with the given vartype. Applicable only for
symbolic expressions with numeric or array of numeric symtype.
"""
add_worker(::Type{SymReal}, terms) = _run_addbuffer(SYMREAL_ADDBUFFER[], terms)
add_worker(::Type{SafeReal}, terms) = _run_addbuffer(SAFEREAL_ADDBUFFER[], terms)

function _added_shape(terms::Tuple)
    promote_shape(+, ntuple(shape ∘ Base.Fix1(getindex, terms), Val(length(terms)))...)
end

function _added_shape(terms)
    isempty(terms) && return Unknown(-1)
    length(terms) == 1 && return shape(first(terms))
    a, bs = Iterators.peel(terms)
    sh::ShapeT = shape(a)
    for t in bs
        sh = promote_shape(+, sh, shape(t))
    end
    return sh
end

"""
    $(TYPEDSIGNATURES)

Preprocess one summand of `add_worker` into the `(key, value)` pair it contributes
to the result dict, or `nothing` if it folds into the constant coefficient (in
which case `coeffref` is updated). Follows the same canonicalization as the main
loop: ADD children flatten, MUL children become single `Mul`-typed keys.
"""
function _add_summand(::Type{T}, term, coeffref) where {T}
    if term isa BasicSymbolic{T}
        @match term begin
            BSImpl.Const(; val) => begin
                coeffref[] = coeffref[] .+ val
                return nothing
            end
            BSImpl.AddMul(; coeff, dict, variant, shape, type, metadata) => begin
                if variant === AddMulVariant.MUL
                    return (Mul{T}(1, dict; shape, type, metadata), coeff)
                end
                _unreachable()
            end
            _ => begin
                if is_array_shape(SymbolicUtils.shape(term))
                    coeff, arrterm = _split_arrterm_scalar_coeff(T, term)
                    if isconst(coeff)
                        return (arrterm, unwrap_const(coeff))
                    end
                end
                return (term, 1)
            end
        end
    elseif term isa AbstractIrrational
        term = BSImpl.Term{T}(identity, ArgsT{T}((Const{T}(term),)); type = Real, shape = ShapeVecT())
        return (term, 1)
    else
        coeffref[] = coeffref[] .+ term
        return nothing
    end
end

# Test whether `term` is an ADD-variant `AddMul` of vartype `T` — i.e. flattenable
# into the output sum.
@inline function _is_add_variant(::Type{T}, term) where {T}
    return term isa BasicSymbolic{T} && MData.isa_variant(term, BSImpl.AddMul{T}) && term.variant === AddMulVariant.ADD
end

function (awb::AddWorkerBuffer{T})(terms) where {T}
    if !all(_numeric_or_arrnumeric_symtype, terms)
        throw(MethodError(+, Tuple(terms)))
    end
    isempty(terms) && return zero_of_vartype(T)
    if isone(length(terms))
        return Const{T}(only(terms))
    end
    empty!(awb)
    shape = _added_shape(terms)

    # Count non-trivial inputs (ADD children plus single terms); constants do not
    # affect the choice of accumulation strategy.
    nadds = 0
    nothers = 0
    for term in terms
        term = unwrap(term)
        if term isa BasicSymbolic{T}
            if _is_add_variant(T, term)
                nadds += 1
            elseif MData.isa_variant(term, BSImpl.Const)
                # folds into coefficient
            else
                nothers += 1
            end
        elseif !(term isa Number || term isa AbstractArray)
            nothers += 1
        end
    end

    if nadds + nothers <= AC_MERGE_SMALL_INPUT_MAX
        return _add_small(T, awb, terms, shape, nadds)
    else
        return _add_large(T, awb, terms, shape)
    end
end

# Small input (<= `AC_MERGE_SMALL_INPUT_MAX` non-trivial terms): merge the sorted
# dicts of ADD children pairwise with merge-sort-style iteration, insert the few
# single terms into the sorted result. The per-term loop structure mirrors the
# original worker so canonicalization behavior is identical.
function _add_small(::Type{T}, awb::AddWorkerBuffer{T}, terms, shape, nadds) where {T}
    type::TypeT = symtype(Const{T}(first(terms)))
    newcoeff = Ref{Any}(0)
    zref = Ref(0)
    result = awb.dict
    result_owned = false  # true once `result` is a fresh merge output, not the buffer
    adds_seen = 0
    for term in terms
        term = unwrap(term)
        if _is_array_of_symbolics(term)
            term = Const{T}(term)
        end
        type = promote_symtype(+, type, symtype(term))
        if term isa BasicSymbolic{T}
            @match term begin
                BSImpl.Const(; val) => (newcoeff[] = newcoeff[] .+ val)
                BSImpl.AddMul(; coeff, dict, variant, shape, type, metadata) => begin
                    @match variant begin
                        AddMulVariant.ADD => begin
                            newcoeff[] = newcoeff[] .+ coeff
                            adds_seen += 1
                            if adds_seen == 1 && nadds == 1 && !result_owned && isempty(result)
                                # single ADD in input and nothing accumulated yet:
                                # bulk-copy into buffer without probing
                                append!(result.keyhashes, dict.keyhashes)
                                append!(result.keys, dict.keys)
                                append!(result.vals, dict.vals)
                                zref[] += count(iszero, dict.vals)
                            elseif adds_seen == 1
                                # first of several ADDs: merge with the empty buffer.
                                # merging reads both inputs without mutating them,
                                # so no defensive copy of `dict` is needed
                                result = merge_acvecdicts(result, dict; dropzeros = true)
                                result_owned = true
                            else
                                result = merge_acvecdicts(result, dict; dropzeros = true)
                                result_owned = true
                            end
                        end
                        AddMulVariant.MUL => begin
                            newterm = Mul{T}(1, dict; shape, type, metadata)
                            _accumulate!(result, newterm, coeff, zref)
                        end
                    end
                end
                _ => begin
                    if is_array_shape(SymbolicUtils.shape(term))
                        coeff, arrterm = _split_arrterm_scalar_coeff(T, term)
                        if isconst(coeff)
                            _accumulate!(result, arrterm, unwrap_const(coeff), zref)
                        else
                            _accumulate!(result, term, 1, zref)
                        end
                    else
                        _accumulate!(result, term, 1, zref)
                    end
                end
            end
        elseif term isa BasicSymbolic{SymReal} || term isa BasicSymbolic{SafeReal} || term isa BasicSymbolic{TreeReal}
            error(LazyString("Cannot operate on symbolics with different vartypes. Found `", T, "` and `", vartype(term), "`."))
        elseif term isa AbstractIrrational
            term = BSImpl.Term{T}(identity, ArgsT{T}((Const{T}(term),)); type = Real, shape = ShapeVecT())
            _accumulate!(result, term, 1, zref)
        else
            newcoeff[] = newcoeff[] .+ term
        end
    end
    zref[] > 0 && _acvecdict_filter!((k, v) -> !_iszero(v), result)
    var = _finish_add(T, result, newcoeff[], type, shape)
    if !result_owned
        @match var begin
            BSImpl.AddMul(; dict) && if dict === result end => (awb.dict = ACDict{T}())
            _ => nothing
        end
    end
    return var
end

# Large input: flat-buffer accumulation without per-entry probing (entries may
# repeat), sorted and deduplicated once at the end. `ACVecDict_combine` permutes
# the buffer vectors in place — the result dict captures them, so the buffers are
# replaced when that happens (the same ownership-transfer protocol as `awb.dict`)
# and their capacity is reused across calls otherwise.
function _add_large(::Type{T}, awb::AddWorkerBuffer{T}, terms, shape) where {T}
    type::TypeT = symtype(Const{T}(first(terms)))
    newcoeff = Ref{Any}(0)
    flatkeys = awb.flatkeys
    flatvals = awb.flatvals
    for term in terms
        term = unwrap(term)
        if _is_array_of_symbolics(term)
            term = Const{T}(term)
        end
        type = promote_symtype(+, type, symtype(term))
        if term isa BasicSymbolic{T}
            @match term begin
                BSImpl.Const(; val) => (newcoeff[] = newcoeff[] .+ val)
                BSImpl.AddMul(; coeff, dict, variant, shape, type, metadata) => begin
                    @match variant begin
                        AddMulVariant.ADD => begin
                            newcoeff[] = newcoeff[] .+ coeff
                            dk = dict.keys
                            dv = dict.vals
                            @inbounds for i in eachindex(dk)
                                push!(flatkeys, dk[i])
                                push!(flatvals, dv[i])
                            end
                        end
                        AddMulVariant.MUL => begin
                            newterm = Mul{T}(1, dict; shape, type, metadata)
                            push!(flatkeys, newterm)
                            push!(flatvals, coeff)
                        end
                    end
                end
                _ => begin
                    if is_array_shape(SymbolicUtils.shape(term))
                        coeff, arrterm = _split_arrterm_scalar_coeff(T, term)
                        if isconst(coeff)
                            push!(flatkeys, arrterm)
                            push!(flatvals, unwrap_const(coeff))
                        else
                            push!(flatkeys, term)
                            push!(flatvals, 1)
                        end
                    else
                        push!(flatkeys, term)
                        push!(flatvals, 1)
                    end
                end
            end
        elseif term isa BasicSymbolic{SymReal} || term isa BasicSymbolic{SafeReal} || term isa BasicSymbolic{TreeReal}
            error(LazyString("Cannot operate on symbolics with different vartypes. Found `", T, "` and `", vartype(term), "`."))
        elseif term isa AbstractIrrational
            term = BSImpl.Term{T}(identity, ArgsT{T}((Const{T}(term),)); type = Real, shape = ShapeVecT())
            push!(flatkeys, term)
            push!(flatvals, 1)
        else
            newcoeff[] = newcoeff[] .+ term
        end
    end
    if isempty(flatkeys)
        result = ACDict{T}()
    else
        result = ACVecDict_combine(flatkeys, flatvals, awb.keyhashes, awb.perm; dropzeros = true)::ACDict{T}
        # the result captured the buffer vectors (and the hash scratch): replace
        # them so later calls start fresh
        awb.flatkeys = BasicSymbolic{T}[]
        awb.flatvals = Number[]
        awb.keyhashes = UInt[]
        awb.perm = Int[]
    end
    return _finish_add(T, result, newcoeff[], type, shape)
end

# Shared finalization for all add paths: preserve the array shape witness when all
# terms cancel, drop zero-valued entries, construct the result.
function _finish_add(::Type{T}, result, newcoeff, type::TypeT, shape) where {T}
    arr_witness = nothing
    if is_array_shape(shape)
        for k in keys(result)
            if is_array_shape(SymbolicUtils.shape(k))
                arr_witness = k
                break
            end
        end
    end
    if isempty(result)
        if arr_witness !== nothing && !(newcoeff isa AbstractArray)
            return (newcoeff * arr_witness)::BasicSymbolic{T}
        end
        return Const{T}(newcoeff)
    end
    return Add{T}(newcoeff, result; type, shape)::BasicSymbolic{T}
end

const PolyadicNumericOpFirstArgT{T} = Union{Number, AbstractArray{<:Number}, AbstractArray{T}}

for T in [:(PolyadicNumericOpFirstArgT{T}), Int, Float64, Bool]
    @eval function +(a::$T, b::T, bs...) where {T <: NonTreeSym}
        return add_worker(vartype(T), (a, b, bs...))
    end
end

function -(a::BasicSymbolic{T}) where {T}
    if !_numeric_or_arrnumeric_symtype(a)
        throw(MethodError(-, (symtype(a),)))
    end
    @match a begin
        BSImpl.Const(; val) => Const{T}(-val)
        _ => nothing
    end
    @match a begin
        BSImpl.AddMul(; coeff, dict, variant, shape, type) => begin
            @match variant begin
                AddMulVariant.ADD => begin
                    coeff = -coeff
                    dict = copy(dict)
                    map!(-, dict.vals)
                    return BSImpl.AddMul{T}(coeff, dict, variant; shape, type)
                end
                AddMulVariant.MUL => begin
                    return Mul{T}(-coeff, dict; shape, type)::BasicSymbolic{T}
                end
            end
        end
        _ => (-1 * a)::BasicSymbolic{T}
    end
end

function -(a::S, b::S) where {S <: NonTreeSym}
    if !_numeric_or_arrnumeric_symtype(a) || !_numeric_or_arrnumeric_symtype(b)
        throw(MethodError(-, (a, b)))
    end
    T = vartype(S)
    @match (a, b) begin
        (BSImpl.Const(; val = val1), BSImpl.Const(; val = val2)) => begin
            return Const{T}(val1 - val2)
        end
        _ => return add_worker(T, (a, -b))::BasicSymbolic{T}
    end
end

-(a::Union{Number, AbstractArray{<:Number}}, b::BasicSymbolic) = a + (-b)
-(a::BasicSymbolic, b::Union{Number, AbstractArray{<:Number}}) = a + (-b)
function -(a::AbstractArray{<:BasicSymbolic}, b::BasicSymbolic)
    Const{vartype(b)}(a) + (-b)
end
function -(a::BasicSymbolic, b::AbstractArray{<:BasicSymbolic})
    a - Const{vartype(a)}(b)
end
