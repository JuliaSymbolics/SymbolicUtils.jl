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
    flatkeys::Vector{BasicSymbolic{T}}
    flatvals::Vector{Number}
    index::Dict{BasicSymbolic{T}, Int}
    busy::Bool
end

function AddWorkerBuffer{T}() where {T}
    AddWorkerBuffer{T}(ACDict{T}(), BasicSymbolic{T}[], Number[], Dict{BasicSymbolic{T}, Int}(), false)
end

function Base.empty!(awb::AddWorkerBuffer)
    empty!(awb.dict)
    empty!(awb.flatkeys)
    empty!(awb.flatvals)
    empty!(awb.index)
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

# Split the input terms of `add_worker` into constant contribution, flattened ADD
# children, and remaining single terms. Returns `(newcoeff, adds, others, type)`
# where `adds` is a vector of the ADD-typed `AddMul` subexpressions.
function _classify_add_terms(::Type{T}, terms) where {T}
    newcoeff = Ref{Any}(0)
    adds = Any[]
    others = Any[]
    type::TypeT = symtype(Const{T}(first(terms)))
    for term in terms
        term = unwrap(term)
        if _is_array_of_symbolics(term)
            term = Const{T}(term)
        end
        type = promote_symtype(+, type, symtype(term))
        if term isa BasicSymbolic{T} && MData.isa_variant(term, BSImpl.AddMul{T}) && term.variant === AddMulVariant.ADD
            newcoeff[] = newcoeff[] .+ term.coeff
            push!(adds, term)
        else
            if term isa BasicSymbolic && !(term isa BasicSymbolic{T})
                error(LazyString("Cannot operate on symbolics with different vartypes. Found `", T, "` and `", vartype(term), "`."))
            end
            push!(others, term)
        end
    end
    return newcoeff[], adds, others, type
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
    newcoeff, adds, others, type = _classify_add_terms(T, terms)
    coeffref = Ref{Any}(newcoeff)

    nontrivial = length(adds) + length(others)

    if nontrivial <= AC_MERGE_SMALL_INPUT_MAX
        # Small input: merge-sort-style paired iteration over the (already sorted)
        # ADD dicts, plus insertion of the few single terms.
        result = _add_small_merge(T, awb, adds, others, coeffref)
        owned = result !== awb.dict
        var = _finish_add(T, result, coeffref[], type, shape)
        if !owned
            @match var begin
                BSImpl.AddMul(; dict) && if dict === result end => (awb.dict = ACDict{T}())
                _ => nothing
            end
        end
        return var
    else
        # Large input: SymJ-style flat-buffer accumulation with positional index,
        # sorted once at the end.
        flatkeys = awb.flatkeys
        flatvals = awb.flatvals
        index = awb.index
        for a in adds
            d = a.dict
            dk = d.keys
            dv = d.vals
            @inbounds for i in eachindex(dk)
                _accumulate_flat!(flatkeys, flatvals, index, dk[i], dv[i])
            end
        end
        for term in others
            kv = _add_summand(T, term, coeffref)
            kv === nothing && continue
            _accumulate_flat!(flatkeys, flatvals, index, kv[1], kv[2])
        end
        result = isempty(flatkeys) ? ACDict{T}() : ACVecDict{BasicSymbolic{T}}(flatkeys, flatvals)::ACDict{T}
        # transfer ownership of the buffers: they are captured in `result`
        awb.flatkeys = BasicSymbolic{T}[]
        awb.flatvals = Number[]
        return _finish_add(T, result, coeffref[], type, shape)
    end
end

# Merge the sorted dicts of up to `AC_MERGE_SMALL_INPUT_MAX` ADD children pairwise
# (linear-time merge-sort-style iteration), then insert the remaining single terms.
# Returns the result dict; it is `awb.dict` exactly when no ADD child was present
# (so the caller must apply the buffer-ownership protocol).
function _add_small_merge(::Type{T}, awb::AddWorkerBuffer{T}, adds, others, coeffref) where {T}
    K = BasicSymbolic{T}
    acc = nothing # ACVecDict or nothing
    for a in adds
        if acc === nothing
            acc = copy(a.dict)
        else
            acc = merge_acvecdicts(acc, a.dict; dropzeros = true)
        end
    end
    if acc === nothing
        result = awb.dict
    else
        result = acc::ACVecDict{K}
    end
    zref = Ref(0)
    for term in others
        kv = _add_summand(T, term, coeffref)
        kv === nothing && continue
        _accumulate!(result, kv[1], kv[2], zref)
    end
    zref[] > 0 && filter!(!(iszero ∘ last), result)
    return result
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
