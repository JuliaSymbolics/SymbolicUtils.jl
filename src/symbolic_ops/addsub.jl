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

mutable struct AddWorkerBuffer{T}
    dict::ACDict{T}
    busy::Bool
end

AddWorkerBuffer{T}() where {T} = AddWorkerBuffer{T}(ACDict{T}(), false)

Base.empty!(awb::AddWorkerBuffer) = empty!(awb.dict)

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


function (awb::AddWorkerBuffer{T})(terms) where {T}
    isempty(terms) && return zero_of_vartype(T)
    if isone(length(terms))
        return Const{T}(only(terms))
    end
    empty!(awb)
    # Compute shape and type from the first term; both are updated incrementally in the
    # main loop. This replaces the separate `_added_shape` pre-pass and the
    # `all(_numeric_or_arrnumeric_symtype, terms)` validity pre-pass.
    sh::ShapeT = shape(first(terms))
    type::TypeT = symtype(Const{T}(first(terms)))
    newcoeff = 0
    # Counts result entries whose value is zero, so `filter!` below only runs
    # when cancellation or a non-canonical input actually produced one.
    zref = Ref(0)
    result = awb.dict
    # If every term cancels we still need to preserve the array shape (a scalar `0` cannot
    # stand in for a zero vector). Track an array-shaped key as we accumulate so the
    # all-cancel case can be rebuilt as `coeff * arr` (e.g. `y - y` => `0y`).
    arr_witness = nothing
    for term in terms
        term = unwrap(term)
        if _is_array_of_symbolics(term)
            term = Const{T}(term)
        end
        # Shape check before type check: promote_shape throws ArgumentError for
        # incompatible shapes, while promote_symtype would hit an @assert instead.
        sh = promote_shape(+, sh, shape(term))
        type = promote_symtype(+, type, symtype(term))
        if term isa BasicSymbolic{T}
            @match term begin
                BSImpl.Const(; val) => (newcoeff = newcoeff .+ val)
                BSImpl.AddMul(; coeff, dict, variant, shape = termshape, type = termtype, metadata) => begin
                    @match variant begin
                        AddMulVariant.ADD => begin
                            newcoeff = newcoeff .+ coeff
                            if isempty(result) && dict isa ACDict{T}
                                # No keys can collide: seed the result with a
                                # bulk copy instead of probing every entry.
                                _dict_copy_into!(result, dict)
                                zref[] += count(iszero, values(dict))
                            else
                                for (k, v) in dict
                                    _accumulate!(result, k, v, zref)
                                end
                            end
                            if arr_witness === nothing && is_array_shape(sh)
                                for k in keys(dict)
                                    if is_array_shape(SymbolicUtils.shape(k))
                                        arr_witness = k
                                        break
                                    end
                                end
                            end
                        end
                        AddMulVariant.MUL => begin
                            newterm = Mul{T}(1, dict; shape = termshape, type = termtype, metadata)
                            _accumulate!(result, newterm, coeff, zref)
                            if arr_witness === nothing && is_array_shape(SymbolicUtils.shape(newterm))
                                arr_witness = newterm
                            end
                        end
                    end
                end
                _ => begin
                    # Validate that the symtype is numeric; non-numeric symbolics (e.g.
                    # `a::Any`) must be rejected the same way the old pre-check did.
                    _numeric_or_arrnumeric_symtype(term) || throw(MethodError(+, Tuple(terms)))
                    if is_array_shape(SymbolicUtils.shape(term))
                        coeff, arrterm = _split_arrterm_scalar_coeff(T, term)
                        if isconst(coeff)
                            _accumulate!(result, arrterm, unwrap_const(coeff), zref)
                            arr_witness === nothing && (arr_witness = arrterm)
                        else
                            _accumulate!(result, term, 1, zref)
                            arr_witness === nothing && (arr_witness = term)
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
            newcoeff = newcoeff .+ term
        end
    end
    zref[] > 0 && filter!(!(iszero ∘ last), result)
    if isempty(result)
        if arr_witness !== nothing && !(newcoeff isa AbstractArray)
            return (newcoeff * arr_witness)::BasicSymbolic{T}
        end
        return Const{T}(newcoeff)
    end
    var = Add{T}(newcoeff, result; type, shape = sh)::BasicSymbolic{T}
    @match var begin
        BSImpl.AddMul(; dict) && if dict === result end => (awb.dict = ACDict{T}())
        _ => nothing
    end
    return var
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
                    map!(-, values(dict))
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
