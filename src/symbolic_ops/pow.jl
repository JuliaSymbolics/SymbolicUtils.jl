@noinline function throw_matmatpow(x, y)
    throw(
        ArgumentError(
            LazyString(
                "Cannot raise matrix to matrix power -",
                " tried to raise array of shape ", x,
                " to array of shape ", y, "."
            )
        )
    )
end

@noinline function throw_nonmatbase(x)
    throw(ArgumentError(LazyString("Matrices are the only arrays that can be raised to a power. Found array of shape ", x, ".")))
end

@noinline function throw_nonmatexp(x)
    throw(ArgumentError(LazyString("Matrices are the only arrays that can be an exponent. Found array of shape ", x, ".")))
end

@noinline function throw_nonsquarebase(x)
    throw(ArgumentError(LazyString("Only square matrices can be raised to a power. Found array of shape ", x, ".")))
end

@noinline function throw_nonsquareexp(x)
    throw(ArgumentError(LazyString("Only a square matrix can be an exponent. Found array of shape ", x, ".")))
end

function promote_shape(::typeof(^), sh1::ShapeT, sh2::ShapeT)
    @nospecialize sh1 sh2
    if sh1 isa Unknown && sh2 isa Unknown
        throw_matmatpow(sh1, sh2)
    elseif sh1 isa Unknown && sh2 isa ShapeVecT
        isempty(sh2) || throw_matmatpow(sh1, sh2)
        sh1.ndims == 2 || sh1.ndims == -1 || throw_nonmatbase(sh1)
        return Unknown(2) # either the result is a matrix or the operation will error
    elseif sh1 isa ShapeVecT && sh2 isa Unknown
        isempty(sh1) || throw_matmatpow(sh1, sh2)
        sh2.ndims == 2 || sh2.ndims == -1 || throw_nonmatexp(sh2)
        return Unknown(2) # either the result is a matrix or the operation will error
    elseif sh1 isa ShapeVecT && sh2 isa ShapeVecT
        if isempty(sh1) && isempty(sh2)
            return sh1
        elseif isempty(sh1)
            length(sh2) == 2 || throw_nonmatexp(sh2)
            length(sh2[1]) == length(sh2[2]) || throw_nonsquareexp(sh2)
            return sh2
        elseif isempty(sh2)
            length(sh1) == 2 || throw_nonmatbase(sh1)
            length(sh1[1]) == length(sh1[2]) || throw_nonsquarebase(sh1)
            return sh1
        else
            throw_matmatpow(sh1, sh2)
        end
    end
end

_fits_in(::Type{BigInt}, ::Integer) = true
_fits_in(::Type{T}, x::Integer) where {T <: Integer} = typemin(T) <= x <= typemax(T)
_fits_in(::Type{Rational{T}}, x::Rational) where {T} = _fits_in(T, numerator(x)) && _fits_in(T, denominator(x))
_fits_in(::Type{Complex{T}}, x::Complex) where {T} = _fits_in(T, real(x)) && _fits_in(T, imag(x))

_int_pow_fits(c::Int, b::Integer) = (nb = 8 * sizeof(c) - 2; b <= nb && b * ndigits(c; base = 2) <= nb)
_int_pow_fits(c, b) = false

const ExactPowerBase = Union{Integer, Rational, Complex{<:Union{Integer, Rational}}}

_is_fractional_rational(b) = b isa Rational && denominator(b) > 1
_keep_exact_power(a, b) = a isa ExactPowerBase && _is_fractional_rational(b) &&
    isfinite(a) && !iszero(a) && (!(a isa Real) || 0 <= a)

function _fold_rational_power(a::Number, b::Rational)
    if isinteger(b) && a isa ExactPowerBase && isfinite(a)
        n = numerator(b)
        n >= 0 && return _exact_coeff_pow(a, n)
        if !iszero(a)
            wide = _widen_coeff(a)
            result = (one(wide) // wide)^(-big(n))
            unit = a isa Bool ? 1 : one(a)
            R = typeof(unit // unit)
            return _fits_in(R, result) ? convert(R, result) : result
        end
    end
    return a^b
end

function _constant_rational_power(::Type{T}, a::Number, b::Rational) where {T}
    if _keep_exact_power(a, b)
        return Term{T}(^, ArgsT{T}((a, b)); type = promote_symtype(^, typeof(a), typeof(b)))
    end
    # Arithmetic on abstract numbers, which packages with their own number types extend.
    return Const{T}(invokelatest(_fold_rational_power, a, b))
end

# `Int` powers wrap and `Rational{Int}` powers throw on overflow, so an exact coefficient whose
# power may not fit its type is raised in `BigInt` arithmetic. The result has the type
# `coeff ^ b` would have when it fits.
function _exact_coeff_pow(coeff::ExactPowerBase, b::Integer)
    fits = coeff isa Real && (isone(coeff) || coeff == -1) || _int_pow_fits(coeff, b) ||
        coeff isa Rational && _int_pow_fits(numerator(coeff), b) && _int_pow_fits(denominator(coeff), b)
    fits && return coeff^b
    R = typeof(one(coeff)^b)
    r = _widen_coeff(coeff)^b
    return _fits_in(R, r) ? convert(R, r) : r
end
_exact_coeff_pow(coeff, b) = coeff^b

function _exact_coeff_mul(a::ExactPowerBase, b::ExactPowerBase)
    R = typeof(one(a) * one(b))
    value = _widen_coeff(a) * _widen_coeff(b)
    return _fits_in(R, value) ? convert(R, value) : value
end
_exact_coeff_mul(a, b) = a * b

const RootFloat = Union{Float16, Float32, Float64, BigFloat}
const RootProductNumber = Union{ExactPowerBase, RootFloat, Complex{<:RootFloat}}

_root_factor_value(value, n) = isone(n) ? value : value^n
_root_factor_unit(value, n) = _root_factor_value(one(value), n)
_exact_root_factor(value, n) = _root_factor_value(_widen_coeff(value), Int(n))
_wide_root_factor(value, n) = _root_factor_value(_big_root_value(value), Int(n))
_big_root_value(value::Real) = BigFloat(value)
_big_root_value(value::Complex) = Complex{BigFloat}(value)

function _root_product(f, factors)
    isempty(factors) && return 1
    value, n = first(factors)
    product = f(value, n)
    for (value, n) in Iterators.drop(factors, 1)
        product *= f(value, n)
    end
    return product
end

_root_range_loss(x::Union{Float16, Float32, Float64}) = !isfinite(x) || issubnormal(x)
_root_range_loss(x::BigFloat) = !isfinite(x)
_root_range_loss(x::Complex) = _root_range_loss(real(x)) || _root_range_loss(imag(x))

function _float_root_product(::Type{P}, factors) where {P}
    value, n = first(factors)
    product = _root_factor_value(convert(P, value), Int(n))
    (_root_range_loss(product) || iszero(product) && !iszero(value)) && return nothing
    for (value, n) in Iterators.drop(factors, 1)
        factor = _root_factor_value(convert(P, value), Int(n))
        combined = product * factor
        if _root_range_loss(factor) || iszero(factor) && !iszero(value) ||
                _root_range_loss(combined) || iszero(combined) && !iszero(product) && !iszero(factor)
            return nothing
        end
        product = combined
    end
    return product
end

function _root_product_if_fits(factors)
    isempty(factors) && return 1
    unit = _root_product(_root_factor_unit, factors)
    if all(p -> isfinite(first(p)), factors)
        if unit isa ExactPowerBase
            product = _root_product(_exact_root_factor, factors)
            return _fits_in(typeof(unit), product) ? convert(typeof(unit), product) : nothing
        end
        return _float_root_product(typeof(unit), factors)
    end
    return _root_product(_root_factor_value, factors)
end

_wide_root(root, product) = root(product)
function _wide_root(root::Base.Fix2, product)
    exponent = root.x
    if exponent isa Rational
        exponent == 1 // 2 && return sqrt(product)
        return product^(BigFloat(numerator(exponent)) / BigFloat(denominator(exponent)))
    end
    return product^exponent
end

function _evaluate_product_root(root, factors)
    isempty(factors) && return root(1)
    if !all(p -> first(p) isa RootProductNumber, factors)
        return root(_root_product(_root_factor_value, factors))
    end
    unit = _root_product(_root_factor_unit, factors)
    exact = all(p -> first(p) isa ExactPowerBase && isfinite(first(p)), factors)
    if exact
        product = _root_product(_exact_root_factor, factors)
    else
        if unit isa Union{RootFloat, Complex{<:RootFloat}} && all(p -> isfinite(first(p)), factors)
            ordinary = _float_root_product(typeof(unit), factors)
            ordinary === nothing || return root(ordinary)
            product = _root_product(_wide_root_factor, factors)
        else
            return root(_root_product(_root_factor_value, factors))
        end
    end

    R = typeof(root(unit))
    if !(R <: Union{RootFloat, Complex{<:RootFloat}})
        # An exponent with its own number type can use its ordinary method while
        # the exact radicand fits.
        if exact && unit isa ExactPowerBase && _fits_in(typeof(unit), product)
            return root(convert(typeof(unit), product))
        elseif unit isa Union{RootFloat, Complex{<:RootFloat}}
            base = convert(typeof(unit), product)
            isfinite(base) && (!iszero(base) || iszero(product)) && return root(base)
        end
        return root(product)
    end
    if R <: AbstractFloat && product isa Real && product < 0
        # Use the native operation for its real-domain behavior, including NaNMath.
        base = convert(R, product)
        return convert(R, root(iszero(base) ? -one(R) : base))
    end
    return convert(R, _wide_root(root, _big_root_value(product)))
end

function _evaluate_product_power(op, exponent, factors)
    root = Base.Fix2(op, exponent)
    return _fractional_root_exponent(exponent) ? _evaluate_product_root(root, factors) :
        root(_root_product(_root_factor_value, factors))
end

function _scale_exponents(dict::ACDict, @nospecialize(b::Real))
    dict = copy(dict)
    for i in eachindex(dict.vals)
        dict.vals[i] = (b * dict.vals[i])::Number
    end
    return dict
end

function _has_complex_mul_factor(dict::ACDict)
    for i in 1:length(dict)
        (symtype(dict.keys[i]) <: Complex || dict.vals[i] isa Complex) && return true
    end
    return false
end

function ^(a::BasicSymbolic{T}, b::Union{AbstractArray{<:Number}, Number, BasicSymbolic{T}}) where {T <: Union{SymReal, SafeReal}}
    if !_numeric_or_arrnumeric_symtype(a) || !_numeric_or_arrnumeric_symtype(b)
        throw(MethodError(^, (a, b)))
    end
    b = unwrap_const(unwrap(b))
    if isconst(a)
        value = unwrap_const(a)
        if value isa Number && b isa Rational
            return _constant_rational_power(T, value, b)
        end
        return Const{T}(value^b)
    end
    sha = shape(a)
    shb = shape(b)
    newshape = promote_shape(^, sha, shb)
    type = promote_symtype(^, symtype(a), symtype(b))

    if is_array_shape(sha)
        @match a begin
            BSImpl.Term(; f, args) && if f === (^) && isconst(args[1]) end => begin
                base, exp = args
                return Term{T}(^, ArgsT{T}((base, exp * b)); type, shape = newshape)
            end
            BSImpl.Term(; f) && if f === (*) end => begin
                coeff, rest = _split_arrterm_scalar_coeff(T, a)
                if _isone(coeff)
                    return Term{T}(^, ArgsT{T}((rest, Const{T}(b))); type, shape = newshape)
                end
                return ((coeff^b)::BasicSymbolic{T} * (rest^b)::BasicSymbolic{T})
            end
            _ => return Term{T}(^, ArgsT{T}((a, Const{T}(b))); type, shape = newshape)
        end
    elseif is_array_shape(shb)
        return Term{T}(^, ArgsT{T}((a, Const{T}(b))); type, shape = newshape)::BasicSymbolic{T}
    end
    if b isa Number
        iszero(b) && return one_of_vartype(T)
        isone(b) && return Const{T}(a)
    end
    if b isa Real && b < 0
        return Div{T}(1, a^(-b), false; type)::BasicSymbolic{T}
    end
    if b isa Real
        @match a begin
            BSImpl.Term(; f, args) && if f === (^) && isconst(args[2]) && symtype(args[2]) <: Number && safe_isinteger(b) end => begin
                base, exp = args
                exp = unwrap_const(exp)
                return Const{T}(base^(exp * b))
            end
            BSImpl.Term(; f, args) && if f === sqrt && (safe_isinteger(b) && Int(b) % 2 == 0 || b isa Rational && numerator(b) % 2 == 0) end => begin
                exp = safe_isinteger(b) ? (Int(b) // 2) : (b // 2)
                radicand = unwrap_const(args[1])
                if !isconst(args[1]) || radicand isa AbstractFloat || denominator(exp) == 1
                    return Const{T}(radicand^(denominator(exp) == 1 ? Int(exp) : exp))
                end
            end
            BSImpl.Term(; f, args) && if f === cbrt && (safe_isinteger(b) && Int(b) % 3 == 0 || b isa Rational && numerator(b) % 3 == 0) end => begin
                exp = safe_isinteger(b) ? (Int(b) // 3) : (b // 3)
                radicand = unwrap_const(args[1])
                if !isconst(args[1]) || radicand isa AbstractFloat || denominator(exp) == 1
                    return Const{T}(radicand^(denominator(exp) == 1 ? Int(exp) : exp))
                end
            end
            _ => nothing
        end
    end
    if b isa Real
        @match a begin
            BSImpl.AddMul(; coeff, dict, variant, shape, type = atype) && if variant == AddMulVariant.MUL end => begin
                # Full structural equality distinguishes the exponent types stored in the factors.
                coeff_exp = b isa Rational && isinteger(b) ? numerator(b) : b
                if coeff_exp isa Integer || safe_isinteger(b)
                    coeff = _exact_coeff_pow(coeff, coeff_exp)
                    dict = _scale_exponents(dict, b)
                    if _has_whole_product_power(dict)
                        coeff_ref = Ref{PolyCoeffT}(coeff)
                        dict = _flatten_product_powers!(coeff_ref, dict, ACDict{T}())
                        return Mul{T}(coeff_ref[], dict; shape, type)
                    end
                    return BSImpl.AddMul{T}(coeff, dict, variant; shape, type)
                elseif atype <: Complex || _has_complex_mul_factor(dict)
                    nothing
                elseif length(dict) == 1 && _is_fractional_rational(b) &&
                        coeff isa Real && 0 < coeff && isfinite(coeff) && !_isone(coeff)
                    scale = _constant_rational_power(T, coeff, b)
                    factor, n = only(dict)
                    # Rebuilding `factor^n` first would overflow machine integers on evaluation.
                    if _isreal(factor) && n isa Real && iszero(mod(n, 2)) &&
                            !(iscall(factor) && operation(factor) === abs)
                        factor = term(abs, factor; vartype = T)
                    end
                    # `n` is an abstract `Number`; the assertion keeps `^` type stable.
                    return (scale * (factor^(n * b))::BasicSymbolic{T})::BasicSymbolic{T}
                elseif b isa AbstractFloat && coeff isa Real && coeff < 0
                    coeff = (-coeff)^b
                    newmul = BSImpl.AddMul{T}(-1, dict, variant; shape, type = atype)
                    if _isone(coeff)
                        return Term{T}(^, ArgsT{T}((newmul, Const{T}(b))); shape, type)
                    else
                        return BSImpl.AddMul{T}(coeff, ACDict{T}(newmul => b), AddMulVariant.MUL; shape, type)
                    end
                elseif length(dict) == 1 && coeff isa Real && 0 < coeff
                    coeff = _exact_coeff_pow(coeff, coeff_exp)
                    return BSImpl.AddMul{T}(coeff, _scale_exponents(dict, b), variant; shape, type)
                end
            end
            _ => nothing
        end
    end
    return BSImpl.Term{T}(^, ArgsT{T}((a, Const{T}(b))); type)
end

function ^(a::Union{Number, Matrix{<:Number}}, b::BasicSymbolic{T}) where {T}
    _numeric_or_arrnumeric_symtype(b) || throw(MethodError(^, (a, b)))
    if isconst(b)
        value = unwrap_const(b)
        if a isa Number && value isa Rational
            return _constant_rational_power(T, a, value)
        end
        return Const{T}(a^value)
    end
    newshape = promote_shape(^, shape(a), shape(b))
    type = promote_symtype(^, symtype(a), symtype(b))
    if is_array_shape(newshape) && _isone(a)
        if newshape isa Unknown
            return Const{T}(LinearAlgebra.I)
        else
            return Const{T}(LinearAlgebra.I(length(newshape[1])))
        end
    end
    return Term{T}(^, ArgsT{T}((Const{T}(a), b)); type, shape = newshape)
end
function ^(a::Matrix{BasicSymbolic{T}}, b::BasicSymbolic{T}) where {T <: Union{SafeReal, SymReal}}
    return Const{T}(a)^b
end
function ^(a::BasicSymbolic{T}, b::Matrix{BasicSymbolic{T}}) where {T <: Union{SafeReal, SymReal}}
    return a^Const{T}(b)
end
