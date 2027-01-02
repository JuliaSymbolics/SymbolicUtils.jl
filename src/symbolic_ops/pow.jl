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

const MachineRootFloat = Union{Float16, Float32, Float64}
const RootFloat = Union{MachineRootFloat, BigFloat}
const RootProductNumber = Union{ExactPowerBase, RootFloat, Complex{<:RootFloat}}
const MachineRootInteger = Union{Bool, Int8, Int16, Int32, Int64, Int128, UInt8, UInt16, UInt32, UInt64, UInt128}
const MachineRootReal = Union{MachineRootInteger, Rational{<:MachineRootInteger}, MachineRootFloat}
const MachineRootNumber = Union{MachineRootReal, Complex{<:MachineRootReal}}

struct ProductRootPower{F, E}
    op::F
    exponent::E
end

@inline (root::ProductRootPower)(x) = root.op(x, root.exponent)
const MachineRootOperation = Union{typeof(sqrt), typeof(NaNMath.sqrt), ProductRootPower{<:Any, <:MachineRootReal}}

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

_root_range_loss(x::MachineRootFloat) = !isfinite(x) || issubnormal(x)
_root_range_loss(x::Real) = !isfinite(x)
_root_range_loss(x::Complex) = _root_range_loss(real(x)) || _root_range_loss(imag(x))

@inline function _native_root_factor(value, n)
    isone(n) && return value
    factor = value^n
    return (_root_range_loss(factor) || iszero(factor) && !iszero(value)) ? nothing : factor
end

@inline function _native_root_factor(value::ExactPowerBase, n::Integer)
    isone(n) && return isfinite(value) ? value : nothing
    wide = _exact_root_factor(value, n)
    R = typeof(_root_factor_value(one(value), Int(n)))
    return _fits_in(R, wide) ? convert(R, wide) : nothing
end

@inline function _native_root_mul(a, b)
    # Real operands must stay real to preserve the sign of a complex imaginary zero.
    product = a * b
    return (_root_range_loss(product) || iszero(product) && !iszero(a) && !iszero(b)) ? nothing : product
end

@inline function _native_root_mul(a::MachineRootInteger, b::MachineRootInteger)
    x, y = promote(a, b)
    product, overflow = Base.Checked.mul_with_overflow(x, y)
    return overflow ? nothing : product
end

function _native_root_mul(a::ExactPowerBase, b::ExactPowerBase)
    R = typeof(one(a) * one(b))
    wide = _widen_coeff(a) * _widen_coeff(b)
    return _fits_in(R, wide) ? convert(R, wide) : nothing
end

@inline _native_root_product(::Tuple{}) = 1
@inline function _native_root_product(factors::Tuple)
    value, n = first(factors)
    product = _native_root_factor(value, n)
    product === nothing && return nothing
    return _native_root_product(product, Base.tail(factors))
end

@inline _native_root_product(product, ::Tuple{}) = product
@inline function _native_root_product(product, factors::Tuple)
    value, n = first(factors)
    factor = _native_root_factor(value, n)
    factor === nothing && return nothing
    combined = _native_root_mul(product, factor)
    combined === nothing && return nothing
    return _native_root_product(combined, Base.tail(factors))
end

function _native_root_product(factors)
    isempty(factors) && return 1
    value, n = first(factors)
    product = _native_root_factor(value, n)
    product === nothing && return nothing
    for (value, n) in Iterators.drop(factors, 1)
        factor = _native_root_factor(value, n)
        factor === nothing && return nothing
        product = _native_root_mul(product, factor)
        product === nothing && return nothing
    end
    return product
end

_root_ldexp(x::Real, n) = ldexp(x, clamp(n, -4096, 4096))
_root_ldexp(x::Complex, n) = complex(_root_ldexp(real(x), n), _root_ldexp(imag(x), n))
_root_frexp(x::Real) = frexp(x)

function _root_frexp(x::Complex)
    _, n = frexp(max(abs(real(x)), abs(imag(x))))
    return _root_ldexp(x, -n), n
end

function _scaled_root_mul((a, ka), (b, kb))
    product, k = _root_frexp(a * b)
    return product, ka + kb + k
end

function _scaled_root_factor(value, n)
    mantissa, k = _root_frexp(value isa Real ? Float64(value) : ComplexF64(value))
    exponent = Int(n)
    # Normalize each multiplication so that even a powered factor stays in range.
    factor = (mantissa, Int128(k))
    power = (one(mantissa), Int128(0))
    while exponent > 1
        if isodd(exponent)
            power = _scaled_root_mul(power, factor)
        end
        factor = _scaled_root_mul(factor, factor)
        exponent >>= 1
    end
    return isone(n) ? factor : _scaled_root_mul(power, factor)
end

function _scaled_root_product(factors)
    value, n = first(factors)
    product = _scaled_root_factor(value, n)
    for (value, n) in Iterators.drop(factors, 1)
        product = _scaled_root_mul(product, _scaled_root_factor(value, n))
    end
    return product
end

function _scaled_half_power(root, mantissa, k)
    return _root_ldexp(root(_root_ldexp(mantissa, k & 1)), k >> 1)
end

_scaled_root(root, mantissa, k) = _scaled_half_power(root, mantissa, k)

_half_power_op(op) = op === NaNMath.pow ? NaNMath.sqrt : sqrt

function _scaled_root(root::ProductRootPower, mantissa, k)
    e = root.exponent
    if e == 1 // 2
        return _scaled_half_power(_half_power_op(root.op), mantissa, k)
    end
    if iszero(mantissa) || abs(k) <= 1 || !isfinite(e)
        return root(_root_ldexp(mantissa, k))
    end
    p = Float64(e)
    q = Float64(k) * p
    if abs(q) > 4096
        return _root_ldexp(root(mantissa), ifelse(q > 0, 4096, -4096))
    end
    scale = unsafe_trunc(Int, q)
    fraction = fma(Float64(k), p, -Float64(scale))
    if e isa Rational
        # Carry the rounding error of the rational-to-float conversion into the scale.
        den = Float64(denominator(e))
        fraction += Float64(k) * (fma(-p, den, Float64(numerator(e))) / den)
    end
    return _root_ldexp(root.op(mantissa, p) * exp2(fraction), scale)
end

function _recover_machine_root(root, factors)
    all(p -> isfinite(first(p)), factors) || return root(_root_product(_root_factor_value, factors))
    R = typeof(root(_root_product(_root_factor_unit, factors)))
    mantissa, k = _scaled_root_product(factors)
    return convert(R, _scaled_root(root, mantissa, k))
end

@inline function _evaluate_product_root(
        root::MachineRootOperation,
        factors::Tuple{Pair{<:MachineRootNumber, <:MachineRootReal}, Vararg{Pair{<:MachineRootNumber, <:MachineRootReal}}}
    )
    native = _native_root_product(factors)
    native === nothing || return root(native)
    return _recover_machine_root(root, factors)
end

_half_root(root) = false
_half_root(::Union{typeof(sqrt), typeof(NaNMath.sqrt)}) = true
_half_root(root::ProductRootPower) = root.exponent isa Real && root.exponent == 1 // 2

function _generic_product_root(root, factors)
    product = _root_product(_root_factor_value, factors)
    if _half_root(root) && product isa Real && applicable(eps, product) &&
            (!isfinite(product) || eps(product) == eps(zero(eps(product)))) &&
            all(p -> first(p) isa Real && isfinite(first(p)) && !iszero(first(p)), factors)
        negative = false
        for (value, n) in factors
            negative ⊻= signbit(value) && isodd(Int(n))
        end
        negative && return root(-one(product))
        return _root_product((value, n) -> _root_factor_value(sqrt(abs(value)), n), factors)
    end
    return root(product)
end

function _wide_root(root, product)
    return root(product)
end

function _wide_root(root::ProductRootPower, product)
    e = root.exponent
    if e isa Rational
        e == 1 // 2 && return _half_power_op(root.op)(product)
        return root.op(product, BigFloat(numerator(e)) / BigFloat(denominator(e)))
    end
    return root(product)
end

function _evaluate_product_root(root, factors)
    if !all(p -> first(p) isa RootProductNumber, factors)
        return _generic_product_root(root, factors)
    end
    native = _native_root_product(factors)
    native === nothing || return root(native)
    if root isa MachineRootOperation && all(p -> first(p) isa MachineRootNumber, factors)
        return _recover_machine_root(root, factors)
    end
    all(p -> isfinite(first(p)), factors) || return root(_root_product(_root_factor_value, factors))
    product = if all(p -> first(p) isa ExactPowerBase, factors)
        _big_root_value(_root_product(_exact_root_factor, factors))
    else
        _root_product(_wide_root_factor, factors)
    end
    R = typeof(root(_root_product(_root_factor_unit, factors)))
    result = _wide_root(root, product)
    return R <: Union{RootFloat, Complex{<:RootFloat}} ? convert(R, result) : result
end

@inline function _evaluate_product_power(op, exponent, factors)
    root = ProductRootPower(op, exponent)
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
