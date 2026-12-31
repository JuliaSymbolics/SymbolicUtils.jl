export simplify_fractions, quick_cancel, flatten_fractions

"""
    $TYPEDSIGNATURES

Convert a `BasicSymbolic` expression to a polynomial variable, caching the result.

# Arguments
- `bs_to_poly::AbstractDict`: Dictionary cache mapping `BasicSymbolic` to `PolyVarT`
- `x::BasicSymbolic`: The symbolic expression to convert

# Returns
- A `PolyVarT` polynomial variable representing `x`, created or retrieved from cache
"""
function basicsymbolic_to_polyvar(bs_to_poly::AbstractDict, x::BasicSymbolic)::PolyVarT
    return get!(bs_to_poly, x) do
        inner_name = _name_as_operator(x)
        name = Symbol(inner_name, :_, hash(x))
        MP.similar_variable(ExamplePolyVar, name)
    end
end

const IMAG_POLYVAR = MP.similar_variable(ExamplePolyVar, Symbol("__SymbolicUtils_imag_unit__"))

"""
    $TYPEDSIGNATURES

Convert polynomial terms back into `BasicSymbolic` expressions by substitution.

# Arguments
- `poly`: A polynomial expression, either `PolyVarT` or `PolynomialT`
- `vars`: Vector of `BasicSymbolic` variables corresponding to each entry of
  `MultivariatePolynomials.variables(poly)`.

# Returns
- A `BasicSymbolic{T}` expression representing the polynomial with substituted variables
"""
function subs_poly(poly, vars::AbstractVector{BasicSymbolic{T}}) where {T}
    add_buffer = ArgsT{T}()
    mul_buffer = ArgsT{T}()
    for term in MP.terms(poly)
        empty!(mul_buffer)
        coeff = MP.coefficient(term)
        push!(mul_buffer, Const{T}(coeff))
        mono = MP.monomial(term)
        for (i, exp) in enumerate(MP.exponents(mono))
            iszero(exp) && continue
            push!(mul_buffer, (vars[i]^exp))
        end
        push!(add_buffer, mul_worker(T, mul_buffer))
    end
    return add_worker(T, add_buffer)
end
function subs_poly(poly::PolyVarT, vars::AbstractVector{BasicSymbolic{T}}) where {T}
    return only(vars)
end

function subs_poly_complex(poly, vars::AbstractVector{BasicSymbolic{T}})::BasicSymbolic{T} where {T}
    re_terms = ArgsT{T}()
    im_terms = ArgsT{T}()
    other_terms = ArgsT{T}()
    mul_buffer = ArgsT{T}()
    for term in MP.terms(poly)
        coeff = MP.coefficient(term)
        mono = MP.monomial(term)
        exps = MP.exponents(mono)
        all_real = true
        for (i, exp) in enumerate(exps)
            iszero(exp) && continue
            if !(symtype(vars[i]) <: Real)
                all_real = false
                break
            end
        end
        if all_real
            re_c = normalize_real_coeff(real(coeff))
            im_c = normalize_real_coeff(imag(coeff))
            if !_iszero(re_c)
                empty!(mul_buffer)
                push!(mul_buffer, Const{T}(re_c))
                for (i, exp) in enumerate(exps)
                    iszero(exp) && continue
                    push!(mul_buffer, isone(exp) ? vars[i] : vars[i]^exp)
                end
                push!(re_terms, mul_worker(T, mul_buffer))
            end
            if !_iszero(im_c)
                empty!(mul_buffer)
                push!(mul_buffer, Const{T}(im_c))
                for (i, exp) in enumerate(exps)
                    iszero(exp) && continue
                    push!(mul_buffer, isone(exp) ? vars[i] : vars[i]^exp)
                end
                push!(im_terms, mul_worker(T, mul_buffer))
            end
        else
            empty!(mul_buffer)
            push!(mul_buffer, Const{T}(coeff))
            for (i, exp) in enumerate(exps)
                iszero(exp) && continue
                push!(mul_buffer, isone(exp) ? vars[i] : vars[i]^exp)
            end
            push!(other_terms, mul_worker(T, mul_buffer))
        end
    end
    return assemble_complex_poly_terms(T, re_terms, im_terms, other_terms)
end
function subs_poly_complex(poly::PolyVarT, vars::AbstractVector{BasicSymbolic{T}})::BasicSymbolic{T} where {T}
    return only(vars)
end

"""
    to_poly!(poly_to_bs, bs_to_poly, expr, recurse = true)

Convert a `BasicSymbolic` expression into a sparse polynomial representation.
`poly_to_bs` maps generated polynomial variables back to symbolic expressions,
while `bs_to_poly` caches the reverse mapping. With `recurse = false`,
non-polynomial subexpressions become single polynomial variables.

# Returns

A [`PolyVarT`](@ref) or [`PolynomialT`](@ref) representing `expr`.
"""
function to_poly!(poly_to_bs::AbstractDict, bs_to_poly::AbstractDict, expr, recurse::Bool = true)
    return _to_poly!(poly_to_bs, bs_to_poly, expr, recurse, false)
end

# `Rational{Int}` arithmetic inside polynomial operations is checked and throws
# `OverflowError`, e.g. when squaring a coefficient with a large denominator.
# With `widen = true` every exact coefficient enters the polynomial as a
# `BigInt`-based number so the same computation can be retried without overflow.
_widen_coeff(x::Int) = big(x)
_widen_coeff(x::Integer) = big(x)::Integer
_widen_coeff(x::Rational) = Rational{BigInt}(x)
_widen_coeff(x::Complex{<:Union{Integer, Rational}}) = complex(_widen_coeff(real(x)), _widen_coeff(imag(x)))
_widen_coeff(x) = x
_maybe_widen(x, widen::Bool) = widen ? _widen_coeff(x) : x

# Mixing a `Float64` with a widened `Rational{BigInt}` promotes to `BigFloat`, so
# floats are narrowed back too, unless the input itself carried `BigFloat`s.
_narrow_coeff(x::Union{Integer, Rational}, ::Bool) = _narrow(x)
_narrow_coeff(x::Complex{<:Union{Integer, Rational}}, ::Bool) = complex(_narrow(real(x)), _narrow(imag(x)))
_narrow_coeff(x::BigFloat, keep_big::Bool) = keep_big ? x : Float64(x)
_narrow_coeff(x::Complex{BigFloat}, keep_big::Bool) = keep_big ? x : ComplexF64(x)
_narrow_coeff(x, ::Bool) = x
function _narrow_coeffs(p::MP.AbstractPolynomial, keep_big::Bool)
    return MP.polynomial(PolyCoeffT[_narrow_coeff(c, keep_big) for c in MP.coefficients(p)], MP.monomials(p))
end
_narrow_coeffs(p, ::Bool) = p

# The generators below keep `any` off its array method, see `any(f, ::SmallVec)`.
_has_bigfloat(x) = x isa Union{BigFloat, Complex{BigFloat}}
function _has_bigfloat(x::BasicSymbolic)
    isconst(x) && return _has_bigfloat(unwrap_const(x))
    return iscall(x) && any(_has_bigfloat(arg) for arg in arguments(x))
end

"""
Whether `complex(re, im)` terms are lowered to `re + im * im` in polynomial conversion, and
whether any were.
"""
mutable struct ComplexLowering
    const enabled::Bool
    used::Bool
end
ComplexLowering(enabled::Bool) = ComplexLowering(enabled, false)

function _retry_widened(f)
    try
        return f(false)
    catch e
        e isa OverflowError || rethrow()
        return f(true)
    end
end

_to_poly!(::AbstractDict, ::AbstractDict, expr, ::Bool, widen::Bool, ::ComplexLowering = ComplexLowering(true)) = MA.operate!(+, zeropoly(), _maybe_widen(expr, widen))
function _to_poly!(
        poly_to_bs::AbstractDict,
        bs_to_poly::AbstractDict,
        expr::BasicSymbolic{T},
        recurse::Bool,
        widen::Bool,
        lowering::ComplexLowering = ComplexLowering(true),
    )::Union{PolyVarT, PolynomialT} where {T}
    return @match expr begin
        BSImpl.Const(; val) => _to_poly!(poly_to_bs, bs_to_poly, val, recurse, widen, lowering)
        BSImpl.Sym() => begin
            pvar = basicsymbolic_to_polyvar(bs_to_poly, expr)
            get!(poly_to_bs, pvar, expr)
            return pvar
        end
        BSImpl.AddMul(; coeff, dict, variant) => begin
            @match variant begin
                AddMulVariant.ADD => begin
                    poly = zeropoly()
                    MA.operate!(+, poly, _maybe_widen(MA.copy_if_mutable(coeff), widen))
                    for (k, v) in dict
                        tpoly = _to_poly!(poly_to_bs, bs_to_poly, k, recurse, widen, lowering)
                        cv = _maybe_widen(v, widen)
                        if tpoly isa PolyVarT
                            tpoly = tpoly * cv
                        else
                            MA.operate!(*, tpoly, cv)
                        end
                        MA.operate!(+, poly, tpoly)
                    end
                    return poly
                end
                AddMulVariant.MUL => begin
                    poly = onepoly()
                    MA.operate!(*, poly, _maybe_widen(MA.copy_if_mutable(coeff), widen))
                    for (k, v) in dict
                        if v isa Real && safe_isinteger(v) && 0 <= v
                            tpoly = _to_poly!(poly_to_bs, bs_to_poly, k, recurse, widen, lowering)
                            _isone(v) || (tpoly = tpoly^Int(v))
                        else
                            tpoly = _to_poly!(poly_to_bs, bs_to_poly, k^v, recurse, widen, lowering)
                        end
                        MA.operate!(*, poly, tpoly isa PolynomialT ? tpoly : make_polynomial(PolyCoeffT[1], [MP.monomial(tpoly)]))
                    end
                    return poly
                end
            end
        end
        BSImpl.Term(; f, args, type, shape) => begin
            if f === (^) && isconst(args[2]) && (exp = unwrap_const(args[2]); exp isa Real) && safe_isinteger(exp) && 0 <= exp
                base = args[1]
                poly = _to_poly!(poly_to_bs, bs_to_poly, base, true, widen, lowering)
                if poly isa PolyVarT
                    _isone(exp) && return poly
                    return make_polynomial(PolyCoeffT[1], [MP.monomial([poly], [Int(exp)])])
                end
                _isone(exp) || (poly = poly^Int(exp))
                new_expr = from_poly(poly_to_bs, poly)
                if !isequal(expr, new_expr)
                    poly = _to_poly!(poly_to_bs, bs_to_poly, from_poly(poly_to_bs, poly), recurse, widen, lowering)
                end
                return poly
            elseif f === (*) || f === (+)
                arg1, restargs = Iterators.peel(args)
                poly = _to_poly!(poly_to_bs, bs_to_poly, arg1, true, widen, lowering)
                if !(poly isa PolynomialT)
                    _poly = zeropoly()
                    MA.operate!(+, _poly, poly)
                    poly = _poly
                end
                for arg in restargs
                    argpoly = _to_poly!(poly_to_bs, bs_to_poly, arg, true, widen, lowering)
                    if f === (*) && !(argpoly isa PolynomialT)
                        argpoly = make_polynomial(PolyCoeffT[1], [MP.monomial(argpoly)])
                    end
                    MA.operate!(f, poly, argpoly)
                end
                return poly
            elseif f === zero && length(args) == 1 && isempty(shape)
                return zeropoly()
            elseif f === complex && is_foldable_complex_literals(args, shape) &&
                    isfinite(unwrap_const(args[1])) && isfinite(unwrap_const(args[2]))
                v1 = _maybe_widen(unwrap_const(args[1]), widen)
                v2 = _maybe_widen(unwrap_const(args[2]), widen)
                return MA.operate!(+, zeropoly(), complex(v1, v2))
            elseif f === complex && lowering.enabled && can_expand_complex_term(args, shape)
                im_part = _to_poly!(poly_to_bs, bs_to_poly, args[2], recurse, widen, lowering)
                if !(im_part isa PolyVarT) && iszero(im_part)
                    if recurse
                        re_expanded = expand(args[1])
                        im_expanded = from_poly(poly_to_bs, im_part)
                        expr = BSImpl.Term{T}(f, ArgsT{T}((re_expanded, im_expanded)); type, shape)
                    end
                    pvar = basicsymbolic_to_polyvar(bs_to_poly, expr)
                    get!(poly_to_bs, pvar, expr)
                    return pvar
                end
                re = _to_poly!(poly_to_bs, bs_to_poly, args[1], recurse, widen, lowering)
                lowering.used = true
                im_coeff = _maybe_widen(im, widen)
                if im_part isa PolyVarT
                    im_part = im_part * im_coeff
                else
                    MA.operate!(*, im_part, im_coeff)
                end
                if !(re isa PolynomialT)
                    poly = zeropoly()
                    MA.operate!(+, poly, re)
                    re = poly
                end
                MA.operate!(+, re, im_part)
                return re
            else
                if recurse
                    expr = BSImpl.Term{T}(f, map(expand, args); type, shape)
                end
                pvar = basicsymbolic_to_polyvar(bs_to_poly, expr)
                get!(poly_to_bs, pvar, expr)
                return pvar
            end
        end
        BSImpl.Div(; num, den, type, shape) => begin
            if isconst(den)
                npoly = _to_poly!(poly_to_bs, bs_to_poly, num, recurse, widen, lowering)
                den = _maybe_widen(unwrap_const(den), widen)
                if npoly isa PolyVarT
                    coeff = den isa Integer ? safe_div(1, den) : (1 / den)
                    return make_polynomial(PolyCoeffT[coeff], [MP.monomial(npoly)])
                elseif den isa Union{Integer, Rational}
                    coeffs = PolyCoeffT[c isa Union{Integer, Rational} ? (c // den) : (c / den) for c in MP.coefficients(npoly)]
                    return make_polynomial(coeffs, monomials_of(npoly))
                else
                    coeffs = PolyCoeffT[c / den for c in MP.coefficients(npoly)]
                    return make_polynomial(coeffs, monomials_of(npoly))
                end
            end
            if recurse
                expr = BSImpl.Div{T}(expand(num), expand(den), false; type, shape)
            end
            pvar = basicsymbolic_to_polyvar(bs_to_poly, expr)
            get!(poly_to_bs, pvar, expr)
            return pvar
        end
        _ => begin
            # `ArrayOp` and `ArrayMaker` are not polynomial in their scalar entries;
            # treat them as opaque variables like any other non-algebraic term.
            pvar = basicsymbolic_to_polyvar(bs_to_poly, expr)
            get!(poly_to_bs, pvar, expr)
            return pvar
        end
    end
end

"""
    from_poly(poly_to_bs, poly)

Reconstruct a `BasicSymbolic` expression from a polynomial produced by
[`to_poly!`](@ref). `poly_to_bs` must contain an entry for every polynomial
variable in `poly`.

# Returns

A `BasicSymbolic` expression with the same polynomial value.
"""
function from_poly(poly_to_bs::AbstractDict{PolyVarT, BasicSymbolic{T}}, poly) where {T}
    partial_pvars = MP.variables(poly)
    vars = SmallV{BasicSymbolic{T}}()
    sizehint!(vars, length(partial_pvars))
    for ppvar in partial_pvars
        var = poly_to_bs[ppvar]
        push!(vars, var)
    end
    return subs_poly(poly, vars)::BasicSymbolic{T}
end

function from_poly_complex(poly_to_bs::AbstractDict{PolyVarT, BasicSymbolic{T}}, poly)::BasicSymbolic{T} where {T}
    partial_pvars = MP.variables(poly)
    vars = SmallV{BasicSymbolic{T}}()
    sizehint!(vars, length(partial_pvars))
    for ppvar in partial_pvars
        var = poly_to_bs[ppvar]
        push!(vars, var)
    end
    return subs_poly_complex(poly, vars)
end

"""
    expand(expr)

Expand expressions by distributing multiplication over addition, e.g.,
`a*(b+c)` becomes `ab+ac`.

Distribution is computed over a sparse multivariate polynomial whose
variables stand in for symbols and non-algebraic subexpressions; the
expanded polynomial is then converted back to a `BasicSymbolic` through
`mul_worker`/`add_worker`.
"""
function expand(expr::BasicSymbolic{T}, recurse = true)::BasicSymbolic{T} where {T}
    iscall(expr) || return expr
    return _retry_widened() do widen
        tab = PackedPolyTable{T}()
        partial_poly = _to_ppoly!(tab, expr, recurse, widen)
        widen && _narrow_ppoly!(partial_poly, _has_bigfloat(expr))
        res = _from_ppoly(tab, partial_poly)
        tab.has_complex_term ? keep_complex_domain(res, symtype(expr)) : res
    end
end
expand(x, _...) = x

## Rational Polynomial form with Div

function simplify_div(d::T)::T where {T <: BasicSymbolic}
    isdiv(d) || return d
    d.simplified && return d
    num, den = simplify_div(d.num, d.den)
    isequal(num, d) && return d
    return simplify_fractions(num) / simplify_fractions(den)
end

function canonicalize_coeffs!(coeffs::Vector{PolyCoeffT})
    for i in eachindex(coeffs)
        v = coeffs[i]
        if safe_isinteger(v)
            # Int64: on 32-bit Julia, `Int` is Int32 and overflows in MP.gcd/content.
            coeffs[i] = Int64(v)
        elseif v isa Complex{<:Rational} && safe_isinteger(real(v)) && safe_isinteger(imag(v))
            coeffs[i] = Complex(Int64(real(v)), Int64(imag(v)))
        end
    end
    return
end
canonicalize_coeffs!(x) = nothing

function _canonicalize_poly(p::MP.AbstractPolynomial)
    coeffs = MP.coefficients(p)
    eltype(coeffs) === PolyCoeffT || return p
    if coeffs isa Vector{PolyCoeffT}
        canonicalize_coeffs!(coeffs)
        return p
    end
    any(c -> safe_isinteger(c) && !(c isa Int64), coeffs) || return p
    new_coeffs = PolyCoeffT[safe_isinteger(c) ? Int64(c) : c for c in coeffs]
    return MP.polynomial(new_coeffs, MP.monomials(p))
end
_canonicalize_poly(x) = x

function _real_if_zero_imag(@nospecialize(c))
    return c isa Complex && _iszero(imag(c)) ? real(c) : c
end

function poly_to_gcd_form(p::PolynomialT)
    all_safe_int = true
    all_integer = true
    all_rat = true
    any_complex = false
    for raw_c in MP.coefficients(p)
        c = _real_if_zero_imag(raw_c)
        if c isa Complex
            all_safe_int = false
            all_integer = false
            all_rat = false
            any_complex = true
            break
        end
        is_safe = safe_isinteger(c)
        # Exact `Integer`s (including BigInt ≥ typemax(Int)) stay on the integer
        # path; `safe_isinteger` alone would demote them to Float64 and lose gcd.
        is_int = is_safe || c isa Integer
        all_safe_int &= is_safe
        all_integer &= is_int
        all_rat &= is_int || c isa Rational
    end
    # Always widen integer/rational coefficients to Int64 / Rational{Int64}.
    # On 32-bit Julia, `Int` is Int32; homogeneous `Integer.(::Vector{Int32})`
    # stays Int32 and then `MP.gcd` / `div_multiple` hits DivideError when
    # content arithmetic overflows (e.g. MomentClosure derivative matching
    # closures going through `simplify` → `simplify_fractions`).
    # `safe_isinteger` bounds the Int64 path by `typemax(Int)`; larger exact
    # integers (and arbitrarily large `Rational`s) use promote_type with an
    # Int64 / Rational{Int64} floor instead of demoting to Float64.
    cs = if all_safe_int
        Int64[Int64(_real_if_zero_imag(c)) for c in MP.coefficients(p)]
    elseif all_integer
        is = map(c -> (r = _real_if_zero_imag(c); r isa Integer ? r : Int64(r)), MP.coefficients(p))
        convert(Vector{mapreduce(typeof, promote_type, is; init = Int64)}, is)
    elseif all_rat
        rs = map(c -> (r = _real_if_zero_imag(c); r isa Rational ? r : rationalize(r)), MP.coefficients(p))
        convert(Vector{mapreduce(typeof, promote_type, rs; init = Rational{Int64})}, rs)
    elseif any_complex
        map(complex ∘ float, MP.coefficients(p))
    else
        map(float ∘ _real_if_zero_imag, MP.coefficients(p))
    end
    # `map` can still leave an abstract eltype for heterogeneous floats;
    # narrow to a concrete eltype when needed (gcd requires it).
    if !isconcretetype(eltype(cs))
        T = isempty(cs) ? (
                all_safe_int ? Int64 : all_integer ? BigInt :
                all_rat ? Rational{Int64} :
                any_complex ? ComplexF64 : Float64
            ) :
            mapreduce(typeof, promote_type, cs)
        cs = Vector{T}(cs)
    end
    return MP.polynomial(cs, monomials_of(p))
end

function safe_gcd(p1::Union{PolyVarT, PolynomialT}, p2::Union{PolyVarT, PolynomialT})
    if p1 isa PolyVarT && p2 isa PolyVarT
        return gcd(p1, p2)
    elseif p1 isa PolyVarT && p2 isa PolynomialT
        return gcd(p1, poly_to_gcd_form(p2))
    elseif p1 isa PolynomialT && p2 isa PolyVarT
        return gcd(poly_to_gcd_form(p1), p2)
    elseif p1 isa PolynomialT && p2 isa PolynomialT
        return gcd(poly_to_gcd_form(p1), poly_to_gcd_form(p2))
    end
end

const _ExactCoeff = Union{Integer, Rational, Complex{<:Union{Integer, Rational}}}

function _big_exact_poly(p)
    p = MP.polynomial(p)
    return MP.polynomial(_widen_coeff.(MP.coefficients(p)), MP.monomials(p))
end

"""
    _is_multiple(p, g, q)

Whether `p == q * g` exactly, checked in `BigInt` arithmetic so that Int64
wrap-around cannot hide a remainder. Polynomials with inexact coefficients are
not checked and always return `true`.
"""
function _is_multiple(p, g, q)
    T = promote_type(map(x -> eltype(MP.coefficients(MP.polynomial(x))), (p, g, q))...)
    T <: _ExactCoeff || return true
    return iszero(_big_exact_poly(p) - _big_exact_poly(q) * _big_exact_poly(g))
end

# MultivariatePolynomials 0.6's single-term `div_multiple(f, g)` rejects
# zero-exponent variables in `g` that are absent from `variables(f)`.
function _strip_zero_exp_vars(g)
    g isa MP.AbstractPolynomial && MP.nterms(g) == 1 || return g
    lt = MP.leading_term(g)
    m = MP.monomial(lt)
    exps = MP.exponents(m)
    all(!iszero, exps) && return g
    vars = MP.variables(m)
    nz = findall(!iszero, exps)
    m_clean = isempty(nz) ? MP.constant_monomial(MonomialT) : MP.monomial(vars[nz], exps[nz])
    return MP.polynomial([MP.coefficient(lt)], [m_clean])
end

function _checked_cancel(p1, p2, g)
    # Building a polynomial of unknown coefficient type infers through generic arithmetic,
    # which packages with their own number types extend.
    g = invokelatest(_strip_zero_exp_vars, g)
    # MP.gcd can treat a tiny polynomial as zero and return a non-divisor.
    if MP.nterms(g) == 1
        m = MP.leading_monomial(g)
        all(t -> MP.divides(m, t), MP.monomials(p1)) || return nothing
        all(t -> MP.divides(m, t), MP.monomials(p2)) || return nothing
    end
    q1 = iszero(p1) ? zero(p1) : MP.div_multiple(p1, g)
    q2 = iszero(p2) ? zero(p2) : MP.div_multiple(p2, g)
    return _is_multiple(p1, g, q1) && _is_multiple(p2, g, q2) ? (q1, q2) : nothing
end

function _big_checked_cancel(p1, p2)
    b1, b2 = _big_exact_poly(p1), _big_exact_poly(p2)
    g = gcd(b1, b2)
    isone(g) && return nothing
    qs = _checked_cancel(b1, b2, g)
    qs === nothing && return nothing
    return _narrow_coeffs(qs[1], false), _narrow_coeffs(qs[2], false)
end

_overflow_prone(p) = eltype(MP.coefficients(MP.polynomial(p))) <: Union{Int64, Rational{Int64}}

# Heuristic from the Hadamard bound `‖p1‖^deg(p2) * ‖p2‖^deg(p1)` on subresultant
# coefficients; products of two such values must stay below `typemax(Int64)`.
function _int_gcd_may_overflow(p1, p2)
    lognorm(p) = log2(sum(c -> float(abs(c))^2, MP.coefficients(MP.polynomial(p)); init = 1.0)) / 2
    return MP.maxdegree(p2) * lognorm(p1) + MP.maxdegree(p1) * lognorm(p2) > 31
end

function simplify_div(num::BasicSymbolic{T}, den::BasicSymbolic{T}) where {T <: SymVariant}
    return _retry_widened(widen -> _simplify_div(num, den, widen))
end

has_nonzero_imag(::PolyVarT) = false
function has_nonzero_imag(p::MP.AbstractPolynomial)
    return any(c -> c isa Complex && !_iszero(imag(c)), MP.coefficients(p))
end

all_exact_coeffs(::PolyVarT) = true
function all_exact_coeffs(p::MP.AbstractPolynomial)
    return all(c -> c isa _ExactCoeff, MP.coefficients(p))
end

lift_complex_poly(p::PolyVarT, ::PolyVarT) = p
function lift_complex_poly(p::PolynomialT, ivar::PolyVarT)
    coeffs = PolyCoeffT[]
    monos = MonomialT[]
    for term in MP.terms(p)
        c = MP.coefficient(term)
        m = MP.monomial(term)
        rc = normalize_real_coeff(real(c))
        ic = normalize_real_coeff(imag(c))
        if !_iszero(rc)
            push!(coeffs, rc)
            push!(monos, m)
        end
        if !_iszero(ic)
            push!(coeffs, ic)
            push!(monos, m * ivar)
        end
    end
    isempty(coeffs) && return zeropoly()
    return MP.polynomial(coeffs, monos)
end

function unlift_complex_poly(p::PolyVarT, ivar::PolyVarT)
    p == ivar && return MP.polynomial(PolyCoeffT[Complex(0, 1)], [MP.constant_monomial(MonomialT)])
    return p
end
function unlift_complex_poly(p::MP.AbstractPolynomial, ivar::PolyVarT)
    iszero(p) && return zeropoly()
    ivar in MP.variables(p) || return p
    coeffs = PolyCoeffT[]
    monos = MonomialT[]
    for term in MP.terms(p)
        c = MP.coefficient(term)
        m = MP.monomial(term)
        e = MP.degree(m, ivar)
        r = e & 3
        c_new = r == 0 ? c : r == 1 ? Complex(zero(c), c) : r == 2 ? -c : Complex(zero(c), -c)
        vs = MP.variables(m)
        es = MP.exponents(m)
        keep_vs = PolyVarT[]
        keep_es = Int[]
        for (v, ex) in zip(vs, es)
            (v == ivar || iszero(ex)) && continue
            push!(keep_vs, v)
            push!(keep_es, ex)
        end
        m_new = isempty(keep_vs) ? MP.constant_monomial(MonomialT) : MP.monomial(keep_vs, keep_es)
        push!(coeffs, c_new)
        push!(monos, m_new)
    end
    return MP.polynomial(coeffs, monos)
end

function cancel_gcd_polys(p1, p2)
    # `factor` is computed on `poly_to_gcd_form` conversions, so the partial
    # polynomials must use matching concrete coefficient types; otherwise
    # `div_multiple` mixes e.g. `Rational{BigInt}` and `Rational{Int64}`
    # coefficients and hits unimplemented MutableArithmetics buffered paths.
    g1 = p1 isa PolynomialT ? poly_to_gcd_form(p1) : p1
    g2 = p2 isa PolynomialT ? poly_to_gcd_form(p2) : p2
    # Int64 gcd arithmetic wraps on overflow and returns a non-divisor, a
    # spurious 1, or throws, so such cases use BigInt coefficients instead.
    if _overflow_prone(g1) && _overflow_prone(g2) && _int_gcd_may_overflow(g1, g2)
        return _big_checked_cancel(g1, g2)
    end
    # On Julia 1.12 `gcd` broadcasts over exponents in a way that any package adding an
    # integer type invalidates.
    factor = invokelatest(safe_gcd, p1, p2)
    isone(factor) && return nothing
    qs = _checked_cancel(g1, g2, factor)
    if qs === nothing && _overflow_prone(factor)
        return _big_checked_cancel(g1, g2)
    end
    return qs
end

function _simplify_div(
        num::BasicSymbolic{T}, den::BasicSymbolic{T}, widen::Bool,
        lowering::ComplexLowering = ComplexLowering(true),
    ) where {T <: SymVariant}
    poly_to_bs = Dict{PolyVarT, BasicSymbolic{T}}()
    bs_to_poly = Dict{BasicSymbolic{T}, PolyVarT}()
    partial_poly1 = _to_poly!(poly_to_bs, bs_to_poly, num, false, widen, lowering)
    partial_poly2 = _to_poly!(poly_to_bs, bs_to_poly, den, false, widen, lowering)
    qs = nothing
    lifted = (has_nonzero_imag(partial_poly1) || has_nonzero_imag(partial_poly2)) &&
        all_exact_coeffs(partial_poly1) && all_exact_coeffs(partial_poly2)
    if lifted
        l1 = lift_complex_poly(partial_poly1, IMAG_POLYVAR)
        l2 = lift_complex_poly(partial_poly2, IMAG_POLYVAR)
        lqs = cancel_gcd_polys(l1, l2)
        if lqs !== nothing
            qs = (
                unlift_complex_poly(lqs[1], IMAG_POLYVAR),
                unlift_complex_poly(lqs[2], IMAG_POLYVAR),
            )
        end
    end
    if qs === nothing && !(lifted && lowering.used)
        qs = cancel_gcd_polys(partial_poly1, partial_poly2)
    end
    if qs === nothing
        # Using `im^2 == -1` can hide a common factor that contains a `complex` term.
        lowering.used && return _simplify_div(num, den, widen, ComplexLowering(false))
        return num, den
    end
    partial_poly1, partial_poly2 = qs
    partial_poly1 = _canonicalize_poly(partial_poly1)
    partial_poly2 = _canonicalize_poly(partial_poly2)
    if widen
        keep_big = _has_bigfloat(num) || _has_bigfloat(den)
        partial_poly1 = _narrow_coeffs(partial_poly1, keep_big)
        partial_poly2 = _narrow_coeffs(partial_poly2, keep_big)
    end
    if lowering.used
        new_num = from_poly_complex(poly_to_bs, partial_poly1)
        new_den = from_poly_complex(poly_to_bs, partial_poly2)
        # A complex denominator can cancel the complex part of the numerator, a real one cannot.
        symtype(den) <: Real && (new_num = keep_complex_domain(new_num, symtype(num)))
        return new_num, new_den
    end
    return from_poly(poly_to_bs, partial_poly1), from_poly(poly_to_bs, partial_poly2)
end

"""
    quick_cancel(d)

Cancel out matching factors from numerator and denominator.
This is not as effective as `simplify_fractions`, for example,
it wouldn't simplify `(x^2 + 15 -  8x)  / (x - 5)` to `(x - 3)`.
But it will simplify `(x - 5)^2*(x - 3) / (x - 5)` to `(x - 5)*(x - 3)`.
Has optimized processes for `Mul` and `Pow` terms.
"""
quick_cancel(d) = d
function quick_cancel(d::BasicSymbolic{T})::BasicSymbolic{T} where {T}
    iscall(d) || return d
    op = operation(d)
    if op === (^)
        base, exp = arguments(d)
        isconst(base) && return d
        isdiv(base) || return d
        num, den = quick_cancel(base.num, base.den)
        return Div{T}(num^exp, den^exp, false; type = symtype(d))
    elseif op === (/)
        num, den = arguments(d)
        num, den = quick_cancel(num, den)
        return Div{T}(num, den, false; type = symtype(d))
    else
        return d
    end
end

function quick_cancel(x::S, y::S)::Tuple{S, S} where {T <: SymVariant, S <: BasicSymbolic{T}}
    isequal(x, y) && return one_of_vartype(T), one_of_vartype(T)
    opx = iscall(x) ? operation(x) : nothing
    opy = iscall(y) ? operation(y) : nothing
    icx = isconst(x)
    icy = isconst(y)
    if opx === (^) && opy === (^)
        return quick_powpow(x, y)
    elseif opx === (*) && opy === (^)
        return quick_mulpow(x, y)
    elseif opx === (^) && opy === (*)
        return reverse(quick_mulpow(y, x))
    elseif opx === (*) && opy === (*)
        return quick_mulmul(x, y)
    elseif opx === (^) && !icy
        return quick_pow(x, y)
    elseif opy === (^) && !icx
        return reverse(quick_pow(y, x))
    elseif opx === (*) && !icy
        return quick_mul(x, y)
    elseif opy === (*) && !icx
        return reverse(quick_mul(y, x))
    else
        return x, y
    end
end

# ispow(x) case
function quick_pow(x::S, y::S)::Tuple{S, S} where {T <: SymVariant, S <: BasicSymbolic{T}}
    base, exp = arguments(x)
    exp = unwrap_const(exp)
    exp isa Real || return (x, y)
    return isequal(base, y) && 1 <= exp ? (base^(exp - 1), one_of_vartype(T)) : (x, y)
end

# Double Pow case
function quick_powpow(x::S, y::S)::Tuple{S, S} where {T <: SymVariant, S <: BasicSymbolic{T}}
    base1, exp1 = arguments(x)
    base2, exp2 = arguments(y)
    isequal(base1, base2) || return x, y
    exp1 = unwrap_const(exp1)
    exp2 = unwrap_const(exp2)
    !(exp1 isa Number && exp2 isa Number) && return (x, y)
    if exp1 == exp2
        return one_of_vartype(T), one_of_vartype(T)
    elseif !(exp1 isa Real && exp2 isa Real)
        return (x, y)
    elseif exp2 < exp1
        return base1^(exp1 - exp2), one_of_vartype(T)
    else # exp1 < exp2
        return one_of_vartype(T), base2^(exp2 - exp1)
    end
end

# ismul(x)
function quick_mul(x::S, y::S)::Tuple{S, S} where {T <: SymVariant, S <: BasicSymbolic{T}}
    yy = BSImpl.Term{T}(^, ArgsT{T}((y, one_of_vartype(T))); type = symtype(y))
    newx, newy = quick_mulpow(x, yy)
    return isequal(newy, yy) ? (x, y) : (newx, newy)
end

# mul, pow case
function quick_mulpow(x::S, y::S)::Tuple{S, S} where {T <: SymVariant, S <: BasicSymbolic{T}}
    base, exp = arguments(y)
    exp = unwrap_const(exp)
    exp isa Number || return (x, y)
    args = parent(arguments(x))
    idx = 0
    argbase = argexp = nothing
    @union_split_smallvec args begin
        for (i, arg) in enumerate(args)
            if isequal(arg, base)
                idx = i
                argbase = arg
                argexp = 1
                break
            end

            if iscall(arg) && operation(arg) === (^) && isequal(arguments(arg)[1], base)
                idx = i
                argbase, argexp = arguments(arg)
                break
            end
        end
    end
    iszero(idx) && return x, y
    argexp = unwrap_const(argexp)
    argexp isa Number || return x, y
    if argexp != exp && !(argexp isa Real && exp isa Real)
        return x, y
    end
    # cheat by mutating `args` to avoid allocating
    oldval = args[idx]
    if argexp == exp
        args[idx] = one_of_vartype(T)
        result = mul_worker(T, args), one_of_vartype(T)
    elseif exp < argexp
        args[idx] = argbase^(argexp - exp)
        result = mul_worker(T, args), one_of_vartype(T)
    else
        args[idx] = one_of_vartype(T)
        result = mul_worker(T, args), base^(exp - argexp)
    end
    args[idx] = oldval
    return result
end

# Paired linear scan over two sorted VecDicts computing the cancellation of
# common factors: keys present in only one side pass through; for shared keys the
# exponent difference goes to the side with the larger exponent (dropped entirely
# when equal). Returns `nothing` when no key is shared, else the two reduced
# dicts.
function _mul_cancel_scan(d1::ACDict{T}, d2::ACDict{T}) where {T}
    K = BasicSymbolic{T}
    na = length(d1)
    nb = length(d2)
    ah = d1.keyhashes
    ak = d1.keys
    av = d1.vals
    bh = d2.keyhashes
    bk = d2.keys
    bv = d2.vals
    h1 = Vector{UInt}(undef, na)
    k1 = Vector{K}(undef, na)
    v1 = Vector{Number}(undef, na)
    h2 = Vector{UInt}(undef, nb)
    k2 = Vector{K}(undef, nb)
    v2 = Vector{Number}(undef, nb)
    i = 1
    j = 1
    o1 = 0
    o2 = 0
    shared = false
    @inbounds while i <= na && j <= nb
        ha = ah[i]
        hb = bh[j]
        if ha < hb
            o1 += 1
            h1[o1] = ha
            k1[o1] = ak[i]
            v1[o1] = av[i]
            i += 1
        elseif hb < ha
            o2 += 1
            h2[o2] = hb
            k2[o2] = bk[j]
            v2[o2] = bv[j]
            j += 1
        else
            # equal hashes: cancel pairwise across the two tie runs. Runs are
            # practically always length 1; the general case matches each d1 key
            # against the first unmatched equal d2 key in the run.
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
            runlen1 = iend - i
            runlen2 = jend - jstart
            if runlen1 == 1 && runlen2 == 1
                ka = ak[i]
                kb = bk[jstart]
                if ka === kb || _vecdict_isequal(ka, kb)
                    va = av[i]
                    vb = bv[jstart]
                    if va isa Real && vb isa Real
                        shared = true
                        if (vb < va)::Bool
                            o1 += 1
                            h1[o1] = h
                            k1[o1] = ka
                            v1[o1] = va - vb
                        elseif (va < vb)::Bool
                            o2 += 1
                            h2[o2] = h
                            k2[o2] = kb
                            v2[o2] = vb - va
                        end
                    elseif va == vb
                        shared = true
                    else
                        o1 += 1
                        h1[o1] = h
                        k1[o1] = ka
                        v1[o1] = va
                        o2 += 1
                        h2[o2] = h
                        k2[o2] = kb
                        v2[o2] = vb
                    end
                else
                    # distinct keys sharing a hash: neither cancels
                    o1 += 1
                    h1[o1] = h
                    k1[o1] = ka
                    v1[o1] = av[i]
                    o2 += 1
                    h2[o2] = h
                    k2[o2] = kb
                    v2[o2] = bv[jstart]
                end
                i += 1
                j = jend
                continue
            end
            # multi-element tie runs: multiset matching
            bmatched = falses(runlen2)
            while i < iend
                ka = ak[i]
                va = av[i]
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
                    vb = bv[matchj]
                    if va isa Real && vb isa Real
                        shared = true
                        if (vb < va)::Bool
                            o1 += 1
                            h1[o1] = h
                            k1[o1] = ka
                            v1[o1] = va - vb
                        elseif (va < vb)::Bool
                            o2 += 1
                            h2[o2] = h
                            k2[o2] = ka
                            v2[o2] = vb - va
                        end
                    elseif va == vb
                        shared = true
                    else
                        o1 += 1
                        h1[o1] = h
                        k1[o1] = ka
                        v1[o1] = va
                        o2 += 1
                        h2[o2] = h
                        k2[o2] = bk[matchj]
                        v2[o2] = vb
                    end
                else
                    o1 += 1
                    h1[o1] = h
                    k1[o1] = ka
                    v1[o1] = va
                end
                i += 1
            end
            for jj in jstart:(jend - 1)
                bmatched[jj - jstart + 1] && continue
                o2 += 1
                h2[o2] = h
                k2[o2] = bk[jj]
                v2[o2] = bv[jj]
            end
            j = jend
        end
    end
    shared || return nothing
    @inbounds while i <= na
        o1 += 1
        h1[o1] = ah[i]
        k1[o1] = ak[i]
        v1[o1] = av[i]
        i += 1
    end
    @inbounds while j <= nb
        o2 += 1
        h2[o2] = bh[j]
        k2[o2] = bk[j]
        v2[o2] = bv[j]
        j += 1
    end
    resize!(h1, o1)
    resize!(k1, o1)
    resize!(v1, o1)
    resize!(h2, o2)
    resize!(k2, o2)
    resize!(v2, o2)
    return (VecDict{K, Number}(h1, k1, v1), VecDict{K, Number}(h2, k2, v2))
end

# Double mul case
function quick_mulmul(x::S, y::S)::Tuple{S, S} where {T <: SymVariant, S <: BasicSymbolic{T}}
    return @match (x, y) begin
        (BSImpl.AddMul(; coeff = c1, dict = d1, type = t1, shape = s1, variant = vr1), BSImpl.AddMul(; coeff = c2, dict = d2, type = t2, shape = s2, variant = vr2)) => begin
            cancelled = _mul_cancel_scan(d1, d2)
            cancelled === nothing && return x, y
            newd1, newd2 = cancelled
            xx = Mul{T}(c1, newd1; type = t1, shape = s1)
            yy = Mul{T}(c2, newd2; type = t2, shape = s2)

            return xx, yy
        end
        # Not `_unreachable` since `adjoint(vec) * vec` can end up here, and we just want
        # to ignore it.
        _ => (x, y)
    end
end

function add_with_div(x::BasicSymbolic{T})::BasicSymbolic{T} where {T}
    (!iscall(x) || operation(x) !== (+)) && return x
    aa = parent(arguments(x))
    !any(isdiv, aa) && return x # no rewrite necessary

    # find and multiply all denominators
    dens = ArgsT{T}()
    for a in aa
        isdiv(a) || continue
        push!(dens, a.den)
    end
    type = symtype(x)
    den = mul_worker(T, dens)

    # add all numerators
    div_idx = 1
    nums = ArgsT{T}()
    for a in aa
        # if it is a division, we don't want to multiply the numerator by
        # its own denominator, so temporarily overwrite the index in `dens`
        # that is the denominator of this term (tracked by `div_idx`), multiply
        # and voila! numerator. Remember to reset `dens` at the end.
        if isdiv(a)
            _den = dens[div_idx]
            dens[div_idx] = a.num
            _num = mul_worker(T, dens)
            dens[div_idx] = _den
            div_idx += 1
        else
            _num = den * a
        end
        push!(nums, _num)
    end
    num = add_worker(T, nums)

    num, den = quick_cancel(num, den)
    return num / den
end

const FRAC_SIMPLIFIER = Rewriters.Postwalk(simplify_div ∘ quick_cancel) ∘ Rewriters.Postwalk(add_with_div)
const QUICK_CANCELER = Rewriters.Postwalk(quick_cancel)

"""
    simplify_fractions(x; polyform=false)

Find `Div` nodes and simplify them by cancelling a set of factors of numerators
and denominators.
"""
function simplify_fractions(x::BasicSymbolic{T})::BasicSymbolic{T} where {T}

    x = QUICK_CANCELER(x)

    !needs_div_rules(x) && return x

    return FRAC_SIMPLIFIER(x)
end
simplify_fractions(x) = x

const FRACTION_FLATTENER = Rewriters.Fixpoint(Rewriters.Postwalk(add_with_div))

"""
    flatten_fractions(x)

Flatten nested fractions that are added together.

```julia-repl
julia> flatten_fractions((1+(1+1/a)/a)/a)
(1 + a + a^2) / (a^3)
```
"""
function flatten_fractions(x::BasicSymbolic{T})::BasicSymbolic{T} where {T}
    return FRACTION_FLATTENER(x)
end

function fraction_iszero(x)
    !iscall(x) && return _iszero(x)
    ff = flatten_fractions(x)
    # fast path and then slow path
    return (
        any(_iszero, numerators(ff)) ||
            any(_iszero ∘ expand, numerators(ff))
    )::Bool
end

function fraction_isone(x)
    !iscall(x) && return _isone(x)
    return _isone(simplify_fractions(flatten_fractions(x)))
end

function needs_div_rules(x)
    return (isdiv(x) && !(unwrap_const(x.num) isa Number) && !(unwrap_const(x.den) isa Number)) ||
        (iscall(x) && operation(x) === (+) && count(has_div, arguments(x)) > 1) ||
        (iscall(x) && any(needs_div_rules(arg) for arg in arguments(x)))
end

function has_div(x)
    return isdiv(x) || (iscall(x) && any(has_div(arg) for arg in arguments(x)))
end
