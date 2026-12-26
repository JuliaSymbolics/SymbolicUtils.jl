const NonTreeSym = Union{BasicSymbolic{SymReal}, BasicSymbolic{SafeReal}}

import Base: (+), (-), (*), (//), (/), (\), (^)

const _NumericOrArrNumeric = Union{Number, AbstractArray{<:Number}}
const _RatOrArrRat = Union{Rat, AbstractArray{<:Rat}}

macro __generate_numeric_or_arrrnumeric_type()
    expr = Expr(:if)
    cur_expr = expr
    for T in (
            Number, Real, Complex{Real},
            Vector{Number}, Vector{Real}, Vector{Complex{Real}},
            Matrix{Number}, Matrix{Real}, Matrix{Complex{Real}},
        )
        push!(cur_expr.args, :(S === $T))
        push!(cur_expr.args, true)
        new_expr = Expr(:elseif)
        push!(cur_expr.args, new_expr)
        cur_expr = new_expr
    end

    i = 0

    N = length(SCALARS)
    for t1 in SCALARS
        for T in [t1, Vector{t1}, Matrix{t1}, LinearAlgebra.UniformScaling{t1}]
            i += 1
            push!(cur_expr.args, :(S === $T))
            push!(cur_expr.args, true)
            i == 4N && continue
            new_expr = Expr(:elseif)
            push!(cur_expr.args, new_expr)
            cur_expr = new_expr
        end
    end
    push!(cur_expr.args, :(S <: _NumericOrArrNumeric))

    return esc(expr)
end

function _numeric_or_arrnumeric_type(@nospecialize(S::TypeT))
    return @__generate_numeric_or_arrrnumeric_type
end

function _numeric_or_arrnumeric_symtype(x)
    return if x isa Array{<:BasicSymbolic}
        all(_numeric_or_arrnumeric_symtype, x)
    else
        _numeric_or_arrnumeric_type(symtype(x))
    end
end

macro __generate_rational_or_arrrational_type()
    expr = Expr(:if)
    cur_expr = expr
    i = 0
    N = length(SCALARS)
    for t1 in SCALARS
        for T in [t1, Vector{t1}, Matrix{t1}, LinearAlgebra.UniformScaling{t1}]
            i += 1
            push!(cur_expr.args, :(S === $T))
            push!(cur_expr.args, t1 <: Rat)
            i == 4N && continue
            new_expr = Expr(:elseif)
            push!(cur_expr.args, new_expr)
            cur_expr = new_expr
        end
    end
    push!(cur_expr.args, :(S <: _RatOrArrRat))
    return esc(expr)
end

function _rational_or_arrrational_type(@nospecialize(S::TypeT))
    return @__generate_rational_or_arrrational_type
end

function _rational_or_arrrational_symtype(x)
    return if x isa Array{<:BasicSymbolic}
        all(_rational_or_arrrational_symtype, x)
    else
        _rational_or_arrrational_type(symtype(x))
    end
end

"""
    Operator

Abstract supertype for symbolic callable operators. An operator is treated as an
atomic function-like object by expression traversal and supplies its own symbolic
type and shape promotion through `promote_symtype` and `promote_shape`.

Developer implementations should subtype `Operator` and define those promotion
methods before constructing operator terms.
"""
abstract type Operator end
promote_shape(::Operator, @nospecialize(shx::ShapeT)) = shx
promote_symtype(::Operator, ::Type{T}) where {T} = T
