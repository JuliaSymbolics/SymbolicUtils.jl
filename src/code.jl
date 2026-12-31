"""
$(DocStringExtensions.README)

Developer-facing intermediate-representation and code-generation helpers for
SymbolicUtils. The public names in this module are stable extension points for
packages that generate code from symbolic expressions; ordinary callers should
prefer `SymbolicUtils.build_function`-style high-level APIs.
"""
module Code

import StaticArraysCore, SparseArrays, LinearAlgebra, NaNMath, SpecialFunctions,
    DocStringExtensions
using SciMLPublic: @public
using StaticArraysCore: MArray, SArray
using SparseArrays: AbstractSparseArray, SparseMatrixCSC, SparseVector, findnz, issparse, sparse
using LinearAlgebra: Adjoint, Transpose, UpperTriangular
using SpecialFunctions: lgamma
using DocStringExtensions: SIGNATURES, TYPEDEF, TYPEDFIELDS, TYPEDSIGNATURES

export toexpr, Assignment, (←), Let, Func, DestructuredArgs, LiteralExpr,
    SetArray, MakeArray, MakeSparseArray, MakeTuple, AtIndex,
    SpawnFetch, Multithreaded, ForLoop, cse,
    symFunc, symAssignment, symLet, symDestructuredArgs

export OptimizationRule, substitute_in_ir, apply_optimization_rules

import ..SymbolicUtils
import ..SymbolicUtils.Rewriters
import SymbolicUtils: @matchable, BasicSymbolic, Sym, Term, iscall, operation, arguments, issym,
    symtype, sorted_arguments, term, maketerm, unwrap_const,
    ArgsT, Const, SymVariant, _is_array_of_symbolics,
    ArrayOp, ROArgsT, shape, Unknown, ShapeVecT, BSImpl,
    search_variables!, _is_index_variable, RangesT, IDXS_SYM, is_array_shape,
    symtype, vartype, add_worker, search_variables!, @union_split_smallvec,
    ArrayMaker, TypeT, ShapeT, SymReal, SafeReal, TreeReal, _unreachable, unwrap,
    AddMulVariant, _isone, Fill, IRStructure, populate_ir!, FnType,
    ifelse_branching
using Moshi.Match: @match
import TaskLocalValues: TaskLocalValue
import Graphs
using OrderedCollections: OrderedSet

##== state management ==##

struct NameState
    rewrites::Dict{Any, Any}
end
NameState() = NameState(Dict{Any, Any}())
function union_rewrites!(n, ts)
    for t in ts
        n[t] = Symbol(string(t)::String)
    end
    return
end

"""
    LazyState()

Lazily initialized rewrite state used while generating code from a symbolic
expression. The state exposes the same rewrite dictionary interface as
`NameState` after its first access.
"""
struct LazyState
    ref::Ref{Any}
end
LazyState() = LazyState(Ref{Any}(nothing))

function Base.get(st::LazyState)
    s = getfield(st, :ref)[]
    return s === nothing ? getfield(st, :ref)[] = NameState() : s
end

@inline Base.getproperty(st::LazyState, f::Symbol) = f == :symbolify ? getproperty(st, :rewrites) : getproperty(get(st), f)

##========================##

"""
The rewrite key used in conjunction with [`SymbolicUtils.Code.with_allocator`](@ref) to
store user-provided allocators.
"""
const ALLOCATOR_REWRITES_KEY = :__internal_allocator

"""
    $TYPEDSIGNATURES

Get the allocator to use for a symbolic expression. If the rewrite rules contain
an entry for `ALLOCATOR_REWRITES_KEY`, will return that value and erase the rule
(since allocators cannot be reused). Otherwise, returns `default`.
"""
function get_allocator!(state::Union{NameState, LazyState}, @nospecialize(default))
    result = get(state.rewrites, ALLOCATOR_REWRITES_KEY, default)
    delete!(state.rewrites, ALLOCATOR_REWRITES_KEY)
    return result
end

function add_allocator!(state::Union{NameState, LazyState}, @nospecialize(alloc))
    old_allocator = get(state.rewrites, ALLOCATOR_REWRITES_KEY, nothing)
    state.rewrites[ALLOCATOR_REWRITES_KEY] = alloc
    return old_allocator
end

function reset_allocator!(state::Union{NameState, LazyState}, @nospecialize(old_alloc))
    if old_alloc === nothing
        delete!(state.rewrites, ALLOCATOR_REWRITES_KEY)
    else
        state.rewrites[ALLOCATOR_REWRITES_KEY] = old_alloc
    end
    return nothing
end

@noinline function throw_bad_allocator()
    throw(ArgumentError("`with_allocator` can only be used on `array_literal`, `@arrayop` and `@makearray` expressions."))
end

"""
    supports_with_allocator(ex::BasicSymbolic)

    Return `true` when `ex` is an allocating symbolic expression accepted by
    [`with_allocator`](@ref). The supported forms are `array_literal`,
    `SymbolicUtils.@arrayop`, and `SymbolicUtils.@makearray`, including array
    operations backed by `Fill`.
"""
function supports_with_allocator(ex::BasicSymbolic{T}) where {T}
    return @match ex begin
        BSImpl.Term(; f) && if f === SymbolicUtils.array_literal end => true
        BSImpl.ArrayOp(; term, shape) => if term === nothing && is_array_shape(shape)
            true
        else
            @match term begin
                BSImpl.Term(; f) => f isa Fill
                _ => false
            end
        end
        BSImpl.ArrayMaker() => true
        _ => false
    end
end

"""
    $TYPEDSIGNATURES

Associate an allocating expression with an allocator. Expressions such as
[`SymbolicUtils.@arrayop`](@ref), [`SymbolicUtils.@makearray`](@ref), and
[`SymbolicUtils.array_literal`](@ref) need to allocate an array
for their results. By default, the generated code will allocate an array using any method it
deems appropriate (such as `zeros`). To use a specific allocation method, or perhaps provide
a preallocated array of the appropriate size and `eltype`, `with_allocator` can be used.
The first argument is an allocator (API described below), and the second argument is
an expression which allocates an array. The array allocation will use the provided allocator.
Note that this only applies to immediate next allocation in `ex`. For example, an
`array_literal` containing an `@arrayop` has two allocations. `with_allocator` on the
outer `array_literal` will only control the allocation used for `array_literal`, and not
`@arrayop`. Each allocating expression needs its own `with_allocator`.

# Allocator API

The API for the allocator is relatively simple. It should be a callable accepting an
`NTuple{N, Int}` indicating the size of the required array, and returning an array of the
appropriate `eltype` and indicated size. The array should be mutable, allowing `setindex!`.

Note that the `eltype` of the array is not provided, and is the responsibility of the
allocator to identify. This is intentional, since figuring this out ahead of time can be
prohibitively expensive. For example, to obtain a value representing the `eltype` of an
`@arrayop` can require running the entire set of reduction loops. The `symtype` of the
expression is also typically very wide - it is usually a type like `Real` or `Number`. The
provider of the allocator typically has more information about the required `eltype`, since
they know how the expression is involved in the larger code, where the arguments come from,
and the concrete types of the buffers.
"""
function with_allocator(@nospecialize(alloc), ex::BasicSymbolic{T}) where {T}
    supports_with_allocator(ex) || throw_bad_allocator()

    return BSImpl.Term{T}(
        with_allocator, ArgsT{T}((BSImpl.Const{T}(alloc), ex));
        type = symtype(ex), shape = shape(ex)
    )
end

SymbolicUtils.scalarization_function(::typeof(with_allocator)) = _with_allocator_scalarize

function _with_allocator_scalarize(::typeof(with_allocator), ex::BasicSymbolic{T}, ::Val{toplevel}) where {T, toplevel}
    args = arguments(ex)
    return SymbolicUtils.scalarize(args[2], Val{toplevel}())
end

SymbolicUtils.promote_symtype(::typeof(with_allocator), ::TypeT, T::TypeT) = T
function SymbolicUtils.promote_shape(::typeof(with_allocator), _sh::ShapeT, sh::ShapeT)
    @nospecialize _sh sh
    return sh
end

abstract type CodegenPrimitive end

function manual_dispatch_toexpr(@nospecialize(x), st)
    return if x isa BasicSymbolic{SymReal}
        toexpr(x, st)
    elseif x isa Vector{BasicSymbolic{SymReal}}
        toexpr(x, st)
    elseif x isa Matrix{BasicSymbolic{SymReal}}
        toexpr(x, st)
    elseif x isa Symbol
        toexpr(x, st)
    elseif x isa Expr
        toexpr(x, st)
    elseif x isa Let
        toexpr(x, st)
    elseif x isa Assignment
        toexpr(x, st)
    elseif x isa DestructuredArgs
        toexpr(x, st)
    elseif x isa MakeArray
        toexpr(x, st)
    elseif x isa SetArray
        toexpr(x, st)
    elseif x isa SetArray
        toexpr(x, st)
    else
        toexpr(x, st)
    end
end

"""
    toexpr(ex, [st,])

Convert a symbolic expression into an `Expr`, suitable to be passed into `eval`.

For example,

```julia-repl
julia> @syms a b
(a, b)

julia> toexpr(a+b)
:((+)(a, b))

julia> toexpr(a+b) |> dump
Expr
  head: Symbol call
  args: Array{Any}((3,))
    1: + (function of type typeof(+))
    2: Symbol a
    3: Symbol b
```

Note that the function is an actual function object.

For more complex expressions, see other code-related combinators,

Namely `Assignment`, `Let`, `Func`, `SetArray`, `MakeArray`, `MakeSparseArray` and
`MakeTuple`.

To make your own type convertible to Expr using `toexpr` define `toexpr(x, st)` and
forward the state `st` in internal calls to `toexpr`. `st` is state used to know
when to leave something like `y(t)` as it is or when to make it `var"y(t)"`. E.g.
when `y(t)` is itself the argument of a function rather than `y`.

"""
toexpr(x) = toexpr(x, LazyState())

@matchable struct Assignment <: CodegenPrimitive
    lhs
    rhs
end

"""
    Assignment(lhs, rhs)

An assignment expression. Shorthand `lhs ← rhs` (`\\leftarrow`)
"""
Assignment

function search_variables!(buffer, asg::Assignment; kw...)
    lhs = asg.lhs
    rhs = asg.rhs
    if lhs isa BasicSymbolic{SymReal}
        search_variables!(buffer, lhs; kw...)
    elseif lhs isa BasicSymbolic{SafeReal}
        search_variables!(buffer, lhs; kw...)
    elseif lhs isa BasicSymbolic{TreeReal}
        search_variables!(buffer, lhs; kw...)
    elseif lhs isa Symbol
    else
        search_variables!(buffer, lhs; kw...)
    end
    return if rhs isa BasicSymbolic{SymReal}
        search_variables!(buffer, rhs; kw...)
    elseif rhs isa BasicSymbolic{SafeReal}
        search_variables!(buffer, rhs; kw...)
    elseif rhs isa BasicSymbolic{TreeReal}
        search_variables!(buffer, rhs; kw...)
    elseif rhs isa Vector{BasicSymbolic{SymReal}}
        search_variables!(buffer, rhs; kw...)
    elseif rhs isa Vector{BasicSymbolic{SafeReal}}
        search_variables!(buffer, rhs; kw...)
    elseif rhs isa Vector{BasicSymbolic{TreeReal}}
        search_variables!(buffer, rhs; kw...)
    elseif rhs isa Matrix{BasicSymbolic{SymReal}}
        search_variables!(buffer, rhs; kw...)
    elseif rhs isa Matrix{BasicSymbolic{SafeReal}}
        search_variables!(buffer, rhs; kw...)
    elseif rhs isa Matrix{BasicSymbolic{TreeReal}}
        search_variables!(buffer, rhs; kw...)
    elseif rhs isa Symbol
    else
        search_variables!(buffer, rhs; kw...)
    end
end

lhs(a::Assignment) = a.lhs
rhs(a::Assignment) = a.rhs

const (←) = Assignment

Base.convert(::Type{Assignment}, p::Pair) = Assignment(pair[1], pair[2])

function toexpr(a::Assignment, st)
    return Expr(:(=), manual_dispatch_toexpr(a.lhs, st), manual_dispatch_toexpr(a.rhs, st))
end

function function_to_expr_no_nanmath(@nospecialize(op), O::BasicSymbolic{T}, st) where {T}
    expr = Expr(:call)
    if op isa BasicSymbolic{T}
        push!(expr.args, manual_dispatch_toexpr(op, st))
    else
        push!(expr.args, op)
    end
    args = parent(arguments(O))
    @union_split_smallvec args for arg in args
        push!(expr.args, toexpr(arg, st))
    end
    return expr
end

@inline function _has_complex_symtype(O::BasicSymbolic{T}) where {T}
    SymbolicUtils.safe_eltype(symtype(O)) <: Complex && return true
    args = parent(arguments(O))
    @union_split_smallvec args for arg in args
        SymbolicUtils.safe_eltype(symtype(arg)) <: Complex && return true
    end
    return false
end

"""
    function_to_expr(op, expr, state)

    Lower one symbolic operation to a Julia expression during code generation.
    This is a developer extension point used by `SymbolicUtils.Code.toexpr` and
    the IR-based code generator. `state` must be the active code-generation
    state; custom operation handlers should preserve the expression and state
    invariants expected by the surrounding generator.
"""
function function_to_expr(@nospecialize(op), O, st)
    # Compare against each function since `op in (...)` is dynamic dispatch.
    # Also avoid using `nameof(op)` for the same reason.
    if !get(st.rewrites, :nanmath, false)::Bool
        return function_to_expr_no_nanmath(op, O, st)
    elseif op === sin
        name = :sin
    elseif op === cos
        name = :cos
    elseif op === tan
        name = :tan
    elseif op === asin
        name = :asin
    elseif op === acos
        name = :acos
    elseif op === acosh
        name = :acosh
    elseif op === atanh
        name = :atanh
    elseif op === log
        name = :log
    elseif op === log2
        name = :log2
    elseif op === log10
        name = :log10
    elseif op === lgamma
        name = :lgamma
    elseif op === log1p
        name = :log1p
    elseif op === sqrt
        name = :sqrt
    else
        return function_to_expr_no_nanmath(op, O, st)
    end
    _has_complex_symtype(O) && return function_to_expr_no_nanmath(op, O, st)
    fun = GlobalRef(NaNMath, name)
    return function_to_expr_no_nanmath(fun, O, st)
end

function function_to_expr(@nospecialize(op::SymbolicUtils.Mapper), O, st)
    out = get(st.rewrites, O, nothing)
    out === nothing || return out
    expr = Expr(:call, map)
    push!(expr.args, toexpr(op.f, st))
    for arg in arguments(O)
        push!(expr.args, toexpr(arg, st))
    end
    return expr
end

function function_to_expr(@nospecialize(op::SymbolicUtils.Mapreducer), O, st)
    out = get(st.rewrites, O, nothing)
    out === nothing || return out
    expr = Expr(:call, mapreduce)
    kws = Expr(:parameters)
    if !(op.dims isa Colon)
        push!(kws.args, Expr(:kw, :dims, op.dims))
    end
    if op.init !== nothing
        push!(kws.args, Expr(:kw, :init, toexpr(op.init, st)))
    end
    if !isempty(kws.args)
        push!(expr.args, kws)
    end
    push!(expr.args, op.f)
    push!(expr.args, op.reduce)
    for arg in arguments(O)
        push!(expr.args, toexpr(arg, st))
    end
    return expr
end

const ARRAY_OUTSYM = Symbol("_out")

function function_to_expr(::typeof(getindex), O::BasicSymbolic{T}, st) where {T}
    out = get(st.rewrites, O, nothing)
    out === nothing || return out

    args = arguments(O)
    if issym(args[1]) && nameof(args[1]) == IDXS_SYM
        @assert length(args) == 2
        return Symbol(:_, unwrap_const(args[2]))
    end
    args = map(Base.Fix2(toexpr, st), arguments(O))
    expr = Expr(:call, getindex)
    append!(expr.args, args)
    return expr
end

function function_to_expr(::Type{ArrayOp{T}}, O::BasicSymbolic{T}, st) where {T}
    out = get(st.rewrites, O, nothing)
    out === nothing || return out

    # TODO: better infer default eltype from `O`
    _allocator = get_allocator!(st, nothing)

    output_eltype = get(st.rewrites, :arrayop_eltype, Float64)
    delete!(st.rewrites, :arrayop_eltype)
    sh = shape(O)
    default_output_buffer = if is_array_shape(sh)
        if _allocator === nothing
            term(zeros, output_eltype, size(O))
        else
            @match _allocator begin
                if _allocator isa BasicSymbolic{T} end && BSImpl.Const(; val) => term(val, size(O))
                _ => term(_allocator, size(O))
            end
        end
    else
        term(zero, output_eltype)
    end
    output_buffer = get(st.rewrites, :arrayop_output, default_output_buffer)
    delete!(st.rewrites, :arrayop_output)
    return toexpr(
        Let(
            [
                Assignment(ARRAY_OUTSYM, output_buffer),
            ], Let([Assignment(Symbol("%$ARRAY_OUTSYM"), inplace_expr(O, ARRAY_OUTSYM))], ARRAY_OUTSYM, false),
            true
        ), st
    )
end

function unidealize_indices(expr::BasicSymbolic{T}, ranges, new_ranges) where {T}
    iscall(expr) || return expr
    op = operation(expr)
    args = arguments(expr)
    if op !== getindex
        for i in eachindex(args)
            arg = unidealize_indices(args[i], ranges, new_ranges)
            isequal(arg, args[i]) && continue
            if args isa ROArgsT
                args = copy(parent(args))
            end
            args[i] = arg
        end
        args isa ROArgsT && return expr
        return maketerm(typeof(expr), op, args, nothing)
    end

    arr = first(args)
    sh = shape(arr)
    sh isa Unknown && return expr
    sh = sh::ShapeVecT

    for i in eachindex(sh)
        ax = sh[i]
        idx = args[i + 1]
        vars = Set{BasicSymbolic{T}}()
        search_variables!(vars, idx; is_atomic = _is_index_variable)
        length(vars) == 1 || continue
        idxvar = only(vars)
        haskey(ranges, idxvar) && continue
        new_ranges[idxvar] = 1:length(ax)
        first(ax) == 1 && continue

        if args isa ROArgsT
            args = copy(parent(args))
        end
        args[i + 1] = idx - (first(ax) - 1)
    end
    args isa ROArgsT && return expr
    return maketerm(typeof(expr), getindex, args, nothing)
end

function inplace_expr(x::BasicSymbolic{T}, outsym) where {T}
    # TODO:
    # if x.term !== nothing
    #     ex = inplace_builtin(x.term, outsym)
    #     if ex !== nothing
    #         return ex
    #     end
    # end
    if outsym isa Symbol
        outsym = Sym{T}(outsym; type = Any, shape = Unknown(-1))
    end
    sh = shape(x)
    ranges = x.ranges
    new_ranges = RangesT{T}()
    new_expr = unidealize_indices(x.expr, ranges, new_ranges)
    loopvar_order = unique!(filter(x -> x isa BasicSymbolic{T}, vcat(reverse(x.output_idx), collect(keys(ranges)), collect(keys(new_ranges)))))

    if is_array_shape(sh)
        inner_expr = SetArray(false, outsym, [AtIndex(term(CartesianIndex, x.output_idx...), term(x.reduce, term(getindex, outsym, x.output_idx...), new_expr))])
    else
        inner_expr = Assignment(outsym, term(x.reduce, outsym, new_expr))
    end
    merge!(new_ranges, ranges)
    loops = foldl(reverse(loopvar_order), init = inner_expr) do acc, k
        ForLoop(k, new_ranges[k], acc)
    end

    return loops
end

function function_to_expr(::Type{ArrayMaker{T}}, O::BasicSymbolic{T}, st) where {T}
    out = get(st.rewrites, O, nothing)
    out === nothing || return out

    _allocator = get_allocator!(st, nothing)
    # TODO: better infer default eltype from `O`
    output_eltype = get(st.rewrites, :arraymaker_eltype, Float64)
    delete!(st.rewrites, :arraymaker_eltype)
    sh = shape(O)
    default_output_buffer = if _allocator === nothing
        term(zeros, output_eltype, size(O))
    else
        term(_allocator, size(O))
    end
    output_buffer = get(st.rewrites, :arraymaker_output, default_output_buffer)
    delete!(st.rewrites, :arraymaker_output)
    ir = Assignment[]
    regions, values = @match O begin
        BSImpl.ArrayMaker(; regions, values) => (regions, values)
    end
    @union_split_smallvec regions @union_split_smallvec values begin
        for (region, val) in zip(regions, values)
            args = ArgsT{T}((ARRAY_OUTSYM,))
            # `append!`  doesn't convert on 1.10
            @union_split_smallvec region for reg in region
                push!(args, BSImpl.Const{T}(reg))
            end
            vw = BSImpl.Term{T}(view, args; type = Any)
            rewritten = haskey(st.rewrites, val)
            @match val begin
                BSImpl.ArrayOp(; term) && if term === nothing && !rewritten end => begin
                    st.rewrites[:arrayop_output] = vw
                    push!(ir, Assignment(Symbol("__tmp_ₐ"), toexpr(val, st)))
                end
                BSImpl.ArrayMaker() && if !rewritten end => begin
                    st.rewrites[:arraymaker_output] = vw
                    push!(ir, Assignment(Symbol("__tmp_ₐ"), toexpr(val, st)))
                end
                _ => begin
                    push!(ir, Assignment(Symbol("__tmp_ₐ"), :($copyto!($view($ARRAY_OUTSYM, $(region...)), $(toexpr(val, st))))))
                end
            end
        end
    end
    return toexpr(Let([Assignment(ARRAY_OUTSYM, output_buffer)], Let(ir, ARRAY_OUTSYM, false), true), st)
end

function function_to_expr(::typeof(SymbolicUtils.array_literal), O::BasicSymbolic{T}, st) where {T}
    _allocator = get_allocator!(st, nothing)
    if _allocator === nothing
        return function_to_expr_no_nanmath(SymbolicUtils.array_literal, O, st)
    end
    expr = Expr(:block)
    if _allocator isa BasicSymbolic{T}
        push!(expr.args, Expr(:(=), :__array_literal_allocator, toexpr(_allocator, st)))
    else
        push!(expr.args, Expr(:(=), :__array_literal_allocator, _allocator))
    end
    args = parent(arguments(O))
    push!(expr.args, Expr(:(=), :__array_literal_result, Expr(:call, :__array_literal_allocator, unwrap_const(args[1]))))
    @union_split_smallvec args for (idx, arg) in enumerate(Iterators.drop(args, 1))
        push!(expr.args, Expr(:call, setindex!, :__array_literal_result, toexpr(arg, st), idx))
    end
    push!(expr.args, :__array_literal_result)
    return expr
end

function function_to_expr(@nospecialize(op::Union{typeof(*), typeof(+)}), O, st)
    out = get(st.rewrites, O, nothing)
    out === nothing || return out
    if get(st.rewrites, :sort_addmul, true)::Bool
        args = parent(sorted_arguments(O))
    else
        args = parent(arguments(O))
    end

    if length(args) == 1
        return Expr(:call, op, toexpr(args[1], st))
    end
    if symtype(O) <: Number
        cur = Expr(:call, op, toexpr(args[1], st), toexpr(args[2], st))
        for i in 3:length(args)
            cur = Expr(:call, op, cur, toexpr(args[i], st))
        end
        return cur
    else
        expr = Expr(:call, op)
        @union_split_smallvec args for arg in args
            push!(expr.args, toexpr(arg, st))
        end
        return expr
    end
end

# Lowering only rewrites `x^n` to `literal_pow` for the `:^` symbol, not the `^` function object.
function literal_pow_exponent(@nospecialize(n))
    n isa Integer && typemin(Int) <= n <= typemax(Int) || return nothing
    return Expr(:call, Val, Int(n))
end

"""
Key in the `rewrites` dictionary of codegen states (`NameState`, `LazyState`, and
`CodegenState` used by [`fast_toexpr`](@ref)). When `false`, constant integer powers
`x ^ n` lower to `^(x, n)` — including inside `broadcast`ed and fused broadcast
expressions — instead of `Base.literal_pow(^, x, Val(n))`, reverting to the codegen
behavior from before `literal_pow` emission was introduced. Defaults to `true`.
"""
const USE_LITERAL_POW_KEY = :use_literal_pow

@inline use_literal_pow(rewrites::Dict{Any, Any}) = get(rewrites, USE_LITERAL_POW_KEY, true)::Bool

@inline function __use_nanmath(rewrites::Dict{Any, Any}, O::BasicSymbolic{T}, base_arg::BasicSymbolic{T}, exp::BasicSymbolic{T}) where {T}
    return get(rewrites, :nanmath, false)::Bool &&
        !(
        SymbolicUtils.safe_eltype(symtype(O)) <: Complex ||
            SymbolicUtils.safe_eltype(symtype(base_arg)) <: Complex ||
            SymbolicUtils.safe_eltype(symtype(exp)) <: Complex
    )
end

function function_to_expr(op::typeof(^), O::BasicSymbolic{T}, st) where {T}
    base_arg, exp = arguments(O)
    base = toexpr(base_arg, st)
    use_nanmath = __use_nanmath(st.rewrites, O, base_arg, exp)
    return @match exp begin
        BSImpl.Const(; val) => begin
            if val isa Real
                if _isone(val)
                    return toexpr(base, st)
                end
                if _isone(-val)
                    return Expr(:call, inv, base)
                end
                if (val < 0)::Bool
                    val = -val
                    base = Expr(:call, inv, base)
                end
                if use_literal_pow(st.rewrites)
                    p = literal_pow_exponent(val)
                    if p !== nothing
                        return Expr(:call, Base.literal_pow, ^, base, p)
                    end
                end
                if !(val isa Integer) && use_nanmath
                    op = NaNMath.pow
                end
            end
            return Expr(:call, op, base, val)
        end
        _ => begin
            if use_nanmath
                return Expr(:call, NaNMath.pow, base, toexpr(exp, st))
            else
                return Expr(:call, ^, base, toexpr(exp, st))
            end
        end
    end
end

function function_to_expr(::typeof(broadcast), O::BasicSymbolic{T}, st) where {T}
    args = arguments(O)
    if use_literal_pow(st.rewrites) && length(args) == 3 && unwrap_const(args[1]) === (^)
        p = literal_pow_exponent(unwrap_const(args[3]))
        if p !== nothing
            return Expr(:call, fused_materialize, Expr(:call, Base.Broadcast.broadcasted, Base.literal_pow, ^, toexpr(args[2], st), p))
        end
    end
    return function_to_expr_no_nanmath(broadcast, O, st)
end

function function_to_expr(::typeof(ifelse), O, st)
    args = arguments(O)
    return Expr(:if, toexpr(args[1], st), toexpr(args[2], st), toexpr(args[3], st))
end

# `ifelse_branching` lowers to an `if`/`else` (only the taken branch is evaluated). `toexpr`
# inlines recursively, so this slow path is naturally lazy. `ifelse_eager` needs no special
# handling: it is a registered function whose definition calls `ifelse`, so the generic
# `function_to_expr` fallback lowers it to a plain (eager) call.
function function_to_expr(::typeof(ifelse_branching), O, st)
    args = arguments(O)
    return Expr(:if, toexpr(args[1], st), toexpr(args[2], st), toexpr(args[3], st))
end

toexpr(O::Expr, st) = O

function toexpr(O, st)
    u = unwrap(O)
    if u !== O
        return toexpr(u, st)
    elseif _is_array_of_symbolics(O)
        return issparse(O) ? toexpr(MakeSparseArray(O), st) : toexpr(MakeArray(O, typeof(O)), st)
    else
        return O
    end
end

function toexpr(O::BasicSymbolic{T}, st) where {T}
    @match O begin
        BSImpl.Const() => nothing # Constants should not be rewritten; they are literal values.
        _ => begin
            rw = get(st.rewrites, O, nothing)
            if rw !== nothing
                O = rw
                if !(O isa BasicSymbolic{T})
                    return manual_dispatch_toexpr(O, st)
                end
            end
        end
    end
    O = O::BasicSymbolic{T}
    return @match O begin
        BSImpl.Const(; val) => if val isa CodegenPrimitive
            return manual_dispatch_toexpr(val, st)
        else
            return val
        end
        BSImpl.Sym(; name) => return name
        BSImpl.ArrayOp(; term) => if term isa BasicSymbolic{T}
            return toexpr(term, st)
        else
            return function_to_expr(ArrayOp{T}, O, st)
        end
        BSImpl.ArrayMaker() => return function_to_expr(ArrayMaker{T}, O, st)
        BSImpl.Term(; f, args) => begin
            if f === (^)
                return function_to_expr((^), O, st)
            elseif f === ifelse
                return function_to_expr(ifelse, O, st)
            elseif f === SymbolicUtils.array_literal
                return function_to_expr(SymbolicUtils.array_literal, O, st)
            elseif f === with_allocator
                old_allocator = add_allocator!(st, args[1])
                result = toexpr(args[2], st)
                reset_allocator!(st, old_allocator)
                return result
            else
                return function_to_expr(f, O, st)
            end
        end
        BSImpl.Div(; num, den) => begin
            return Expr(:call, /, toexpr(num, st), toexpr(den, st))
        end
        BSImpl.AddMul(; variant) => if variant === AddMulVariant.ADD
            return function_to_expr((+), O, st)
        else
            return function_to_expr((*), O, st)
        end
    end
end

# Call elements of vector arguments by their name.
@matchable struct DestructuredArgs <: CodegenPrimitive
    elems
    inds
    name
    inbounds::Bool
    create_bindings::Bool
end

function DestructuredArgs(elems, name = nothing; inds = eachindex(elems), inbounds = false, create_bindings = true)
    if name === nothing
        # I'm sorry if you get a hash collision here lol
        name = Symbol("##arg#", hash((elems, inds, inbounds, create_bindings)))
    end
    return DestructuredArgs(elems, inds, name, inbounds, create_bindings)
end

"""
    DestructuredArgs(elems, [name=gensym("arg")])

`elems` is a vector of symbols or call expressions.  When it appears as an argument in
`Func`, it expects a vector of the same length and de-structures the vector into its named
components. See example in `Func` for more information.

`name` is the name to be used for the argument in the generated function Expr.
"""
DestructuredArgs

function search_variables!(buffer, dargs::DestructuredArgs; kw...)
    elems = dargs.elems
    return if elems isa Vector{BasicSymbolic{SymReal}}
        search_variables!(buffer, elems; kw...)
    elseif elems isa Vector{BasicSymbolic{SafeReal}}
        search_variables!(buffer, elems; kw...)
    elseif elems isa Vector{BasicSymbolic{TreeReal}}
        search_variables!(buffer, elems; kw...)
    else
        search_variables!(buffer, elems; kw...)
    end
end

toexpr(x::DestructuredArgs, st) = toexpr(x.name, st)
"""
    get_rewrites(expr)

    Collect symbolic subexpressions that need rewrite bindings during code
    generation. This developer hook returns an empty collection for literals
    and recursively visits arrays, tuples, and destructured arguments.
"""
get_rewrites(args::DestructuredArgs) = []
function get_rewrites(args::Union{AbstractArray, Tuple})
    rws = []
    for arg in args
        append!(rws, get_rewrites(arg))
    end
    return rws
end
get_rewrites(x) = []
get_rewrites(x::BasicSymbolic) = iscall(x) ? Any[x] : []

@inline function destructured_elem_expr(@nospecialize(name), @nospecialize(idx))
    if idx isa Symbol
        return Expr(:., name, QuoteNode(idx))
    else
        return Expr(:ref, name, idx)
    end
end

function get_assignments(d::DestructuredArgs, st)
    name = manual_dispatch_toexpr(d, st)
    n = length(d.inds)::Int
    assigns = Vector{Assignment}(undef, n)
    for i in 1:n
        ex = destructured_elem_expr(name, d.inds[i])
        if d.inbounds && d.create_bindings
            ex = Expr(:macrocall, Symbol("@inbounds"), LineNumberNode(0), ex)
        end
        assigns[i] = Assignment(d.elems[i], ex)
    end
    return assigns
end

@matchable struct Let <: CodegenPrimitive
    pairs::Vector{Union{Assignment, DestructuredArgs}} # an iterator of pairs, ordered
    body
    let_block::Bool
end

"""
    Let(assignments, body[, let_block])

A Let block.

- `assignments` is a vector of `Assignment`s
- `body` is the body of the let block
- `let_block` boolean (default=true) -- do not create a let block if false.
"""
Let(assignments, body) = Let(assignments, body, true)

function search_variables!(buffer, l::Let; kw...)
    lhsbuf = empty(buffer)
    rhsbuf = empty(buffer)
    for elem in l.pairs
        if elem isa Assignment
            lhs = elem.lhs
            rhs = elem.rhs
            if lhs isa BasicSymbolic{SymReal}
                search_variables!(lhsbuf, lhs; kw...)
            elseif lhs isa BasicSymbolic{SafeReal}
                search_variables!(lhsbuf, lhs; kw...)
            elseif lhs isa BasicSymbolic{TreeReal}
                search_variables!(lhsbuf, lhs; kw...)
            elseif lhs isa Symbol
            else
                search_variables!(lhsbuf, lhs; kw...)
            end
            if rhs isa BasicSymbolic{SymReal}
                search_variables!(rhsbuf, rhs; kw...)
            elseif rhs isa BasicSymbolic{SafeReal}
                search_variables!(rhsbuf, rhs; kw...)
            elseif rhs isa BasicSymbolic{TreeReal}
                search_variables!(rhsbuf, rhs; kw...)
            elseif rhs isa Vector{BasicSymbolic{SymReal}}
                search_variables!(rhsbuf, rhs; kw...)
            elseif rhs isa Vector{BasicSymbolic{SafeReal}}
                search_variables!(rhsbuf, rhs; kw...)
            elseif rhs isa Vector{BasicSymbolic{TreeReal}}
                search_variables!(rhsbuf, rhs; kw...)
            elseif rhs isa Matrix{BasicSymbolic{SymReal}}
                search_variables!(rhsbuf, rhs; kw...)
            elseif rhs isa Matrix{BasicSymbolic{SafeReal}}
                search_variables!(rhsbuf, rhs; kw...)
            elseif rhs isa Matrix{BasicSymbolic{TreeReal}}
                search_variables!(rhsbuf, rhs; kw...)
            elseif rhs isa Symbol
            else
                search_variables!(rhsbuf, rhs; kw...)
            end
        else
            search_variables!(rhsbuf, elem; kw...)
        end
    end
    setdiff!(rhsbuf, lhsbuf)
    return union!(buffer, rhsbuf)
end

@inline function store_rewrite!(rewrites::Dict{Any, Any}, @nospecialize(key), @nospecialize(val))
    if key isa BasicSymbolic{SymReal}
        rewrites[key] = val
    elseif key isa BasicSymbolic{SafeReal}
        rewrites[key] = val
    elseif key isa BasicSymbolic{TreeReal}
        rewrites[key] = val
    else
        rewrites[key] = val
    end
    return nothing
end

const DESTRUCTURING_REWRITES_CACHE = TaskLocalValue{Dict{Tuple{Any, AbstractRange}, Vector{Expr}}}(
    () -> Dict{Tuple{Any, AbstractRange}, Vector{Expr}}()
)

# Upper bound on the total number of `Expr`s held by `DESTRUCTURING_REWRITES_CACHE`.
const DESTRUCTURING_REWRITES_CACHE_MAX_EXPRS = 2^20
const DESTRUCTURING_REWRITES_CACHE_NEXPRS = TaskLocalValue{Base.RefValue{Int}}(() -> Ref(0))

const DESTRUCTURING_MARKER = :__destructuring_rewrites_marker

# `sizehint!`'s `shrink` keyword was added in Julia 1.11.
@static if VERSION >= v"1.11"
    _sizehint_noshrink!(d, n) = sizehint!(d, n; shrink = false)
else
    _sizehint_noshrink!(d, n) = sizehint!(d, n)
end

function build_destructured_elem_exprs(@nospecialize(name), @nospecialize(inds))
    n = length(inds)::Int
    exprs = Vector{Expr}(undef, n)
    for i in 1:n
        exprs[i] = destructured_elem_expr(name, inds[i])
    end
    return exprs
end

function destructured_elem_exprs(@nospecialize(name), @nospecialize(inds))
    inds isa AbstractRange || return build_destructured_elem_exprs(name, inds)
    cache = DESTRUCTURING_REWRITES_CACHE[]
    key = (name, inds)
    # The key is abstract, so its hash and equality are open to any package's methods.
    exprs = invokelatest(get, cache, key, nothing)::Union{Nothing, Vector{Expr}}
    exprs === nothing || return exprs
    exprs = build_destructured_elem_exprs(name, inds)
    nexprs = DESTRUCTURING_REWRITES_CACHE_NEXPRS[]
    if nexprs[] + length(exprs) > DESTRUCTURING_REWRITES_CACHE_MAX_EXPRS
        empty!(cache)
        nexprs[] = 0
    end
    invokelatest(setindex!, cache, exprs, key)
    nexprs[] += length(exprs)
    return exprs
end

"""
    $TYPEDSIGNATURES

Store the rewrites for a `create_bindings = false` `DestructuredArgs` directly into
`st.rewrites` without materializing the `Vector{Assignment}` that
[`get_assignments`](@ref) would allocate.

The generated right-hand-side `Expr`s depend only on the destructured name and `inds`, so
when `inds` is a range they are memoized in a task-local cache keyed on `(name, inds)` by
value. Codegen for a system with many functions destructures the same arguments once per
generated function; the cache turns every repeat into a lookup instead of `length(inds)`
fresh `Expr` allocations. The cache holds no reference to `elems` and is bounded by the
total number of cached `Expr`s.
"""
function store_destructuring_rewrites!(d::DestructuredArgs, st)
    name = manual_dispatch_toexpr(d, st)
    n = length(d.inds)::Int
    elems = d.elems
    key = (name, objectid(elems), objectid(d.inds))
    # `Symbolics.codegen_function` generates the out-of-place and in-place variants with
    # the same `rewrites` dict. The rewrites this function stores depend only on `key`,
    # so mark the dict and skip the (identical) re-population on the second call.
    # The marker's value keeps `elems` and `inds` alive so their `objectid`s cannot be
    # recycled while `st.rewrites` is.
    marker = (DESTRUCTURING_MARKER, key)
    len_before = length(st.rewrites)
    get!(st.rewrites, marker, (elems, d.inds))
    length(st.rewrites) == len_before && return nothing

    exprs = destructured_elem_exprs(name, d.inds)
    _sizehint_noshrink!(st.rewrites, length(st.rewrites) + n)
    for i in 1:n
        store_rewrite!(st.rewrites, elems[i], exprs[i])
    end
    return nothing
end

function handle_let_pair!(dargs::Vector{Assignment}, x::Union{DestructuredArgs, Assignment}, st)
    return if x isa DestructuredArgs
        if x.create_bindings
            for a in get_assignments(x, st)
                handle_let_pair!(dargs, a, st)
            end
        else
            store_destructuring_rewrites!(x, st)
        end
    elseif x isa Assignment
        lhs = x.lhs
        if lhs isa DestructuredArgs
            if lhs.create_bindings
                handle_let_pair!(dargs, Assignment(lhs.name, x.rhs), st)
                for a in get_assignments(lhs, st)
                    handle_let_pair!(dargs, a, st)
                end
            else
                handle_let_pair!(dargs, Assignment(lhs.name, x.rhs), st)
                store_destructuring_rewrites!(lhs, st)
            end
        else
            push!(dargs, x)
        end
    else
        _unreachable()
    end
end

function toexpr(l::Let, st)
    if all(x -> x isa Assignment && !(x.lhs isa DestructuredArgs), l.pairs)
        dargs = Vector{Assignment}(l.pairs)
    else
        dargs = Assignment[]
        for x in l.pairs
            handle_let_pair!(dargs, x, st)
        end
    end

    bindings = Expr(:block)
    for asg in dargs
        union_rewrites!(st.rewrites, get_rewrites(asg.lhs))
        push!(bindings.args, toexpr(asg, st))
    end

    if l.let_block
        return Expr(:let, bindings, manual_dispatch_toexpr(l.body, st))
    end
    isempty(bindings.args) && return manual_dispatch_toexpr(l.body, st)
    push!(bindings.args, manual_dispatch_toexpr(l.body, st))
    return bindings
end

@matchable struct Func <: CodegenPrimitive
    args::Vector{Any}
    kwargs::Vector{Assignment}
    body
    pre::Vector{Any}
end

function search_variables!(buffer, f::Func; kw...)
    search_variables!(buffer, f.args; kw...)
    search_variables!(buffer, f.kwargs; kw...)
    body = f.body
    return if body isa BasicSymbolic{SymReal}
        search_variables!(buffer, body; kw...)
    elseif body isa BasicSymbolic{SafeReal}
        search_variables!(buffer, body; kw...)
    elseif body isa BasicSymbolic{TreeReal}
        search_variables!(buffer, body; kw...)
    elseif body isa Vector{BasicSymbolic{SymReal}}
        search_variables!(buffer, body; kw...)
    elseif body isa Vector{BasicSymbolic{SafeReal}}
        search_variables!(buffer, body; kw...)
    elseif body isa Vector{BasicSymbolic{TreeReal}}
        search_variables!(buffer, body; kw...)
    elseif body isa Matrix{BasicSymbolic{SymReal}}
        search_variables!(buffer, body; kw...)
    elseif body isa Matrix{BasicSymbolic{SafeReal}}
        search_variables!(buffer, body; kw...)
    elseif body isa Matrix{BasicSymbolic{TreeReal}}
        search_variables!(buffer, body; kw...)
    elseif body isa Let
        search_variables!(buffer, body; kw...)
    elseif body isa Symbol
    else
        search_variables!(buffer, body; kw...)
    end
end

Func(args, kwargs, body) = Func(args, kwargs, body, Assignment[])

"""
    Func(args, kwargs, body[, pre])

A function.

- `args` is a vector of expressions
- `kwargs` is a vector of `Assignment`s
- `body` is the body of the function
- `pre` a vector of expressions to be prepended to the function body,
   for example, it could be `[Expr(:meta, :inline), Expr(:meta, :propagate_inbounds)]`
   to create an `@inline @propagate_inbounds` function definition.

**Special features in `args`**:

- args can contain `DestructuredArgs`
- call expressions

For example,

```julia-repl
julia> @syms a b c t f(d) x(t) y(t) z(t)
(a, b, c, t, f(::Number)::Number, x(::Number)::Number, y(::Number)::Number, z(::Number)::Number)

julia> func = Func([a,x(t), DestructuredArgs([b, y(t)]), f], # args
                   [c ← 2, z(t) ← 42], # kwargs
                   f((a + b + c) / x(t) + y(t) + z(t)));

julia> toexpr(func)
:(function (a, var"x(t)", var"##arg#255", f; c = 2, var"z(t)" = 42)
      let b = var"##arg#255"[1], var"y(t)" = var"##arg#255"[2]
          f((+)(var"y(t)", var"z(t)", (*)((+)(a, b, c), (inv)(var"x(t)"))))
      end
  end)
```

- the second argument is a `DestructuredArgs`, in the `Expr` form, it is given a random name, and is expected to receive a vector or tuple of size 2 containing the values of `b` and `y(t)`. The let block that is automatically generated "destructures" these arguments.
- `x(t)` and `y(t)` have been replaced with `var"x(t)"` and `var"y(t)"` symbols throughout
  the generated Expr. This makes sure that we are not actually calling the expressions `x(t)` or `y(t)` but instead passing the right values in place of the whole expression.
- `f` is also a function-like symbol, same as `x` and `y`, but since the `args` array contains `f` as itself rather than as say, `f(t)`, it does not become a `var"f(t)"`. The generated function expects a function of one argument to be passed in the position of `f`.

An example invocation of this function is:

```julia-repl
julia> executable = eval(toexpr(func))
#10 (generic function with 1 method)

julia> executable(1, 2.0, [2,3.0], x->string(x); var"z(t)" = sqrt(42))
"11.98074069840786"
```
"""
Func

include("symbolic_codegen_primitives.jl")

function toexpr(f::Func, st)
    for arg in f.args
        union_rewrites!(st.rewrites, get_rewrites(arg))
    end
    for arg in f.kwargs
        union_rewrites!(st.rewrites, get_rewrites(arg.lhs))
    end
    dargs = Union{Assignment, DestructuredArgs}[]
    for arg in f.args
        if arg isa DestructuredArgs
            push!(dargs, arg)
        end
    end
    body = manual_dispatch_toexpr(Let(dargs, f.body, false), st)
    fn_args = Expr(:tuple)
    if !isempty(f.kwargs)
        fn_kws = Expr(:parameters)
        for asg in f.kwargs
            asg_expr = toexpr(asg, st)
            push!(fn_kws.args, Expr(:kw, asg_expr.args[1], asg_expr.args[2]))
        end
        push!(fn_args.args, fn_kws)
    end
    for arg in f.args
        push!(fn_args.args, manual_dispatch_toexpr(arg, st))
    end
    fn_body = Expr(:block)
    append!(fn_body.args, f.pre)
    push!(fn_body.args, body)
    return Expr(:function, fn_args, fn_body)
end

@matchable struct SetArray <: CodegenPrimitive
    inbounds::Bool
    arr
    elems  # Either iterator of Pairs or just an iterator
    return_arr::Bool
end

"""
    SetArray(inbounds::Bool, arr, elems[, return_arr::Bool])

An expression representing setting of elements of `arr`.

By default, every element of `elems` is copied over to `arr`,

but if `elems` contains `AtIndex(i, val)` objects, then `arr[i] = val`
is performed in its place.

`inbounds` is a boolean flag, `true` surrounds the resulting expression
in an `@inbounds`.

`return_arr` is a flag which controls whether the generated `begin..end` block
returns the `arr`. Defaults to `false`, in which case the block returns `nothing`.
"""
SetArray

SetArray(inbounds, arr, elems) = SetArray(inbounds, arr, elems, false)

function search_variables!(buffer, sa::SetArray; kw...)
    body = sa.arr
    if body isa BasicSymbolic{SymReal}
        search_variables!(buffer, body; kw...)
    elseif body isa BasicSymbolic{SafeReal}
        search_variables!(buffer, body; kw...)
    elseif body isa BasicSymbolic{TreeReal}
        search_variables!(buffer, body; kw...)
    elseif body isa Symbol
    else
        search_variables!(buffer, body; kw...)
    end
    elems = sa.elems
    return if elems isa Vector{AtIndex}
        search_variables!(buffer, elems; kw...)
    else
        search_variables!(buffer, elems; kw...)
    end
end

@matchable struct AtIndex <: CodegenPrimitive
    i
    elem
end

function search_variables!(buffer, ai::AtIndex; kw...)
    i = ai.i
    elem = ai.elem
    if i isa BasicSymbolic{SymReal}
        search_variables!(buffer, i; kw...)
    elseif i isa BasicSymbolic{SafeReal}
        search_variables!(buffer, i; kw...)
    elseif i isa BasicSymbolic{TreeReal}
        search_variables!(buffer, i; kw...)
    elseif i isa CartesianIndex
    elseif i isa Integer
    elseif i isa Symbol
    else
        search_variables!(buffer, i; kw...)
    end
    return if elem isa BasicSymbolic{SymReal}
        search_variables!(buffer, elem; kw...)
    elseif elem isa BasicSymbolic{SafeReal}
        search_variables!(buffer, elem; kw...)
    elseif elem isa BasicSymbolic{TreeReal}
        search_variables!(buffer, elem; kw...)
    elseif elem isa Symbol
    else
        search_variables!(buffer, elem; kw...)
    end
end

function toexpr(a::AtIndex, st)
    return toexpr(a.elem, st)
end

function toexpr(s::SetArray, st)
    assignments = Expr[]
    for (i, ex) in enumerate(s.elems)
        # Lowering the target can add rewrites to `st` that the index and the value use.
        arr = toexpr(s.arr, st)
        idx = ex isa AtIndex ? toexpr(ex.i, st) : i
        push!(assignments, :($arr[$idx] = $(toexpr(ex, st))))
    end
    ex = quote
        $(assignments...)
        $(s.return_arr ? toexpr(s.arr, st) : nothing)
    end
    return s.inbounds ? :(@inbounds $ex) : ex
end

@matchable struct MakeArray <: CodegenPrimitive
    elems
    similarto # Must be either a reference to an array or a concrete type
    output_eltype
end

function search_variables!(buffer, ma::MakeArray; kw...)
    elems = ma.elems
    return if elems isa Vector{BasicSymbolic{SymReal}}
        search_variables!(buffer, elems; kw...)
    elseif elems isa Vector{BasicSymbolic{SafeReal}}
        search_variables!(buffer, elems; kw...)
    elseif elems isa Vector{BasicSymbolic{TreeReal}}
        search_variables!(buffer, elems; kw...)
    elseif elems isa Matrix{BasicSymbolic{SymReal}}
        search_variables!(buffer, elems; kw...)
    elseif elems isa Matrix{BasicSymbolic{SafeReal}}
        search_variables!(buffer, elems; kw...)
    elseif elems isa Matrix{BasicSymbolic{TreeReal}}
        search_variables!(buffer, elems; kw...)
    else
        search_variables!(buffer, elems; kw...)
    end
end

"""
    MakeArray(elems, similarto, [output_eltype=nothing])

An expression which constructs an array.

- `elems` is the output array
- `similarto` can either be a type, or some symbol that is an array whose type needs to
   be emulated. If `similarto` is a StaticArrays.SArray, then the output array is also
   created as an `SArray`, similarly, an `Array` will result in an `Array`, and a
   `LabelledArrays.SLArray` will result in a labelled static array.
- `output_eltype`: if set, then forces the element type of the output array to be this.
   by default, the output type is inferred automatically.

You can define:
```julia
@inline function create_array(A::Type{<:MyArray},a
                              ::Nothing, d::Val{dims}, elems...) where dims

# and

@inline function create_array(::Type{<:MyArray}, T, ::Val{dims}, elems...) where dims
```

which creates an array of size `dims` using the elements `elems` and eltype `T`, to allow
`MakeArray` to create arrays similarto `MyArray`s.

"""
MakeArray

MakeArray(elems, similarto) = MakeArray(elems, similarto, nothing)

"""
Key in the `rewrites` dictionary of a `NameState` or `LazyState` that, when `true`, makes
`toexpr` build large `MakeArray`s from chunks. **Internal and experimental**: it may change or
be removed in any release.

Chunked code compiles much faster on its first call, but a warmed call can be several times
slower and allocate more when the element types are not inferred, so it is off by default.
Only `Vector`s and `Matrix`es of at least 64 numbers are chunked; everything else is lowered
as without the key. `fast_toexpr` ignores it.

```julia
st = Code.LazyState()
st.rewrites[Code.CHUNKED_ARRAY_REWRITES_KEY] = true
ex = toexpr(Func(args, [], MakeArray(elems, Array)), st)
```
"""
const CHUNKED_ARRAY_REWRITES_KEY = :__chunked_make_array

# From this size, arrays are built by `_chunked_array_expr`: the compile time of one call with
# an argument per element grows faster than linearly in the number of arguments.
const CHUNKED_ARRAY_MIN_ELEMS = 64
# Number of elements, or of chunks, handled by each call that promotes, builds or joins them.
const ARRAY_CHUNK_SIZE = 32

_chunks_arrays(st) = false
_chunks_arrays(st::NameState) = get(st.rewrites, CHUNKED_ARRAY_REWRITES_KEY, false)::Bool
# An uninitialized `LazyState` has no keys, and is left uninitialized.
function _chunks_arrays(st::LazyState)
    state = getfield(st, :ref)[]
    return state !== nothing && _chunks_arrays(state::NameState)
end

function toexpr(a::MakeArray, st)
    _chunks_arrays(st) && return _chunked_toexpr(a, st)
    similarto = toexpr(a.similarto, st)
    T = similarto isa Type ? similarto : :(typeof($similarto))
    ndim = ndims(a.elems)
    elT = a.output_eltype
    elems = Any[]
    for x in a.elems
        push!(elems, toexpr(x, st))
    end
    return quote
        $create_array(
            $T,
            $elT,
            Val{$ndim}(),
            Val{$(size(a.elems))}(),
            $(elems...),
        )
    end
end

# `toexpr(a::MakeArray, st)` for a state with `CHUNKED_ARRAY_REWRITES_KEY`.
function _chunked_toexpr(a::MakeArray, st)
    similarto = toexpr(a.similarto, st)
    T = similarto isa Type ? similarto : :(typeof($similarto))
    ndim = ndims(a.elems)
    elT = a.output_eltype
    # `a.elems` may compute its elements on access, and may reuse one object for all of them, so
    # each is read once and is done with before the next is read.
    numeric = Ref(true)
    elems = [(numeric[] &= _is_numeric_element(x); toexpr(x, st)) for x in a.elems]
    # Called through an `Any`, so that compiling the default path does not infer the chunk
    # building. Unlike `invokelatest`, this stays in the caller's world.
    chunk = Ref{Any}(_maybe_chunked_array_expr)[]
    chunked = chunk(a, T, numeric[], elems)::Union{Expr, Nothing}
    chunked === nothing || return chunked
    return quote
        $create_array(
            $T,
            $elT,
            Val{$ndim}(),
            Val{$(size(a.elems))}(),
            $(elems...),
        )
    end
end

# The chunked code for the lowered `elems`, or `nothing` if they need the single call.
function _maybe_chunked_array_expr(a::MakeArray, T, numeric, elems)
    _use_chunked_array(a, T, numeric, elems) || return nothing
    return _chunked_array_expr(T, elems, size(a.elems))
end

_is_numeric_element(x::BasicSymbolic) = symtype(x) <: Number
_is_numeric_element(x) = x isa Number

# The numbers of Base, with concrete component types. `promote_type` is closed, associative and
# idempotent over these (tested exhaustively), so the grouping in `create_array` cannot matter.
const _BitIntTypes = (Int8, Int16, Int32, Int64, Int128, UInt8, UInt16, UInt32, UInt64, UInt128)
const _IEEEFloatTypes = (Float16, Float32, Float64)
const _IntegerTypes = (Bool, BigInt, _BitIntTypes...)
const _RealTypes = (
    _IntegerTypes..., _IEEEFloatTypes..., BigFloat,
    map(T -> Rational{T}, _IntegerTypes)...,
)
const _FoldableNumber = Union{_RealTypes..., map(T -> Complex{T}, _RealTypes)...}

# `Vector`s and `Matrix`es of numbers with an inferred element type. A literal of another
# number type, such as `pi`, always needs the single call.
function _use_chunked_array(a::MakeArray, T, numeric, elems)
    return T isa Type && T <: Array && a.output_eltype === nothing &&
        ndims(a.elems) in (1, 2) && length(elems) >= CHUNKED_ARRAY_MIN_ELEMS &&
        all(ax -> first(ax) == 1, axes(a.elems)) &&
        numeric &&
        !any(x -> x isa Number && !(x isa _FoldableNumber), elems) &&
        all(_is_plain_value, elems) && _is_builtin_type(T) &&
        _only_own_create_array(T, size(a.elems))
end

# Whether `T` and every type in its parameters are defined in Base or Core. Only a package that
# commits type piracy can add a `create_array` method for such a target after code generation.
_is_builtin_type(T::DataType) =
    Base.moduleroot(parentmodule(T)) in (Base, Core) && all(_is_builtin_type, T.parameters)
_is_builtin_type(T::Union) = _is_builtin_type(T.a) && _is_builtin_type(T.b)
_is_builtin_type(T::UnionAll) = _is_builtin_type(T.var) && _is_builtin_type(T.body)
_is_builtin_type(v::TypeVar) = _is_builtin_type(v.lb) && _is_builtin_type(v.ub)
_is_builtin_type(::Type{Union{}}) = true
_is_builtin_type(x) = isbits(x) && _is_builtin_type(typeof(x))

# Expression forms that compute a value without binding a name or splatting, so that an element
# evaluates the same inside the `let` of the chunked code as it does as a call argument.
const _PLAIN_VALUE_HEADS = (
    :call, :ref, :if, :elseif, :block, :tuple, :vect, :hcat, :vcat,
    :row, :comparison, :&&, :||, :curly, :., :kw, :parameters,
)
_is_plain_value(x) = true
_is_plain_value(ex::Expr) = ex.head in _PLAIN_VALUE_HEADS && all(_is_plain_value, ex.args)

# Whether every `create_array` method that the single call could reach is defined here, so that
# a method a package defines for the target type, shape or elements is still called. Methods
# defined after code generation are not seen. Inside a generated function the method table
# cannot be read, so the answer is `false`.
function _only_own_create_array(T, dims)
    call = Tuple{Type{T}, Nothing, Val{length(dims)}, Val{dims}, Vararg{Any}}
    return try
        all(m -> m.module === @__MODULE__, methods(create_array, call))
    catch err
        err isa Union{ErrorException, TypeError} || rethrow()
        false
    end
end

# Literals that are skipped when they are zero: the numbers of Base whose value is determined
# by its type, so that `x === zero(x)` is exactly "a positive zero" (`-0.0` is kept). Other
# number types are emitted like any other element.
const _SkippableZero = Union{
    Bool, _BitIntTypes..., _IEEEFloatTypes...,
    map(T -> Complex{T}, (_BitIntTypes..., _IEEEFloatTypes...))...,
    map(T -> Rational{T}, _BitIntTypes)...,
}
_is_zero_literal(x) = x isa _SkippableZero && x === zero(x)

# An array of `dims` whose elements, except those at the sorted positions `stored` that the
# caller is about to set, are `value` converted to `T`. There is one conversion per element
# unless `T` is a bits type, so that mutable element types are not aliased.
function _filled_array(::Type{T}, value, stored, dims...) where {T}
    arr = Array{T}(undef, dims...)
    if isbitstype(T)
        fill!(arr, convert(T, value))
    else
        next = 1
        for i in eachindex(arr)
            if next <= length(stored) && stored[next] == i
                next += 1
            else
                arr[i] = value
            end
        end
    end
    return arr
end

# A `Vector{T}` of `values`. It specializes on `T` and on each value, so that nothing is boxed
# again when their types are only known at run time. This, `_concat_chunks` and `_scatter` have
# reverse-mode rules (ChainRulesCore extension) whose pullbacks only index, so that AD of the
# pullbacks works too.
_typed_chunk(::Type{T}, values::Vararg{Any, N}) where {T, N} = T[values...]

# The chunks one after the other.
_concat_chunks(chunks::Vector...) = vcat(chunks...)

# An array of `dims` with `values` at the sorted linear `positions` and `value` elsewhere.
function _scatter(values::Vector{T}, value, positions::Vector{Int}, dims::Int...) where {T}
    arr = _filled_array(T, value, positions, dims...)
    for i in eachindex(values, positions)
        arr[positions[i]] = values[i]
    end
    return arr
end

# `T` promoted with the type of `x`, or `nothing` if either is not foldable.
_promote_step(::Type{T}, x::_FoldableNumber) where {T} = promote_type(T, typeof(x))
_promote_step(T, x) = nothing

# `_promote_step` over `xs`. Unrolled, because recursion on `xs...` splats, and so allocates,
# at every step when the element types are not inferred.
@generated function _promote_into(T::Union{Type, Nothing}, xs::Vararg{Any, N}) where {N}
    steps = [:(S = _promote_step(S, xs[$i])) for i in 1:N]
    return :(S = T; $(steps...); S)
end

# Invariants: the element type and values are those of `create_array`. The element type is
# folded here only over `_FoldableNumber`s, with a run of skipped zeros counted once. Any
# other runtime type gets the single `create_array` call with all the operands, which is
# compiled away when the types are known. No local functions, for closure-free compilation, and
# no global names, which an argument of the generated function could shadow.
function _chunked_array_expr(T, elems, dims)
    # Only the most common type of zero literal is skipped, so one fill value suffices, and
    # only when they are at least half of the elements, so that filling is not wasted work.
    zero_types = Any[typeof(x) for x in elems if _is_zero_literal(x)]
    zero_type = isempty(zero_types) ? nothing :
        argmax(T -> count(==(T), zero_types), unique(zero_types))
    if zero_type !== nothing && 2 * count(==(zero_type), zero_types) < length(elems)
        zero_type = nothing
    end
    is_skipped(x) = _is_zero_literal(x) && typeof(x) === zero_type
    # Positions count in iteration order: `elems` may be indexed by `CartesianIndex`.
    nonzero = [i for (i, x) in enumerate(elems) if !is_skipped(x)]
    eltype_var = gensym(:eltype)
    names = Dict(i => gensym(:element) for i in nonzero)
    evaluate = [:($(names[i]) = $x) for (i, x) in enumerate(elems) if !is_skipped(x)]
    # Chunks of the stored elements, converted to the element type, then joined in a tree of
    # bounded fan-out. Nothing is mutated after it is created, so AD sees only pure calls.
    build = Expr[]
    level = Any[]
    for group in (isempty(nonzero) ? [Int[]] : Iterators.partition(nonzero, ARRAY_CHUNK_SIZE))
        chunk = gensym(:chunk)
        push!(build, :($chunk = $_typed_chunk($eltype_var, $((names[i] for i in group)...))))
        push!(level, chunk)
    end
    while length(level) > 1
        level = map(collect(Iterators.partition(level, ARRAY_CHUNK_SIZE))) do group
            joined = gensym(:chunk)
            push!(build, :($joined = $_concat_chunks($(group...))))
            joined
        end
    end
    # The elements and, as one zero each, the runs of skipped zeros between them, in order.
    zero_value = zero_type === nothing ? nothing : zero(zero_type)
    items = Any[]
    for (p, x) in enumerate(elems)
        if is_skipped(x)
            (isempty(items) || items[end] !== zero_value) && push!(items, zero_value)
        else
            push!(items, names[p])
        end
    end
    operands = [is_skipped(x) ? zero_value : names[p] for (p, x) in enumerate(elems)]
    folds = Expr[]
    for group in Iterators.partition(items, ARRAY_CHUNK_SIZE)
        push!(folds, :($eltype_var = $_promote_into($eltype_var, $(group...))))
    end
    values = only(level)
    result = zero_type !== nothing ? :($_scatter($values, $zero_value, $nonzero, $(dims...))) :
        length(dims) == 1 ? values : :($reshape($values, $(dims...)))
    return quote
        let
            $(evaluate...)
            $eltype_var = $(Union{})
            $(folds...)
            if $(===)($eltype_var, $nothing)
                $create_array($T, $nothing, $(Val(length(dims))), $(Val(dims)), $(operands...))
            else
                $(build...)
                $result
            end
        end
    end
end

## Array
@inline function _create_array(::Type{<:Array}, T, ::Val{dims}, elems...) where {dims}
    arr = Array{T}(undef, dims)
    @assert prod(dims) == nfields(elems)
    @inbounds for i in 1:prod(dims)
        arr[i] = elems[i]
    end
    return arr
end

"""
    create_array(similarto, output_eltype, ::Val{ndims}, ::Val{dims}, elems...)

Construct an array with dimensions `dims` and elements `elems`, using `similarto` to
select the array type. `output_eltype` may be `nothing` to infer the element type.

Array packages can support [`MakeArray`](@ref) code generation by defining methods for
their array type.
"""
@inline function create_array(A::Type{<:Array}, T, ::Val, d::Val, elems...)
    return _create_array(A, T, d, elems...)
end

@inline function create_array(A::Type{<:Array}, ::Nothing, ::Val, d::Val{dims}, elems...) where {dims}
    T = promote_type(map(typeof, elems)...)
    return _create_array(A, T, d, elems...)
end

## Vector
#
@inline function create_array(::Type{<:Array}, ::Nothing, ::Val{1}, ::Val{dims}, elems...) where {dims}
    return [elems...]
end

@inline function create_array(::Type{<:Array}, T, ::Val{1}, ::Val{dims}, elems...) where {dims}
    return T[elems...]
end

## Matrix

@inline function create_array(::Type{<:Array}, ::Nothing, ::Val{2}, ::Val{dims}, elems...) where {dims}
    return vhcat(dims, elems...)
end

@inline function create_array(::Type{<:Array}, T, ::Val{2}, ::Val{dims}, elems...) where {dims}
    return typed_vhcat(T, dims, elems...)
end

@inline function create_array(
        ::Type{<:Base.ReinterpretArray}, ::Nothing,
        ::Val{1}, ::Val{dims}, elems...
    ) where {dims}
    return [elems...]
end

@inline function create_array(
        ::Type{<:Base.ReinterpretArray}, T, ::Val{1}, ::Val{dims}, elems...
    ) where {dims}
    return T[elems...]
end


vhcat(sz::Tuple{Int, Int}, x::T, xs::T...) where {T} = typed_vhcat(T, sz, x, xs...)
vhcat(sz::Tuple{Int, Int}, xs::Number...) = typed_vhcat(Base.promote_typeof(xs...), sz, xs...)
vhcat(sz::Tuple{Int, Int}, xs...) = typed_vhcat(Base.promote_eltypeof(xs...), sz, xs...)

function typed_vhcat(::Type{T}, sz::Tuple{Int, Int}, xs...) where {T}
    nr, nc = sz
    a = Matrix{T}(undef, nr, nc)
    k = 1
    for j in 1:nc
        @inbounds for i in 1:nr
            a[i, j] = xs[k]
            k += 1
        end
    end
    return a
end

## Arrays of the special kind
@inline function create_array(A::Type{<:SubArray{T, N, P, I, L}}, S, nd::Val, d::Val, elems...) where {T, N, P, I, L}
    return create_array(P, S, nd, d, elems...)
end

@inline function create_array(A::Type{<:PermutedDimsArray{T, N, perm, iperm, P}}, S, nd::Val, d::Val, elems...) where {T, N, perm, iperm, P}
    return create_array(P, S, nd, d, elems...)
end


@inline function create_array(A::Type{<:Transpose{T, P}}, S, nd::Val, d::Val, elems...) where {T, P}
    return create_array(P, S, nd, d, elems...)
end

@inline function create_array(A::Type{<:Adjoint{T, P}}, S, nd::Val, d::Val, elems...) where {T, P}
    return create_array(P, S, nd, d, elems...)
end

@inline function create_array(A::Type{<:UpperTriangular{T, P}}, S, nd::Val, d::Val, elems...) where {T, P}
    return create_array(P, S, nd, d, elems...)
end

@inline function create_array(::Type{A}, S, ::Val{ND}, ::Val{D}, elems...) where {E, N, I, A <: Base.ReshapedArray{E, N, I}, ND, D}
    return create_array(I, S, Val(ND), Val(D), elems...)
end

## SArray
@inline function create_array(::Type{<:SArray}, ::Nothing, nd::Val, ::Val{dims}, elems...) where {dims}
    return SArray{Tuple{dims...}}(elems)
end

@inline function create_array(::Type{<:SArray}, T, nd::Val, ::Val{dims}, elems...) where {dims}
    return SArray{Tuple{dims...}, T}(elems)
end

## MArray
@inline function create_array(::Type{<:MArray}, ::Nothing, nd::Val, ::Val{dims}, elems...) where {dims}
    return MArray{Tuple{dims...}}(elems)
end

@inline function create_array(::Type{<:MArray}, T, nd::Val, ::Val{dims}, elems...) where {dims}
    return MArray{Tuple{dims...}, T}(elems)
end

## We use a separate type for Sparse Arrays to sidestep the need for
## iszero to be defined on the expression type
@matchable struct MakeSparseArray{S <: AbstractSparseArray} <: CodegenPrimitive
    array::S
end

function search_variables!(buffer, msa::MakeSparseArray; kw...)
    return search_variables!(buffer, msa.array; kw...)
end

"""
    MakeSpaseArray(array)

An expression which creates a `SparseMatrixCSC` or a `SparseVector`.

The generated expression contains the sparsity information of `array`,

it only creates the `nzval` field at run time.
"""
MakeSparseArray

function toexpr(a::MakeSparseArray{<:SparseMatrixCSC}, st)
    sp = a.array
    return :(
        SparseMatrixCSC(
            $(sp.m), $(sp.n),
            $(copy(sp.colptr)), $(copy(sp.rowval)),
            [$(toexpr.(sp.nzval, (st,))...)]
        )
    )
end

function toexpr(a::MakeSparseArray{<:SparseVector}, st)
    sp = a.array
    return :(
        SparseVector(
            $(sp.n),
            $(copy(sp.nzind)),
            [$(toexpr.(sp.nzval, (st,))...)]
        )
    )
end

@matchable struct MakeTuple <: CodegenPrimitive
    elems
end

MakeTuple(x::Tuple) = MakeTuple(collect(x))

"""
    MakeTuple(tup)

Make a Tuple from a tuple of expressions.
"""
MakeTuple

function toexpr(a::MakeTuple, st)
    return :(($(toexpr.(a.elems, (st,))...),))
end

"""
    Multithreaded

A parallelism type for `SpawnFetch` that uses Julia's threading system.

When used with `SpawnFetch{Multithreaded}`, expressions are executed
in parallel using `Threads.@spawn`.

# Examples
```julia
julia> SpawnFetch{Multithreaded}([func1, func2], combine_func)
```

See also: [`SpawnFetch`](@ref)
"""
struct Multithreaded end
"""
    SpawnFetch{ParallelType}(funcs [, args], reduce)

Run every expression in `funcs` in its own task, the expression
should be a `Func` object and is passed to `Threads.Task(f)`.
If `Func` takes arguments, then the arguments must be passed in as `args`--a vector of vector of arguments to each function in `funcs`. We don't use `@spawn` in order to support RuntimeGeneratedFunctions which disallow closures, instead we interpolate these functions or closures as smaller RuntimeGeneratedFunctions.

`reduce` function is used to combine the results of executing `exprs`. A SpawnFetch expression returns the reduced result.


Use `Symbolics.MultithreadedForm` ParallelType from the Symbolics.jl package to get the RuntimeGeneratedFunction version SpawnFetch.

`ParallelType` can be used to define more parallelism types
SymbolicUtils supports `Multithreaded` type. Which spawns
threaded tasks.
"""
struct SpawnFetch{Typ} <: CodegenPrimitive
    exprs::Vector
    args::Union{Nothing, Vector}
    combine
end

function search_variables!(buffer, sf::SpawnFetch; kw...)
    search_variables!(buffer, sf.exprs)
    return search_variables!(buffer, sf.args)
end

(::Type{SpawnFetch{T}})(exprs, combine) where {T} = SpawnFetch{T}(exprs, nothing, combine)

function toexpr(p::SpawnFetch{Multithreaded}, st)
    args = p.args === nothing ? Iterators.repeated((), length(p.exprs)) : p.args
    spawns = map(p.exprs, args) do thunk, xs
        :(Base.Threads.@spawn $(toexpr(thunk, st))($(toexpr.(xs, (st,))...)))
    end
    return quote
        $(toexpr(p.combine, st))(map(fetch, ($(spawns...),))...)
    end
end

"""
    LiteralExpr(ex)

Literally `ex`, an `Expr`. `toexpr` on `LiteralExpr` recursively calls
`toexpr` on any interpolated symbolic expressions.
"""
struct LiteralExpr <: CodegenPrimitive
    ex
end

recurse_expr(ex::Expr, st) = Expr(ex.head, recurse_expr.(ex.args, (st,))...)
recurse_expr(ex, st) = toexpr(ex, st)

function toexpr(exp::LiteralExpr, st)
    return recurse_expr(exp.ex, st)
end

"""
    ForLoop(itervar, range, body)

Generate a `for` loop of the form
```julia
for itervar in range
    body
end
```
"""
struct ForLoop <: CodegenPrimitive
    itervar
    range
    body
end

function search_variables!(buffer, fl::ForLoop; kw...)
    itervar = fl.itervar
    range = fl.range
    body = fl.body

    if itervar isa BasicSymbolic{SymReal}
        search_variables!(buffer, itervar; kw...)
    elseif itervar isa BasicSymbolic{SafeReal}
        search_variables!(buffer, itervar; kw...)
    elseif itervar isa BasicSymbolic{TreeReal}
        search_variables!(buffer, itervar; kw...)
    elseif itervar isa Symbol
    else
        search_variables!(buffer, itervar; kw...)
    end

    if range isa BasicSymbolic{SymReal}
        search_variables!(buffer, range; kw...)
    elseif range isa BasicSymbolic{SafeReal}
        search_variables!(buffer, range; kw...)
    elseif range isa BasicSymbolic{TreeReal}
        search_variables!(buffer, range; kw...)
    elseif range isa Symbol
    else
        search_variables!(buffer, range; kw...)
    end

    return if body isa BasicSymbolic{SymReal}
        search_variables!(buffer, body; kw...)
    elseif body isa BasicSymbolic{SafeReal}
        search_variables!(buffer, body; kw...)
    elseif body isa BasicSymbolic{TreeReal}
        search_variables!(buffer, body; kw...)
    elseif body isa Symbol
    else
        search_variables!(buffer, body; kw...)
    end
end

function toexpr(f::ForLoop, st)
    return :(
        for $(toexpr(f.itervar, st)) in $(toexpr(f.range, st))
            $(toexpr(f.body, st))
        end
    )
end

include("faster_code.jl")

### Code-related utilities

### Common subexprssion evaluation

# A CSE-generated Let can itself be lowered by fast_toexpr. Its bindings must
# remain distinct from the fast emitter's numbered locals.
const CSE_PREFIX = Vector{UInt8}("##cse#")
const CSE_BINDING_PREFIX = Vector{UInt8}("##cse_binding#")
const IDXS_SYM_PREFIX = Vector{UInt8}("_")

function get_numbered_symbol_with_prefix(prefix::Vector{UInt8}, idx)
    buffer = UInt8[]
    sizehint!(buffer, length(prefix) + ndigits(idx))
    append!(buffer, prefix)
    if idx == 0
        push!(buffer, '0')
    end
    while idx > 0
        push!(buffer, '0' + (idx % 10))
        idx = div(idx, 10)
    end
    reverse!(@view(buffer[(length(prefix) + 1):end]))
    return Symbol(buffer)
end

function get_cse_name(idx::Int)
    return get_numbered_symbol_with_prefix(CSE_PREFIX, idx)
end

function codegen_arrayop_indexer(idx::Int)
    return get_numbered_symbol_with_prefix(IDXS_SYM_PREFIX, idx)
end

"""
    newsym!(state::CSEState, ::Type{T})

Generates new symbol of type `T` with unique name in `state`.
"""
@inline function newsym!(state, ::Type{T}, symtype::TypeT, sh::ShapeT) where {T <: SymVariant}
    @nospecialize symtype sh

    idx = state.varid[]
    name = get_numbered_symbol_with_prefix(CSE_BINDING_PREFIX, idx)
    while name in state.reserved
        idx += 1
        name = get_numbered_symbol_with_prefix(CSE_BINDING_PREFIX, idx)
    end
    state.varid[] = idx + 1
    push!(state.reserved, name)
    return Sym{T}(name; type = symtype, shape = sh)
end

"""
    $(TYPEDSIGNATURES)

Return `true` if CSE should descend inside `sym`, which has operation `f`.
"""
function cse_inside_expr(sym, f)
    return true
end

# Keep the branches of `ifelse_branching` out of CSE so they are not hoisted ahead of the
# conditional; the codegen for `ifelse_branching` emits them inside their `if`/`else` arms.
cse_inside_expr(sym, ::typeof(ifelse_branching)) = false

"""
    $(TYPEDSIGNATURES)

Only consulted when `cse_inside_expr` returns `false` for `sym`, which has operation
`f`. Return `true` if CSE should still bind `sym` itself to a temporary variable — so that
multiple references to it share a single computation — while leaving its arguments un-CSEd.
The default `false` leaves the expression fully inline at each reference site.
"""
function cse_bind_expr(sym, f)
    return false
end

# Bind the conditional itself so multiple references share one `if`/`else` instead of
# duplicating it per use site. The branches remain un-CSEd (and therefore lazy).
cse_bind_expr(sym, ::typeof(ifelse_branching)) = true

"""
    $(TYPEDEF)

A struct maintaining the state of CSE across multiple expressions. This allows
leveraging common subexpressions across a hierarchy of codegen constructs.

# Fields

$(TYPEDFIELDS)
"""
struct CSEState
    """
    An ordered list of assignment statements computing intermediate expressions
    for CSE. Also allows `DestructuredArgs` for `Let` CSE.
    """
    sorted_exprs::Vector{Union{Assignment, DestructuredArgs}}
    """
    A mapping of symbolic expression to the LHS in `sorted_exprs` that computes it.
    """
    visited::IdDict{SymbolicUtils.IDType, Union{BasicSymbolic{SymReal}, BasicSymbolic{SafeReal}, BasicSymbolic{TreeReal}}}
    """
    Integer counter, used to generate unique names for intermediate variables.
    """
    varid::Ref{Int}
    """
    Julia identifiers already used by the input, or by a binding generated in
    this state. `newsym!` never generates a name in this set, so a CSE binding
    cannot overwrite a caller argument or an explicit binding that lowers to
    the same identifier. Shared across nested scopes.
    """
    reserved::Set{Symbol}
end

CSEState() = CSEState(Union{Assignment, DestructuredArgs}[], IdDict(), Ref(1), Set{Symbol}())
CSEState(sorted_exprs, visited, varid) = CSEState(sorted_exprs, visited, varid, Set{Symbol}())

# the copy still references the same `varid` Ref and `reserved` set to work in nested scopes
Base.copy(x::CSEState) = CSEState(copy(x.sorted_exprs), copy(x.visited), x.varid, x.reserved)

"""
    $(TYPEDSIGNATURES)

Return a `CSEState` for a new scope inside the one represented by `state`. The new
`CSEState` will use previously-CSEd bindings for expressions only involving variables
outside the new scope, but will generate new bindings for variables defined in this scope.
The new bindings will not affect the outer scope.
"""
function new_scope(state::CSEState)
    state = copy(state)
    empty!(state.sorted_exprs)
    return state
end

function reserve_names!(state::CSEState, expr)
    _collect_reserved_names!(state.reserved, expr, Set{UInt}())
    return nothing
end

function _collect_reserved_names!(reserved::Set{Symbol}, @nospecialize(x), seen::Set{UInt})
    ux = unwrap(x)
    ux === x || return _collect_reserved_names!(reserved, ux, seen)
    return nothing
end
_collect_reserved_names!(reserved::Set{Symbol}, x::Symbol, ::Set{UInt}) = (push!(reserved, x); nothing)
function _collect_reserved_names!(reserved::Set{Symbol}, x::Union{Tuple, NamedTuple}, seen::Set{UInt})
    for el in x
        _collect_reserved_names!(reserved, el, seen)
    end
    return nothing
end
function _collect_reserved_names!(reserved::Set{Symbol}, x::AbstractArray, seen::Set{UInt})
    ux = unwrap(x)
    ux === x || return _collect_reserved_names!(reserved, ux, seen)
    for el in x
        _collect_reserved_names!(reserved, el, seen)
    end
    return nothing
end
function _collect_reserved_names!(reserved::Set{Symbol}, x::AbstractSparseArray, seen::Set{UInt})
    for el in SparseArrays.nonzeros(x)
        _collect_reserved_names!(reserved, el, seen)
    end
    return nothing
end
function _collect_reserved_names!(reserved::Set{Symbol}, x::Pair, seen::Set{UInt})
    _collect_reserved_names!(reserved, x.first, seen)
    _collect_reserved_names!(reserved, x.second, seen)
    return nothing
end
function _collect_reserved_names!(reserved::Set{Symbol}, x::AbstractDict, seen::Set{UInt})
    for (k, v) in x
        _collect_reserved_names!(reserved, k, seen)
        _collect_reserved_names!(reserved, v, seen)
    end
    return nothing
end
function _collect_reserved_names!(reserved::Set{Symbol}, x::Expr, seen::Set{UInt})
    for el in x.args
        _collect_reserved_names!(reserved, el, seen)
    end
    return nothing
end
function _collect_reserved_names!(reserved::Set{Symbol}, expr::BasicSymbolic{T}, seen::Set{UInt}) where {T}
    id = objectid(expr)
    id in seen && return nothing
    push!(seen, id)
    @match expr begin
        BSImpl.Sym(; name) => push!(reserved, name)
        BSImpl.Const(; val) => _collect_reserved_names!(reserved, val, seen)
        BSImpl.Term(; f, args) => begin
            if f isa BasicSymbolic{T}
                _collect_reserved_names!(reserved, f, seen)
            end
            for arg in args
                _collect_reserved_names!(reserved, arg, seen)
            end
        end
        BSImpl.AddMul(; coeff, dict) => begin
            _collect_reserved_names!(reserved, coeff, seen)
            for k in keys(dict)
                _collect_reserved_names!(reserved, k, seen)
            end
        end
        BSImpl.Div(; num, den) => begin
            _collect_reserved_names!(reserved, num, seen)
            _collect_reserved_names!(reserved, den, seen)
        end
        BSImpl.ArrayOp(; output_idx, expr = inner, term) => begin
            for idx in output_idx
                _collect_reserved_names!(reserved, idx, seen)
            end
            _collect_reserved_names!(reserved, @something(term, inner), seen)
        end
        BSImpl.ArrayMaker(; values) => begin
            for val in values
                _collect_reserved_names!(reserved, val, seen)
            end
        end
    end
    return nothing
end
function _collect_reserved_names!(reserved::Set{Symbol}, x::Assignment, seen::Set{UInt})
    _collect_reserved_names!(reserved, x.lhs, seen)
    _collect_reserved_names!(reserved, x.rhs, seen)
    return nothing
end
function _collect_reserved_names!(reserved::Set{Symbol}, x::DestructuredArgs, seen::Set{UInt})
    _collect_reserved_names!(reserved, x.elems, seen)
    _collect_reserved_names!(reserved, x.name, seen)
    return nothing
end
function _collect_reserved_names!(reserved::Set{Symbol}, x::Let, seen::Set{UInt})
    _collect_reserved_names!(reserved, x.pairs, seen)
    _collect_reserved_names!(reserved, x.body, seen)
    return nothing
end
function _collect_reserved_names!(reserved::Set{Symbol}, x::Func, seen::Set{UInt})
    _collect_reserved_names!(reserved, x.args, seen)
    _collect_reserved_names!(reserved, x.kwargs, seen)
    _collect_reserved_names!(reserved, x.body, seen)
    _collect_reserved_names!(reserved, x.pre, seen)
    return nothing
end
function _collect_reserved_names!(reserved::Set{Symbol}, x::SetArray, seen::Set{UInt})
    _collect_reserved_names!(reserved, x.arr, seen)
    _collect_reserved_names!(reserved, x.elems, seen)
    return nothing
end
function _collect_reserved_names!(reserved::Set{Symbol}, x::AtIndex, seen::Set{UInt})
    _collect_reserved_names!(reserved, x.i, seen)
    _collect_reserved_names!(reserved, x.elem, seen)
    return nothing
end
function _collect_reserved_names!(reserved::Set{Symbol}, x::MakeArray, seen::Set{UInt})
    _collect_reserved_names!(reserved, x.elems, seen)
    _collect_reserved_names!(reserved, x.similarto, seen)
    return nothing
end
function _collect_reserved_names!(reserved::Set{Symbol}, x::MakeSparseArray, seen::Set{UInt})
    _collect_reserved_names!(reserved, x.array, seen)
    return nothing
end
function _collect_reserved_names!(reserved::Set{Symbol}, x::MakeTuple, seen::Set{UInt})
    _collect_reserved_names!(reserved, x.elems, seen)
    return nothing
end
function _collect_reserved_names!(reserved::Set{Symbol}, x::SpawnFetch, seen::Set{UInt})
    _collect_reserved_names!(reserved, x.exprs, seen)
    _collect_reserved_names!(reserved, x.args, seen)
    return nothing
end
function _collect_reserved_names!(reserved::Set{Symbol}, x::LiteralExpr, seen::Set{UInt})
    _collect_reserved_names!(reserved, x.ex, seen)
    return nothing
end
function _collect_reserved_names!(reserved::Set{Symbol}, x::ForLoop, seen::Set{UInt})
    _collect_reserved_names!(reserved, x.itervar, seen)
    _collect_reserved_names!(reserved, x.range, seen)
    _collect_reserved_names!(reserved, x.body, seen)
    return nothing
end

"""
$(SIGNATURES)

Perform a topological sort on a symbolic expression represented as a Directed Acyclic
Graph (DAG).

This function takes a symbolic expression `graph` (potentially containing shared common
sub-expressions) and returns an array of `Assignment` objects.  Each `Assignment`
represents a node in the sorted order, assigning a fresh symbol to its corresponding
expression. The order ensures that all dependencies of a node appear before the node itself
in the array.

Hash consing is assumed, meaning that structurally identical expressions are represented by
the same object in memory. This allows for efficient equality checks using `IdDict`.
"""
function topological_sort(graph)
    state = CSEState()
    reserve_names!(state, graph)
    cse!(graph, state)
    return state.sorted_exprs
end

"""
    $(TYPEDSIGNATURES)

Perform common subexpression elimination on an expression.

This optimization identifies repeated subexpressions and replaces them with
variables to avoid redundant computation.

# Arguments
- `expr`: The expression to optimize

# Returns
An optimized expression with common subexpressions eliminated

# Examples
```julia-repl
julia> expr = :(sin(x) + sin(x) * cos(y))
julia> cse(expr)  # sin(x) is computed only once
```
"""
function cse(expr)
    state = CSEState()
    reserve_names!(state, expr)
    newexpr = cse!(expr, state)
    return apply_cse(newexpr, state)
end

"""
    $(TYPEDSIGNATURES)

Given a CSEd expression `newexpr` and the corresponding `state`, return an equivalent
expression with optimized computation.

This is also used when introducing new scopes in subexpressions.
"""
function apply_cse(newexpr, state::CSEState)
    # we special-case an empty `sorted_exprs` because e.g. if `expr` is a `Func`, it will
    # introduce a new scope and not add bindings to `state`. We don't want to wrap it
    # in a `Let`.
    isempty(state.sorted_exprs) && return newexpr
    return Let(state.sorted_exprs, newexpr, false)
end

"""
    cse!(x, state::CSEState)

Perform CSE on `x`, updating `state` with the required assignments and returning the
modified `x`. The returned value should be computable given the assignments in `state`
and should have the same type as `x`.
"""
function cse! end

function cse!(expr::BasicSymbolic{T}, state::CSEState) where {T}
    cached = get(state.visited, expr.id, nothing)
    cached === nothing || return cached::BasicSymbolic{T}
    result = _cse_compute(expr, state)::BasicSymbolic{T}
    state.visited[expr.id] = result
    return result
end

function _cse_compute(expr::BasicSymbolic{T}, state::CSEState) where {T}
    return @match expr begin
        BSImpl.Const(; val) => begin
            # Scalar numbers stay literal: a hoisted exponent would hide it from `^`
            # lowering, which needs a literal to emit `Base.literal_pow`.
            val isa Number && return expr
            new_expr = expr
            sym = newsym!(state, T, symtype(new_expr), shape(new_expr))
            push!(state.sorted_exprs, sym ← new_expr)
            return sym
        end
        BSImpl.Sym() => return expr
        BSImpl.ArrayOp(; term) => if term === nothing
            sym = newsym!(state, T, symtype(expr), shape(expr))
            push!(state.sorted_exprs, sym ← expr)
            return sym
        else
            return cse!(term, state)
        end
        BSImpl.ArrayMaker(; regions, values, type, shape) => begin
            values = copy(parent(values))
            for i in eachindex(values)
                values[i] = cse!(values[i], state)::BasicSymbolic{T}
            end
            return BSImpl.ArrayMaker{T}(regions, values; type, shape)
        end
        BSImpl.Term(; f, args, type, shape) && if f === SymbolicUtils.array_literal end => begin
            args = copy(args)
            # don't CSE the size
            for i in Iterators.drop(eachindex(args), 1)
                args[i] = cse!(args[i], state)::BasicSymbolic{T}
            end
            sym = newsym!(state, T, type, shape)
            push!(state.sorted_exprs, sym ← BSImpl.Term{T}(f, args; type, shape))
            return sym
        end
        BSImpl.Term(; f, args, type = atype, shape = ashape) && if f === with_allocator end => begin
            allocop = @match args[2] begin
                BSImpl.Term(; f = finner, args = argsinner, shape, type) && if finner === SymbolicUtils.array_literal end => begin
                    argsinner = copy(argsinner)
                    for i in Iterators.drop(eachindex(argsinner), 1)
                        argsinner[i] = cse!(argsinner[i], state)::BasicSymbolic{T}
                    end
                    BSImpl.Term{T}(finner, argsinner; type, shape)
                end
                BSImpl.ArrayOp() => args[2]
                BSImpl.ArrayMaker(; regions, values, type, shape) => begin
                    values = copy(parent(values))
                    for i in eachindex(values)
                        values[i] = cse!(values[i], state)::BasicSymbolic{T}
                    end
                    BSImpl.ArrayMaker{T}(regions, values; type, shape)
                end
            end

            return BSImpl.Term{T}(with_allocator, ArgsT{T}((args[1], allocop)); type = atype, shape = ashape)
        end
        _ => begin
            op = operation(expr)
            args = arguments(expr)
            if op isa BasicSymbolic{T}
                SymbolicUtils.is_function_symbolic(op) || return expr
            end
            if !(cse_inside_expr(expr, op)::Bool)
                cse_bind_expr(expr, op)::Bool || return expr
                # Bind the node as-is (arguments un-CSEd) so references share one
                # computation. `cse!` caches the binding by node id, so every reference
                # in this scope resolves to the same temporary.
                sym = newsym!(state, T, symtype(expr), shape(expr))
                push!(state.sorted_exprs, sym ← expr)
                return sym
            end
            args = copy(parent(args))
            for i in eachindex(args)
                args[i] = cse!(args[i], state)::BasicSymbolic{T}
            end
            # use `term` instead of `maketerm` because we only care about the operation being performed
            # and not the representation. This avoids issues with `newsym` symbols not having sizes, etc.
            new_expr = Term{T}(op, args; type = symtype(expr), shape = shape(expr))
            sym = newsym!(state, T, symtype(expr), shape(expr))
            push!(state.sorted_exprs, sym ← new_expr)
            return sym
        end
    end
end

cse!(x, ::CSEState) = x
cse!(x::Expr, ::CSEState) = x
cse!(x::LiteralExpr, ::CSEState) = x

cse!(x::CodegenPrimitive, state::CSEState) = throw(MethodError(cse!, (x, state)))

cse!(x::AbstractRange, ::CSEState) = x
function cse!(x::AbstractArray, state::CSEState)
    ux = SymbolicUtils.unwrap(x)
    if ux !== x
        return cse!(ux, state)
    end
    res = map(Base.Fix2(cse!, state), x)
    return res
end

function cse!(x::AbstractSparseArray, state::CSEState)
    I, J, V = findnz(x)
    V = map(Base.Fix2(cse!, state), V)
    return SparseArrays.sparse(I, J, V, size(x)...)
end

function cse!(x::Tuple, state::CSEState)
    res = map(Base.Fix2(cse!, state), x)
    return res
end

function cse!(x::MakeArray, state::CSEState)
    elems = x.elems
    if elems isa Vector{BasicSymbolic{SymReal}}
        return MakeArray(cse!(elems, state), x.similarto, x.output_eltype)
    elseif elems isa Matrix{BasicSymbolic{SymReal}}
        return MakeArray(cse!(elems, state), x.similarto, x.output_eltype)
    else
        return MakeArray(cse!(elems, state), x.similarto, x.output_eltype)
    end
end

function cse!(x::SetArray, state::CSEState)
    elems = x.elems
    if elems isa Vector{BasicSymbolic{SymReal}}
        return SetArray(x.inbounds, x.arr, cse!(elems, state), x.return_arr)
    elseif elems isa Matrix{BasicSymbolic{SymReal}}
        return SetArray(x.inbounds, x.arr, cse!(elems, state), x.return_arr)
    elseif elems isa Vector{AtIndex}
        return SetArray(x.inbounds, x.arr, cse!(elems, state), x.return_arr)
    elseif elems isa Matrix{AtIndex}
        return SetArray(x.inbounds, x.arr, cse!(elems, state), x.return_arr)
    else
        return SetArray(x.inbounds, x.arr, cse!(elems, state), x.return_arr)
    end
end

function cse!(x::MakeSparseArray, state::CSEState)
    arr = x.array
    if arr isa SparseMatrixCSC{BasicSymbolic{SymReal}, Int}
        return MakeSparseArray(cse!(arr, state))
    else
        return MakeSparseArray(cse!(arr, state))
    end
end

function cse!(x::Assignment, state::CSEState)
    lhs = x.lhs
    rhs = x.rhs
    if rhs isa BasicSymbolic{SymReal}
        result = Assignment(lhs, cse!(rhs, state))
    elseif rhs isa Vector{BasicSymbolic{SymReal}}
        result = Assignment(lhs, cse!(rhs, state))
    elseif rhs isa Matrix{BasicSymbolic{SymReal}}
        result = Assignment(lhs, cse!(rhs, state))
    elseif rhs isa Let
        result = Assignment(lhs, cse!(rhs, state))
    elseif rhs isa MakeArray
        result = Assignment(lhs, cse!(rhs, state))
    elseif rhs isa SetArray
        result = Assignment(lhs, cse!(rhs, state))
    else
        result = Assignment(lhs, cse!(rhs, state))
    end
    if lhs isa BasicSymbolic{SymReal}
        state.visited[lhs.id] = lhs
    elseif lhs isa BasicSymbolic{SafeReal}
        state.visited[lhs.id] = lhs
    elseif lhs isa BasicSymbolic{TreeReal}
        state.visited[lhs.id] = lhs
    end
    return result
end

function cse!(x::DestructuredArgs, state::CSEState)
    name = x.name
    if name isa BasicSymbolic{SymReal}
        return DestructuredArgs(x.elems, x.inds, cse!(name, state), x.inbounds, x.create_bindings)
    elseif name isa BasicSymbolic{SafeReal}
        return DestructuredArgs(x.elems, x.inds, cse!(name, state), x.inbounds, x.create_bindings)
    elseif name isa BasicSymbolic{TreeReal}
        return DestructuredArgs(x.elems, x.inds, cse!(name, state), x.inbounds, x.create_bindings)
    elseif name isa Symbol
        return DestructuredArgs(x.elems, x.inds, cse!(name, state), x.inbounds, x.create_bindings)
    elseif name isa Expr
        return DestructuredArgs(x.elems, x.inds, cse!(name, state), x.inbounds, x.create_bindings)
    else
        return DestructuredArgs(x.elems, x.inds, cse!(name, state), x.inbounds, x.create_bindings)
    end
end

function cse!(x::Let, state::CSEState)
    reserve_names!(state, x)
    state = new_scope(state)
    # `Let` introduces a new scope. For each assignment `p` in `x.pairs`, we CSE it
    # and then append it to the new assignments from CSE. This is because the assignments
    # are imperative, so the CSE assignments for a given `p` can include previous `p`,
    # preventing us from simply wrapping the `Let` in another `Let`.
    for p in x.pairs
        if p isa Assignment
            push!(state.sorted_exprs, cse!(p, state))
        elseif p isa DestructuredArgs
            push!(state.sorted_exprs, cse!(p, state))
        else
            _unreachable()
        end
    end
    body = x.body
    if body isa BasicSymbolic{SymReal}
        return Let(state.sorted_exprs, cse!(body, state), x.let_block)
    elseif body isa BasicSymbolic{SafeReal}
        return Let(state.sorted_exprs, cse!(body, state), x.let_block)
    elseif body isa BasicSymbolic{TreeReal}
        return Let(state.sorted_exprs, cse!(body, state), x.let_block)
    elseif body isa Vector{BasicSymbolic{SymReal}}
        return Let(state.sorted_exprs, cse!(body, state), x.let_block)
    elseif body isa Matrix{BasicSymbolic{SymReal}}
        return Let(state.sorted_exprs, cse!(body, state), x.let_block)
    elseif body isa Let
        return Let(state.sorted_exprs, cse!(body, state), x.let_block)
    elseif body isa MakeArray
        return Let(state.sorted_exprs, cse!(body, state), x.let_block)
    elseif body isa ForLoop
        return Let(state.sorted_exprs, cse!(body, state), x.let_block)
    elseif body isa Symbol
        return Let(state.sorted_exprs, cse!(body, state), x.let_block)
    elseif body isa Expr
        return Let(state.sorted_exprs, cse!(body, state), x.let_block)
    elseif body isa Nothing
        return Let(state.sorted_exprs, cse!(body, state), x.let_block)
    else
        return Let(state.sorted_exprs, cse!(body, state), x.let_block)
    end
end

function cse!(x::Func, state::CSEState)
    reserve_names!(state, x)
    state = new_scope(state)
    body = x.body
    if body isa BasicSymbolic{SymReal}
        return Func(x.args, x.kwargs, apply_cse(cse!(body, state), state), x.pre)
    elseif body isa BasicSymbolic{SafeReal}
        return Func(x.args, x.kwargs, apply_cse(cse!(body, state), state), x.pre)
    elseif body isa BasicSymbolic{TreeReal}
        return Func(x.args, x.kwargs, apply_cse(cse!(body, state), state), x.pre)
    elseif body isa Vector{BasicSymbolic{SymReal}}
        return Func(x.args, x.kwargs, apply_cse(cse!(body, state), state), x.pre)
    elseif body isa Matrix{BasicSymbolic{SymReal}}
        return Func(x.args, x.kwargs, apply_cse(cse!(body, state), state), x.pre)
    elseif body isa Let
        return Func(x.args, x.kwargs, apply_cse(cse!(body, state), state), x.pre)
    elseif body isa MakeArray
        return Func(x.args, x.kwargs, apply_cse(cse!(body, state), state), x.pre)
    elseif body isa ForLoop
        return Func(x.args, x.kwargs, apply_cse(cse!(body, state), state), x.pre)
    elseif body isa Symbol
        return Func(x.args, x.kwargs, apply_cse(cse!(body, state), state), x.pre)
    elseif body isa Expr
        return Func(x.args, x.kwargs, apply_cse(cse!(body, state), state), x.pre)
    elseif body isa Nothing
        return Func(x.args, x.kwargs, apply_cse(cse!(body, state), state), x.pre)
    else
        return Func(x.args, x.kwargs, apply_cse(cse!(body, state), state), x.pre)
    end
end

function cse!(x::AtIndex, state::CSEState)
    return AtIndex(cse!(x.i, state), cse!(x.elem, state))
end

function cse!(x::MakeTuple, state::CSEState)
    return MakeTuple(cse!(x.elems, state))
end

function cse!(x::SpawnFetch{T}, state::CSEState) where {T}
    # SpawnFetch is special. We want to CSE the individual functions independently, since
    # they shouldn't refer to global state. The arguments use `state`.
    return SpawnFetch{T}(map(cse, x.exprs), cse!(x.args, state), x.combine)
end

function cse!(x::ForLoop, state::CSEState)
    reserve_names!(state, x)
    # cse the range with current scope, CSE the body with a new scope
    new_state = new_scope(state)
    return ForLoop(x.itervar, cse!(x.range, state), apply_cse(cse!(x.body, new_state), new_state))
end

"""
    OptimizationRule(name, detector, transformer, priority[, options])

Defines an optimization rule with:
- `name`: A string identifier for the optimization.
- `detector`: A function that detects patterns in the IR.
- `transformer`: A function that transforms the IR based on detected patterns, and returns updated IR
- `priority`: Integer priority (higher = applied first)
- `options`: User specified configuration for the rule, `nothing` by default

The detector function should implement the signature

```julia
detector(expr::Code.Let, state::Code.CSEState) -> Union{Nothing, Vector{<:AbstractMatched}}
```

Likewise, the transformer function should implement the signature

```julia
transformer(expr::Code.Let, match_data::Union{Nothing, Vector{<:AbstractMatched}}, state::Code.CSEState) -> Code.Let
```

If `options !== nothing` it is passed as a trailing argument to both, so the
corresponding methods need to accept it.
"""
struct OptimizationRule{D, T, O}
    name::String
    detector::D
    transformer::T
    priority::Int
    options::O
end

function OptimizationRule(name, detector, transformer, priority)
    return OptimizationRule(name, detector, transformer, priority, nothing)
end

"""
    $(TYPEDSIGNATURES)

Return `rule` with its options replaced by `options`.
"""
function with_options(rule::OptimizationRule, options)
    return OptimizationRule(rule.name, rule.detector, rule.transformer, rule.priority, options)
end

run_detector(rule::OptimizationRule{D, T, Nothing}, args...) where {D, T} = rule.detector(args...)
run_detector(rule::OptimizationRule, args...) = rule.detector(args..., rule.options)

run_transformer(rule::OptimizationRule{D, T, Nothing}, args...) where {D, T} = rule.transformer(args...)
run_transformer(rule::OptimizationRule, args...) = rule.transformer(args..., rule.options)

abstract type AbstractMatched end

function apply_substitution_map(expr::Code.Let, substitution_map::Dict)
    return substitute_in_ir(expr, substitution_map)
end

function substitute_in_ir(s::Symbol, substitution_map::Dict)
    return get(substitution_map, s, s)
end

function substitute_in_ir_base(s, substitution_map::Dict)
    return if haskey(substitution_map, s)
        v = substitution_map[s]
        if issym(v)
            v
        else
            add_worker(vartype(first(v)), v)
        end
    else
        s
    end
end

function substitute_in_ir(expr, substitution_map::Dict)
    if iscall(expr)
        new_args = map(arguments(expr)) do arg
            substitute_in_ir(arg, substitution_map)
        end
        return Term{vartype(expr)}(operation(expr), new_args; type = symtype(expr))
    elseif issym(expr)
        substitute_in_ir_base(expr, substitution_map)
    else
        expr
    end
end

function substitute_in_ir(x::Code.Assignment, substitution_map::Dict)
    new_lhs = substitute_in_ir(Code.lhs(x), substitution_map)
    new_rhs = substitute_in_ir(Code.rhs(x), substitution_map)
    return Code.Assignment(new_lhs, new_rhs)
end

"""
    substitute_in_ir(expr::Code.Let, substitution_map::Dict) -> Code.Let

Recursively substitutes variables in the IR `expr` according to `substitution_map`.
"""
function substitute_in_ir(expr::Code.Let, substitution_map::Dict)
    isempty(substitution_map) && return expr

    new_pairs = map(expr.pairs) do p
        substitute_in_ir(p, substitution_map)
    end
    new_body = substitute_in_ir(expr.body, substitution_map)
    return Code.Let(new_pairs, new_body, expr.let_block)
end

Base.isempty(l::Code.Let) = isempty(l.pairs)

# Apply optimization rules during CSE
function apply_optimization_rule(expr::Code.Let, state::Union{Code.CSEState, Code.LazyState}, rules::OptimizationRule)
    match_data = run_detector(rules, expr, state)
    if match_data !== nothing
        return run_transformer(rules, expr, match_data, state)
    end

    return expr
end
apply_optimization_rule(expr::Code.Let, state::Union{Code.CSEState, Code.LazyState}, rules::Nothing) = expr

function apply_optimization_rule(func::Code.Func, state, rule)
    return Func(
        func.args, func.kwargs,
        apply_optimization_rule(func.body, state, rule),
        func.pre
    )
end

apply_optimization_rules(expr, state, ::Nothing) = expr
function apply_optimization_rules(expr, state, rules)
    isnothing(rules) && return expr
    isempty(rules) && return expr
    for rule in sort(rules, by = x -> x.priority)
        expr_new = apply_optimization_rule(expr, state, rule)
        expr = expr_new
    end

    return expr
end

apply_optimization_rules(ir::IRStructure, expr::Any, ::Nothing) = ir, expr
function apply_optimization_rule(ir::IRStructure, expr, rules)
    match_data = run_detector(rules, ir, expr)
    if match_data !== nothing
        new_ir, new_expr = run_transformer(rules, ir, expr, match_data)
        return new_ir, new_expr
    end

    return ir, expr
end

function apply_optimization_rules(ir::IRStructure, expr, rules)
    isnothing(rules) && return ir, expr
    isempty(rules) && return ir, expr
    for rule in sort(rules, by = x -> x.priority)
        ir_new, expr_new = apply_optimization_rule(ir, expr, rule)
        expr = expr_new
        ir = ir_new
    end

    return ir, expr
end

@public LazyState, create_array, cse_inside_expr, fast_toexpr, function_to_expr, get_rewrites
@public supports_with_allocator, with_allocator, with_options
# Extension points for the IR/`CodegenState` codegen path (parallel to `function_to_expr`).
@public CodegenState, codegen!, codegen_function!, is_elementwise_call
# Helpers that the `codegen_function!` implementer contract documents and requires.
@public declare!, enter_scope, exit_scope!, rollback!
@public FUSE_BROADCASTS_KEY, FUSE_UNALIAS_KEY, FUSE_OUTPUT_ELTYPE_KEY, USE_LITERAL_POW_KEY
@public SCALAR_WRITE_TABLES_KEY, EAGER_SCALAR_WRITES_KEY

end
