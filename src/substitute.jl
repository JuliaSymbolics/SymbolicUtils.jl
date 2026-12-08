"""
    Substituter{Fold}

An abstract supertype for functors that perform substitution operations on symbolic
expressions. This can also be used as a constructor for the functor used by
[`substitute`](@ref). `Fold` corresponds to the `fold` keyword of `substitute`. Passing
`fold = Val(true)` corresponds to `Substituter{true}` (and similarly for `Val(false)`). To
define substitution rules for custom types that wrap/contain [`BasicSymbolic`](@ref),
define methods for this abstract type. For example,

```julia
struct Equation
    lhs::BasicSymbolic{SymReal}
    rhs::BasicSymbolic{SymReal}
end

function (subst::Substituter)(eq::Equation)
    return Equation(subst(eq.lhs), subst(eq.rhs))
end
```

Custom substitution algorithms should define functors that subtype `Substituter`. For
example, a functor may be defined for substituting until the expression reaches a fixpoint.
These functors should then implement:
- `(s::Substituter{Fold})(ex::BasicSymbolic{T}) where {T}` to perform the appropriate
  substitution on the given symbolic expression.
- `get_substitution_dict(::Substituter)` returning an `AbstractDict` of the substitution rules.

Instead of repeatedly calling `substitute` with the same rules, it is usually more
efficient to build a `Substituter` and reuse it.

`Substituter` is also allowed to cache intermediate results as necessary. When
constructing `Substituter` with an `AbstractDict`, it will alias the provided
mapping. Mutating the map such that the identity of the substitution rules
changes invalidates the substituter. It can be reused by clearing the
cache using [`SymbolicUtils.clear_cache!`](@ref).

The caching is only available when the [`SymbolicUtils.vartype`](@ref) of the
expressions is inferable from the substitution rules, or explicitly specified.
As long as either the keys or values of the substitution rules are all
`BasicSymbolic{T}` (for some `T`) the automatic inference will work. To allow
the inference to work for your custom wrapper type, implement
[`SymbolicUtils.infer_vartype`](@ref). For example:

```julia
struct Num <: Real
  inner::BasicSymbolic{SymReal}
end

SymbolicUtils.infer_vartype(::Type{Num}) = SymReal
```

Alternatively, the vartype can be provided as the third positional argument
to the `Substituter` constructor.

# Extended help

The following is internal details of `Substituter` and should not be relied on
as public API.

## Fields

$TYPEDFIELDS
"""
abstract type Substituter{Fold} end

struct DefaultSubstituter{Fold, D <: AbstractDict, F, C} <: Substituter{Fold}
    """
    The `AbstractDict` of substitution rules.
    """
    dict::D
    """
    The filter function to eliminate trees that do not need substitution.
    """
    filter::F
    """
    Cache of intermediate results.
    """
    cache::C
end

"""
    $TYPEDSIGNATURES

Clear the cached values associated with `subst`. See the documentation of
[`SymbolicUtils.Substituter`](@ref) for more details.
"""
function clear_cache!(subst::DefaultSubstituter)
    empty!(subst.cache)
end

"""
    $TYPEDSIGNATURES

Get an `AbstractDict` of the substitution rules for the given
[`SymbolicUtils.Substituter`](@ref).
"""
get_substitution_dict(s::DefaultSubstituter) = s.dict

"""
    infer_vartype(x)

Return the symbolic vartype inferred from `x`. Custom wrapper types used as
substitution keys or values should define a method on `typeof(x)` that returns
the corresponding symbolic vartype, or `Nothing` when no inference is
available.
"""
infer_vartype(x) = infer_vartype(typeof(x))
infer_vartype(::Type{T}) where {T} = Nothing
function infer_vartype(::Type{D}) where {K, V, D <: AbstractDict{K, V}}
    T = infer_vartype(K)
    if T !== Nothing
        return T
    end
    T = infer_vartype(V)
    if T !== Nothing
        return T
    end
    return Nothing
end
infer_vartype(::Type{BasicSymbolic{T}}) where {T} = T

# This exists more for backward compat than anything
Substituter{Fold}(args...) where {Fold} = DefaultSubstituter{Fold}(args...)

"""
    $METHODLIST
"""
@inline DefaultSubstituter{Fold}(d) where {Fold} = DefaultSubstituter{Fold}(d, default_substitute_filter)
@inline function DefaultSubstituter{Fold}(d::AbstractDict, filter::F, ::Type{Nothing}) where {Fold, F}
    return DefaultSubstituter{Fold, typeof(d), F, Nothing}(d, filter, nothing)
end
@inline function DefaultSubstituter{Fold}(d::AbstractDict, filter::F, ::Type{T}) where {Fold, F, T}
    # Since `substitute` retains metadata, this needs to be an `IdDict`. Otherwise, keys
    # with different metadata get cached to the same result.
    return DefaultSubstituter{Fold, typeof(d), F, IdDict{BasicSymbolic{T}, BasicSymbolic{T}}}(
        d, filter, IdDict{BasicSymbolic{T}, BasicSymbolic{T}}()
    )
end
@inline function DefaultSubstituter{Fold}(d::AbstractDict, filter) where {Fold}
    return DefaultSubstituter{Fold}(d, filter, infer_vartype(d))
end
@inline function DefaultSubstituter{Fold}(d::Pair, filter::F) where {Fold, F}
    DefaultSubstituter{Fold}(OrderedDict(d), filter)
end
@inline function DefaultSubstituter{Fold}(d::AbstractArray{<:Pair}, filter::F) where {Fold, F}
    DefaultSubstituter{Fold}(OrderedDict(d), filter)
end

function (s::Substituter)(ex)
    return get(get_substitution_dict(s), ex, ex)
end

function (s::Substituter)(ex::AbstractArray)
    [s(x) for x in ex]
end

function (s::Substituter)(ex::SparseMatrixCSC)
    I, J, V = findnz(ex)
    V = s(V)
    m, n = size(ex)
    return sparse(I, J, V, m, n)
end

function (s::DefaultSubstituter{Fold})(ex::BasicSymbolic{T}) where {T, Fold}
    result = unwrap(get(s.dict, ex, nothing))
    result === nothing || return Const{T}(result)
    iscall(ex) || return ex
    s.filter(ex) || return ex
    if s.cache !== nothing
        result = get(s.cache, ex, nothing)
        result === nothing || return result
    end
    op = operation(ex)
    # We need to `unwrap_const` because `op` could be a symbolic function with
    # a substitution in `s.dict`, in which case this method will be called recursively
    # and return a symbolic result.
    _op = unwrap_const(s(op))

    args = arguments(ex)
    dirty = false
    can_fold = !(_op isa BasicSymbolic{T})
    newargs = parent(args)
    for i in eachindex(args)
        arg = args[i]
        # This is `unsafe` because comparing `Const` equality is cheap, and we don't want to
        # pay the cost of hashconsing if it is identical.
        newarg = Const{T}(s(arg); unsafe = true)
        if arg === newarg || @manually_scope COMPARE_FULL => true isequal(arg, newarg)::Bool true
            can_fold &= isconst(arg)
            continue
        end
        newarg = hashcons(newarg)
        if !dirty
            newargs = copy(parent(args))::ArgsT{T}
        end
        dirty = true
        can_fold &= isconst(newarg)
        newargs[i] = newarg
    end
    if dirty && op === _replicated_column_entry && _op === op
        _normalize_replicated_entry!(ex, newargs)
    end
    dirty |= op !== _op
    result = if dirty || can_fold || (Fold && _op === _replicated_column_entry && _can_fold_replicated_column(newargs))
        if Fold
            combine_fold(T, _op, newargs, metadata(ex), can_fold)::BasicSymbolic{T}
        else
            maketerm(BasicSymbolic{T}, _op, newargs, metadata(ex))::BasicSymbolic{T}
        end
    else
        ex
    end
    if s.cache !== nothing
        s.cache[ex] = result
    end
    return result
end

function combine_fold(::Type{T}, op, args::Union{ROArgsT{T}, ArgsT{T}}, meta::MetadataT, can_fold::Bool) where {T}
    @nospecialize op args meta
    if can_fold
        if length(args) == 1
            Const{T}(op(unwrap_const(args[1])))
        elseif length(args) == 2
            Const{T}(op(unwrap_const(args[1]), unwrap_const(args[2])))
        elseif length(args) == 3
            Const{T}(op(unwrap_const(args[1]), unwrap_const(args[2]), unwrap_const(args[3])))
        else
            Const{T}(op(unwrap_const.(args)...))
        end
    else
        maketerm(BasicSymbolic{T}, op, args, meta)::BasicSymbolic{T}
    end
end

"""
    $TYPEDSIGNATURES

The default filter function used by [`substitute`](@ref) to determine whether to substitute
within an expression. Returns `false` for expressions that are `Term`s with an `Operator` as
the operation (preventing substitution within operator calls), and `true` otherwise.

# Arguments
- `ex::BasicSymbolic{T}`: The expression to check.

# Returns
- `Bool`: `false` if the expression should not be substituted into, `true` otherwise.
"""
@inline function default_substitute_filter(ex::BasicSymbolic{T}) where {T}
    @match ex begin
        BSImpl.Term(; f) && if f isa Operator end => false
        BSImpl.Term(; f) && if f isa BasicSymbolic{T} end => is_function_symbolic(f)
        _ => true
    end
end

"""
    substitute(expr, dict; fold=Val(false))

substitute any subexpression that matches a key in `dict` with
the corresponding value. If `fold=Val(false)`,
expressions which can be evaluated won't be evaluated.

Folding functions and filters must be stateless.

```julia-repl
julia> substitute(1+sqrt(y), Dict(y => 2), fold=Val(true))
2.414213562373095
julia> substitute(1+sqrt(y), Dict(y => 2), fold=Val(false))
1 + sqrt(2)
```
"""
function substitute(expr, dict; fold::Val{Fold}=Val{false}(), filterer=default_substitute_filter) where {Fold}
    # This is kind of ugly (inlines some of the constructor logic of `DefaultSubstituter` but is needed to avoid runtime subtyping in
    # when calling this function. It makes a very big difference in runtime.
    d = dict isa AbstractDict ? dict : OrderedDict(dict)
    isempty(d) && !Fold && return expr
    VT = infer_vartype(d)
    # If the rules don't determine the vartype, take it from the expression.
    if VT === Nothing && expr isa BasicSymbolic
        VT = vartype(expr)
    end
    if VT === Nothing
        sub = DefaultSubstituter{Fold, typeof(d), typeof(filterer), Nothing}(d, filterer, nothing)
    else
        cache = IdDict{BasicSymbolic{VT}, BasicSymbolic{VT}}()
        sub = DefaultSubstituter{Fold, typeof(d), typeof(filterer), typeof(cache)}(d, filterer, cache)
    end
    return sub(expr)
end

const EMPTY_DICT = Dict{Int, Int}()

"""
    evaluate(expr; filterer = default_substitute_filter)

Evaluate a symbolic expression using the standard substitution and folding
machinery without replacing any variables. `filterer` controls which symbolic
nodes may be folded. The result is the folded expression or value returned by
`substitute` with `fold = Val(true)`.
"""
function evaluate(expr; filterer = default_substitute_filter)
    return substitute(expr, EMPTY_DICT; fold = Val{true}(), filterer)
end

"""
    $TYPEDSIGNATURES

Recursively search an expression tree to determine if any subexpression satisfies a given
predicate. This function traverses the expression tree and returns `true` if the predicate
returns `true` for any node in the tree.

# Arguments
- `predicate::F`: A function that takes an expression and returns a `Bool`.
- `expr::BasicSymbolic`: The expression to search.

# Keyword Arguments
- `recurse::G=iscall`: A function determining whether to recurse into a subexpression.
- `default::Bool=false`: The default value to return if the expression is not a call or
  recursion is prevented.

# Returns
- `Bool`: `true` if any subexpression satisfies the predicate, `false` otherwise.
"""
function query(predicate::F, expr::BasicSymbolic{T}; recurse::G = iscall, default::Bool = false) where {F, G, T}
    return _query(predicate, expr, recurse, default, nothing)
end
query(predicate::F, expr; kw...) where {F} = predicate(expr)

function _query(predicate::F, expr::BasicSymbolic{T}, recurse::G, default::Bool,
        _seen::Union{Base.IdSet{BasicSymbolic{T}}, Nothing}) where {F, G, T}
    predicate(expr) && return true
    iscall(expr) || return default
    recurse(expr) || return default

    # A node in `seen` was already explored
    # without ending the query, so revisiting cannot change the result.
    if _seen === nothing
        seen = Base.IdSet{BasicSymbolic{T}}()
    else
        seen = _seen
        expr in seen && return false
    end
    push!(seen, expr)

    return @match expr begin
        BSImpl.Term(; f, args) => begin
            for arg in args
                _query(predicate, arg, recurse, default, seen) && return true
            end
            false
        end
        BSImpl.AddMul(; dict) => begin
            for arg in keys(dict)
                _query(predicate, arg, recurse, default, seen) && return true
            end
            false
        end
        BSImpl.Div(; num, den) => _query(predicate, num, recurse, default, seen) || _query(predicate, den, recurse, default, seen)
        BSImpl.ArrayOp(; expr = inner_expr, term) => begin
            _query(predicate, @something(term, inner_expr), recurse, default, seen)
        end
        BSImpl.ArrayMaker(; values) => begin
            for arg in values
                _query(predicate, arg, recurse, default, seen) && return true
            end
            false
        end
    end
end
_query(predicate::F, expr, recurse, default::Bool, _seen) where {F} = predicate(expr)


search_variables!(buffer, expr; kw...) = nothing

"""
    $(TYPEDSIGNATURES)

The default `is_atomic` predicate for [`search_variables!`](@ref). `ex` is considered
atomic if one of the following conditions is true:
- It is a `Sym` and not an internal index variable for an arrayop
- It is a `Term`, the operation is a `BasicSymbolic` and the operation represents a
  dependent variable according to [`is_function_symbolic`](@ref).
- It is a `Term` and [`operation_is_atomic`](@ref) holds for its operation. `getindex` is
  the case defined here: `x[i]` is atomic if `x` is.
"""
function default_is_atomic(ex::BasicSymbolic{T}) where {T}
    @match ex begin
        BSImpl.Sym(; name) => name !== IDXS_SYM
        BSImpl.Term(; f) && if f isa Operator end => true
        BSImpl.Term(; f) && if f isa BasicSymbolic{T} end => !is_function_symbolic(f)
        BSImpl.Term(; f, args) => operation_is_atomic(f, args)
        _ => false
    end
end

"""
    $(TYPEDSIGNATURES)

Whether the term `f(args...)` is a variable in its own right, for
[`default_is_atomic`](@ref). Defaults to `false`. Downstream packages that define
operations projecting out of a variable extend this; a projection is atomic exactly when
the thing it projects out of is, which is what the `getindex` method here does.
"""
operation_is_atomic(@nospecialize(f), args) = false
operation_is_atomic(::typeof(getindex), args) = default_is_atomic(args[1])

"""
    $(TYPEDSIGNATURES)

Find all variables used in `expr` and add them to `buffer`. A variable is identified by the
predicate `is_atomic`. The predicate `recurse` determines whether to search further inside
`expr` if it is not a variable. Note that `recurse` must at least return `false` if
`iscall` returns `false`.

Wrappers for [`BasicSymbolic`](@ref) should implement this function by unwrapping.

See also: [`default_is_atomic`](@ref).
"""
function search_variables!(buffer, expr::BasicSymbolic{T}; is_atomic::F = default_is_atomic, recurse::G = iscall, _seen::Union{Base.IdSet{BasicSymbolic{T}}, Nothing} = nothing) where {T, F, G}
    if is_atomic(expr)
        push!(buffer, expr)
        return nothing
    end
    recurse(expr) || return nothing
    seen = _seen === nothing ? Base.IdSet{BasicSymbolic{T}}() : _seen
    _search_variables_impl!(buffer, expr, is_atomic, recurse, seen)
    return nothing
end

function _search_variables_impl!(buffer, expr::BasicSymbolic{T}, is_atomic::F, recurse::G, seen::Base.IdSet{BasicSymbolic{T}}) where {T, F, G}
    expr in seen && return nothing
    push!(seen, expr)
    if is_atomic(expr)
        push!(buffer, expr)
        return nothing
    end
    recurse(expr) || return nothing
    @match expr begin
        BSImpl.Term(; f, args) => begin
            if f isa BasicSymbolic{T}
                _search_variables_impl!(buffer, f, is_atomic, recurse, seen)
            end
            search_args = f === _replicated_column_entry ? _replicated_search_args(args) : args
            for arg in search_args
                _search_variables_impl!(buffer, arg, is_atomic, recurse, seen)
            end
        end
        BSImpl.AddMul(; dict) => begin
            for k in keys(dict)
                _search_variables_impl!(buffer, k, is_atomic, recurse, seen)
            end
        end
        BSImpl.Div(; num, den) => begin
            _search_variables_impl!(buffer, num, is_atomic, recurse, seen)
            _search_variables_impl!(buffer, den, is_atomic, recurse, seen)
        end
        BSImpl.ArrayOp(; expr = inner_expr, term) => begin
            _search_variables_impl!(buffer, @something(term, inner_expr), is_atomic, recurse, seen)
        end
        BSImpl.ArrayMaker(; values) => @union_split_smallvec values for val in values
            _search_variables_impl!(buffer, val, is_atomic, recurse, seen)
        end
    end
    return nothing
end

function search_variables!(buffer, expr::Union{AbstractArray, AbstractSet}; kw...)
    for el in expr
        search_variables!(buffer, unwrap(el); kw...)
    end
end
function search_variables!(buffer, expr::SparseMatrixCSC; kw...)
    _, _, V = findnz(expr)
    search_variables!(buffer, V; kw...)
end

_default_buffer(::BasicSymbolic{T}) where {T} = OrderedSet{BasicSymbolic{T}}()
_default_buffer(x::Any) = unwrap(x) === x ? Set() : _default_buffer(unwrap(x))

"""
    search_variables(expr; is_atomic = default_is_atomic, recurse = iscall)

Return a set-like collection containing the atomic symbolic variables found in
`expr`. The keyword arguments are forwarded to [`search_variables!`](@ref), so
custom wrappers can define both the atomic predicate and recursion policy.
"""
function search_variables(expr; kw...)
    buffer = _default_buffer(expr)
    search_variables!(buffer, expr; kw...)
    return buffer
end

struct ArrayOpReduceCache{T}
    new_ranges::RangesT{T}
    subrules::OrderedDict{BasicSymbolic{T}, Int}
    collapsed_idxs::OrderedSet{BasicSymbolic{T}}
    collapsed_ranges::Vector{StepRange{Int, Int}}
end

function ArrayOpReduceCache{T}() where {T}
    ArrayOpReduceCache{T}(RangesT{T}(), OrderedDict{BasicSymbolic{T}, Int}(), OrderedSet{BasicSymbolic{T}}(), StepRange{Int, Int}[])
end

function Base.empty!(x::ArrayOpReduceCache)
    empty!(x.new_ranges)
    empty!(x.subrules)
    empty!(x.collapsed_idxs)
    empty!(x.collapsed_ranges)
    return x
end

const ARRAYOP_REDUCE_SYMREAL = TaskLocalValue{Vector{ArrayOpReduceCache{SymReal}}}(() -> ArrayOpReduceCache{SymReal}[])
const ARRAYOP_REDUCE_SAFEREAL = TaskLocalValue{Vector{ArrayOpReduceCache{SafeReal}}}(() -> ArrayOpReduceCache{SafeReal}[])

arrayop_reduce_caches(::Type{SymReal}) = ARRAYOP_REDUCE_SYMREAL[]
arrayop_reduce_caches(::Type{SafeReal}) = ARRAYOP_REDUCE_SAFEREAL[]

# Index placeholders must be substituted everywhere they appear (including inside
# `Operator` terms, which the default filter skips) but not inside nested `ArrayOp`s,
# whose indices are scoped separately.
function arrayop_scope_filter(y)
    @match y begin
        BSImpl.ArrayOp(; output_idx=_) => false
        _ => true
    end
end

function _reduce_eliminated_idxs(expr::BasicSymbolic{T}, output_idx::OutIdxT{T}, ranges::RangesT{T}, @nospecialize(reduce)) where {T}
    pool = arrayop_reduce_caches(T)
    cache = isempty(pool) ? ArrayOpReduceCache{T}() : pop!(pool)
    # Substitution may recursively reduce another ArrayOp in the same task.
    try
        new_ranges = cache.new_ranges
        subrules = cache.subrules
        new_expr = Code.unidealize_indices(expr, ranges, new_ranges)
        merge!(new_ranges, ranges)
        collapsed = cache.collapsed_idxs
        union!(collapsed, keys(new_ranges))
        setdiff!(collapsed, output_idx)
        collapsed_ranges = cache.collapsed_ranges
        for i in collapsed
            push!(collapsed_ranges, new_ranges[i])
        end
        return mapreduce(reduce, Iterators.product(collapsed_ranges...)) do iidxs
            for (idx, ii) in zip(iidxs, collapsed)
                subrules[ii] = idx
            end
            return substitute(new_expr, subrules; filterer = arrayop_scope_filter)::BasicSymbolic{T}
        end::BasicSymbolic{T}
    finally
        push!(pool, empty!(cache))
    end
end

struct IdHashWrapper{T}
    val::T
    h::UInt
end
IdHashWrapper(x) = IdHashWrapper(x, objectid(x))
Base.hash(x::IdHashWrapper, h::UInt) = hash(x.h, h)
Base.isequal(a::IdHashWrapper, b::IdHashWrapper) = a.val === b.val

@cache function reduce_eliminated_idxs_1(expr::BasicSymbolic{SymReal}, output_idx::OutIdxT{SymReal}, ranges_wrapped::IdHashWrapper{RangesT{SymReal}}, reduce)::BasicSymbolic{SymReal}
    @nospecialize reduce
    _reduce_eliminated_idxs(expr, output_idx, ranges_wrapped.val, reduce)::BasicSymbolic{SymReal}
end
@cache function reduce_eliminated_idxs_2(expr::BasicSymbolic{SafeReal}, output_idx::OutIdxT{SafeReal}, ranges_wrapped::IdHashWrapper{RangesT{SafeReal}}, reduce)::BasicSymbolic{SafeReal}
    @nospecialize reduce
    _reduce_eliminated_idxs(expr, output_idx, ranges_wrapped.val, reduce)::BasicSymbolic{SafeReal}
end

"""
    $TYPEDSIGNATURES

Reduce (collapse) all indices in an `ArrayOp` expression that are not present in the output
index list. This function performs a reduction operation (like summation) over the eliminated
indices by substituting concrete values for each eliminated index and combining the results
using the provided reduction function.

# Arguments
- `expr::BasicSymbolic{T}`: The expression containing indices to be reduced.
- `output_idx::OutIdxT{T}`: The indices that should remain in the output (not reduced).
- `ranges::RangesT{T}`: A dictionary mapping indices to their ranges.
- `reduce`: The reduction function to apply (e.g., `+` for summation).

# Returns
- `BasicSymbolic{T}`: The expression with eliminated indices reduced according to the
  reduction function.
"""
function reduce_eliminated_idxs(expr::BasicSymbolic{T}, output_idx::OutIdxT{T}, ranges::RangesT{T}, @nospecialize(reduce)) where {T}
    wrapped = IdHashWrapper(ranges)
    if T === SymReal
        return reduce_eliminated_idxs_1(expr, output_idx, wrapped, reduce)::BasicSymbolic{T}
    elseif T === SafeReal
        return reduce_eliminated_idxs_2(expr, output_idx, wrapped, reduce)::BasicSymbolic{T}
    end
    _unreachable()
end

"""
    $TYPEDSIGNATURES

Given a function `f`, return a function that will scalarize an expression with `f` as the
head. The returned function is passed `f`, the expression with `f` as the head, and
`Val(true)` or `Val(false)` indicating whether to recursively scalarize or not.

This function provides a dispatch mechanism for customizing scalarization behavior based on
the operation type. Different operations may require different scalarization strategies
(e.g., array operations, determinants, indexing operations).

# Arguments
- `f`: The function/operation to get a scalarization function for.

# Returns
- A function that takes `(f, x::BasicSymbolic{T}, ::Val{toplevel})` and returns the
  scalarized form of `x`.
"""
scalarization_function(@nospecialize(_)) = _default_scalarize

scalarization_function(::typeof(+)) = _scalarize_add

function _scalarize_add(f, x::BasicSymbolic{T}, ::Val{toplevel}) where {T, toplevel}
    @nospecialize f
    args = arguments(x)
    reduce(+, map(unwrap_const ∘ Base.Fix2(scalarize, Val{toplevel}()), args))
end

scalarization_function(::typeof(*)) = _scalarize_mul

function _scalarize_mul(f, x::BasicSymbolic{T}, ::Val{toplevel}) where {T, toplevel}
    @nospecialize f
    args = arguments(x)
    scal_args = map(Base.Fix2(scalarize, Val{toplevel}()), args)
    is_array_shape(shape(x)) || return mul_worker(T, scal_args)
    is_array_shape(shape(args[1])) && return mapreduce(unwrap_const, *, scal_args)
    coeff = scal_args[1]
    res = mapreduce(unwrap_const, *, @view(scal_args[2:end]))
    return map(Base.Fix2(*, coeff), res)
end

scalarization_function(::typeof(broadcast)) = _scalarize_broadcast

function _scalarize_broadcast(f, x::BasicSymbolic{T}, ::Val{toplevel}) where {T, toplevel}
    @nospecialize f
    args = arguments(x)
    scal_args = Vector{Any}(undef, length(args))
    map!(unwrap_const ∘ Base.Fix2(scalarize, Val{toplevel}()), scal_args, args)
    for i in eachindex(scal_args)
        val = scal_args[i]
        if val isa BasicSymbolic{T}
            @assert !is_array_shape(shape(val))
            scal_args[i] = Ref(val)
        end
    end
    return broadcast(scal_args...)
end

scalarization_function(::Union{typeof(adjoint), typeof(transpose)}) = _scalarize_adjoint_transpose

function _scalarize_adjoint_transpose(f, x::BasicSymbolic{T}, ::Val{toplevel}) where {T, toplevel}
    @nospecialize f
    args = arguments(x)
    val = scalarize(args[1], Val{toplevel}())::Array{BasicSymbolic{T}}
    if f === adjoint
        return adjoint(val)
    elseif f === transpose
        return transpose(val)
    end
    _unreachable()
end

scalarization_function(::typeof(/)) = _scalarize_rdiv

function _scalarize_rdiv(f, x::BasicSymbolic{T}, ::Val{toplevel}) where {T, toplevel}
    @nospecialize f
    args = arguments(x)
    num = scalarize(args[1], Val{toplevel}())
    den = scalarize(args[2], Val{toplevel}())
    shnum = shape(num)
    shden = shape(den)
    if !is_array_shape(shnum) && !is_array_shape(shden)
        return num / den
    elseif !is_array_shape(shden)
        return map(Base.Fix2(/, den), num)
    else
        res = num / den
        return BasicSymbolic{T}[res[i] for i in eachindex(res)]
    end
end

scalarization_function(::typeof(\)) = _scalarize_ldiv

function _scalarize_ldiv(f, x::BasicSymbolic{T}, ::Val{toplevel}) where {T, toplevel}
    @nospecialize f
    args = arguments(x)
    fst = scalarize(args[1], Val{toplevel}())
    lst = scalarize(args[2], Val{toplevel}())
    shfst = shape(fst)
    shlst = shape(lst)
    if !is_array_shape(shfst) && !is_array_shape(shlst)
        return fst \ lst
    elseif !is_array_shape(shfst)
        return map(Base.Fix2(/, fst), lst)
    else
        return BasicSymbolic{T}[x[i] for i in eachindex(x)]
    end
end

scalarization_function(::Union{typeof(-), typeof(^)}) = _default_scalarize_array
function _default_scalarize_array(f, x::BasicSymbolic{T}, ::Val{toplevel}) where {T, toplevel}
    @nospecialize f
    args = arguments(x)
    if toplevel
        f(map(unwrap_const, args)...)
    else
        f(map(unwrap_const ∘ Base.Fix2(scalarize, Val{toplevel}()), args)...)
    end
end

function _default_scalarize(f, x::BasicSymbolic{T}, ::Val{toplevel}) where {T, toplevel}
    @nospecialize f

    sh = shape(x)
    is_array_shape(sh) && return [x[idx] for idx in eachindex(x)]

    args = arguments(x)
    if toplevel
        f(map(unwrap_const, args)...)
    else
        f(map(unwrap_const ∘ scalarize, args)...)
    end
end

scalarization_function(::Fill) = _scalarize_fill
# Fast path for scalarizing a constant `Fill` array
function _scalarize_fill(f, x::BasicSymbolic{T}, v::Val{toplevel}) where {T, toplevel}
    @nospecialize f
    sh = shape(x)
    is_array_shape(sh) || return _default_scalarize(f, x, v)
    val = @match x begin
        BSImpl.ArrayOp(; expr) => expr
        _ => nothing
    end
    if val isa BasicSymbolic{T} && !is_array_shape(shape(val))
        return fill(val, map(length, sh)...)
    end
    return _default_scalarize(f, x, v)
end

scalarization_function(::Type{ArrayOp{T}}) where {T} = _scalarize_arrayop

function _scalarize_arrayop(_, x::BasicSymbolic{T}, ::Val{toplevel}) where {T, toplevel}
    @match x begin
        BSImpl.ArrayOp(; output_idx, expr, term, ranges, reduce, shape = sh) => begin
            subrules = OrderedDict()
            new_expr = reduce_eliminated_idxs(expr, output_idx, ranges, reduce)
            empty!(subrules)

            res = map(Iterators.product(sh...)) do idxs
                for (i, ii) in enumerate(output_idx)
                    ii isa Int && continue
                    subrules[ii] = idxs[i]
                end

                if toplevel
                    substitute(new_expr, subrules; filterer = arrayop_scope_filter, fold = Val{true}())
                else
                    scalarize(substitute(new_expr, subrules; filterer = arrayop_scope_filter, fold = Val{true}()))
                end
            end
            return isempty(sh) ? res[] : res
        end
    end
end

scalarization_function(::Type{ArrayMaker{T}}) where {T} = _scalarize_arraymaker

function _scalarize_arraymaker(_, x::BasicSymbolic{T}, ::Val{toplevel}) where {T, toplevel}
    sh = shape(x)::ShapeVecT
    buffer = Array{BasicSymbolic{T}}(undef, size(x))
    regbuf = ShapeVecT()
    sizehint!(regbuf, length(sh))
    @match x begin
        BSImpl.ArrayMaker(; regions, values) => begin
            @union_split_smallvec regions @union_split_smallvec values @union_split_smallvec sh begin
                for (reg, val) in zip(regions, values)
                    empty!(regbuf)
                    @union_split_smallvec reg for (ax, canonical_ax) in zip(reg, sh)
                        offset = first(canonical_ax)
                        push!(regbuf, (first(ax) - offset + 1):(last(ax) - offset + 1))
                    end
                    setindex!(buffer, scalarize(val, Val{toplevel}())::AbstractArray{BasicSymbolic{T}}, regbuf...)
                end
            end
        end
    end
    return buffer
end

scalarization_function(::Mapper) = _scalarize_arrayop
scalarization_function(::Mapreducer) = _scalarize_arrayop

function _scalarize_norm(_, x::BasicSymbolic{T}, ::Val{toplevel}) where {T, toplevel}
    @match x begin
        BSImpl.Term(; args) => begin
            if length(args) == 1
                return sqrt(scalarize(sum(abs2, args[1]), Val{toplevel}())::BasicSymbolic{T})
            end
            @match args[2] begin
                BSImpl.Const(;val) => begin
                    if val === Inf
                        return scalarize(mapreduce(abs, max, args[1]), Val{toplevel}())::BasicSymbolic{T}
                    elseif val === -Inf
                        return scalarize(mapreduce(abs, min, args[1]), Val{toplevel}())::BasicSymbolic{T}
                    elseif safe_isinteger(val::Number) && iseven(Int(val::Number))
                        exp = Int(val::Number)
                        return (sum(scalarize(args[1], Val{toplevel}()) .^ args[2])) ^ (1 / args[2])
                    else
                        return (sum(abs.(scalarize(args[1], Val{toplevel}())) .^ args[2])) ^ (1 / args[2])
                    end
                end
                _ => return (sum(scalarize(args[1], Val{toplevel}()) .^ args[2])) ^ (1 / args[2])
            end
        end
    end
end

scalarization_function(::typeof(LinearAlgebra.norm)) = _scalarize_norm

function scalarize_uncache(v)
    v isa SparseMatrixCSC && return copy(v)
    v isa AbstractArray && return collect(v)
    return v
end

"""
    $TYPEDSIGNATURES

Convert a symbolic expression with array operations into a fully scalarized form. This function
expands array operations into element-wise operations, converting symbolic array expressions
into arrays of scalar symbolic expressions.

For `ArrayOp` expressions, this function reduces eliminated indices and substitutes concrete
values for output indices to generate scalar expressions for each array element.

# Arguments
- `x::BasicSymbolic{T}`: The symbolic expression to scalarize.
- `::Val{toplevel}=Val{false}()`: Whether to evaluate constant expressions at the top level.
  When `true`, constant subexpressions are evaluated; when `false`, they are recursively
  scalarized.

# Returns
- The scalarized expression. For array-shaped expressions, returns an array of scalar
  expressions. For scalar expressions, returns the expression unchanged or with recursively
  scalarized subexpressions.
"""
function scalarize(x::BasicSymbolic{T}, v::Val{toplevel} = Val{false}()) where {T, toplevel}
    return scalarize_uncache(scalarize_cached(x, v))
end

@cache function scalarize_cached(x::BasicSymbolic, v::Val)::Any
    scalarize_impl(x, v)
end

function scalarize_impl(x::BasicSymbolic{T}, ::Val{toplevel}) where {T, toplevel}
    sh = shape(x)
    sh isa Unknown && return x
    @match x begin
        BSImpl.Const(; val) => begin
            is_array_shape(sh) || return x
            if val isa SparseMatrixCSC
                I, J, V = findnz(val)
                V = Const{T}.(V)
                return sparse(I, J, V, size(val)::NTuple{2, Int}...)
            else
                return Const{T}.(val)
            end
        end
        BSImpl.Sym(;) => is_array_shape(sh) ? [x[idx] for idx in eachindex(x)] : x
        _ => begin
            f = operation(x)
            if f isa BasicSymbolic{T} || f isa Operator
                return length(sh) == 0 ? x : [x[idx] for idx in eachindex(x)]
            end
            return scalarization_function(f)(f, x, Val{toplevel}())
        end
    end
end
function scalarize(arr::AbstractArray, v::Val{toplevel} = Val{false}()) where {toplevel}
    map(Base.Fix2(scalarize, v), arr)
end
scalarize(x, _...) = x

scalarization_function(::typeof(inv)) = _inv_scal

function _inv_scal(::typeof(inv), x::BasicSymbolic{T}, ::Val{toplevel}) where {T, toplevel}
    sh = shape(x)
    (sh isa ShapeVecT && !isempty(sh)) ? [x[idx] for idx in eachindex(x)] : x
end

scalarization_function(::typeof(LinearAlgebra.det)) = _det_scal

function _det_scal(::typeof(LinearAlgebra.det), x::BasicSymbolic{T}, ::Val{toplevel}) where {T, toplevel}
    arg = arguments(x)[1]
    sh = shape(arg)
    sh isa Unknown && return collect(x)
    sh = sh::ShapeVecT
    isempty(sh) && return x
    sarg = toplevel ? collect(arg) : scalarize(arg)
    _det_scal(LinearAlgebra.det, T, sarg)
end

function _det_scal(::typeof(LinearAlgebra.det), ::Type{T}, x::AbstractMatrix) where {T}
    length(x) == 1 && return x[]
    add_buffer = BasicSymbolic{T}[]
    for i in 1:size(x, 1)
        ex = _det_scal(LinearAlgebra.det, T, view(x, setdiff(axes(x, 1), i), 2:size(x, 2)))
        push!(add_buffer, (isodd(i) ? 1 : -1) * x[i, 1] * ex)
    end
    return add_worker(T, add_buffer)
end

scalarization_function(::typeof(getindex)) = _getindex_scal

function _skip_indexed_parent_scalarize(parent::BasicSymbolic{T}, parent_shape::ShapeVecT) where {T}
    iscall(parent) || return false
    f = operation(parent)
    (f isa BasicSymbolic{T} || f isa Operator) && return true
    sf = scalarization_function(f)
    if sf === _inv_scal
        return true
    elseif sf === _default_scalarize
        return is_array_shape(parent_shape)
    elseif sf === _scalarize_rdiv
        if isdiv(parent)
            den = MData.variant_getfield(parent, BSImpl.Div, :den)
            return is_array_shape(shape(den))
        end
        pargs = arguments(parent)
        return length(pargs) >= 2 && is_array_shape(shape(pargs[2]))
    elseif sf === _scalarize_ldiv
        pargs = arguments(parent)
        return !isempty(pargs) && is_array_shape(shape(pargs[1]))
    end
    return false
end

function _singleton_matmul(a, b)
    product = a * b
    return zero(product) + product
end

const ReplicationFloatMatrix = Union{Matrix{Float16}, Matrix{Float32}, Matrix{Float64}}
const ReplicationInteger = Union{Bool, Int8, Int16, Int32, Int64, Int128, UInt8, UInt16, UInt32, UInt64, UInt128}

function _use_singleton_matmul(::Type{C}, ::Type{R}) where {C, R}
    return isconcretetype(C) && (
        (C <: ReplicationFloatMatrix && R <: ReplicationFloatMatrix) ||
            (C <: Matrix{<:ReplicationInteger} && R === Matrix{Float64})
    )
end

struct ReplicatedColumn{C, R}
    column::C
    row::R
end

function Base.getindex(product::ReplicatedColumn, i, j)
    return _singleton_matmul(product.column[i, 1], product.row[1, j])
end

@inline function _replicated_column_product(column, row)
    if _use_singleton_matmul(typeof(column), typeof(row)) && size(column, 2) == size(row, 1) == 1 &&
            (column isa ReplicationFloatMatrix || all(isone, row))
        return ReplicatedColumn(column, row)
    end
    return column * row
end

_replicated_column_entry(_entry, product, i, j, _provenance = nothing) = product[i, j]
_replicated_scalar_entry(::Type{E}, entry, row, j) where {E} = _singleton_matmul(convert(E, entry), row[1, j])

function _replicated_scalar_entry(::Type{Any}, entry, row, j)
    _use_singleton_matmul(Matrix{typeof(entry)}, typeof(row)) && return _singleton_matmul(entry, row[1, j])
    return only(fill(entry, 1, 1) * row[:, j:j])
end

# Keeps a selected entry next to the variable that shares its product during CSE.
_shared_replicated_entry(entry, _product, _target...) = entry
promote_symtype(::typeof(_shared_replicated_entry), T::TypeT, ::TypeT, ::TypeT...) = T
promote_shape(::typeof(_shared_replicated_entry), ::ShapeT, ::ShapeT, ::ShapeT...) = ShapeVecT()

_is_replication_product(x) = iscall(x) && operation(x) === _replicated_column_product
promote_shape(::typeof(_replicated_column_product), ::ShapeT, ::ShapeT) = ShapeVecT()

# `Any` takes the element type from the bound entry, since the declaration leaves it abstract.
function _replicated_scalar_type(source::BasicSymbolic, row::BasicSymbolic)
    iscall(source) && operation(source) === getindex && return nothing
    C = symtype(source)
    R = typeof(unwrap_const(row))
    C <: Union{Matrix{Real}, Matrix{Number}} && R === Matrix{Float64} && _is_dense_replication_row(row) && return Any
    if _use_singleton_matmul(C, R) &&
            (C <: ReplicationFloatMatrix || _is_dense_replication_row(row))
        return eltype(C)
    end
    return nothing
end

function _replicated_column_source(column)
    return _is_plain_replication_slice(column) ? arguments(column)[1] : column
end

function _replicated_projected_entry(column, i)
    (issym(column) || _is_plain_replication_slice(column)) || return nothing
    sh = shape(column)
    sh isa ShapeVecT && length(sh) == 2 && length(sh[2]) == 1 || return nothing
    index = unwrap_const(i)
    index isa Int && index in sh[1] || return nothing
    return column[index, only(sh[2])]
end

_replicated_provenance(args) = length(args) == 5 ? unwrap_const(args[5]) : nothing

struct ReplicatedScalarProvenance{T}
    column::BasicSymbolic{T}
    index::Int
end

function _replicated_scalar_projection(entry, column, row, i, provenance)
    source = _replicated_column_source(column)
    E = _replicated_scalar_type(source, row)
    E === nothing && return nothing
    matches = if provenance === nothing
        isequal(entry, _replicated_projected_entry(column, i))
    else
        provenance isa ReplicatedScalarProvenance && provenance.column === column && provenance.index === unwrap_const(i)
    end
    return matches ? (; source, scalar_type = E, substituted = provenance !== nothing) : nothing
end

function _normalize_replicated_entry!(original::BasicSymbolic{T}, args) where {T}
    entry, product, i = args
    _is_replication_product(product) || return nothing
    column = first(arguments(product))
    oldargs = arguments(original)
    oldentry, oldproduct, oldi = oldargs
    if !_is_replication_product(oldproduct) || first(arguments(oldproduct)) !== column || oldi !== i
        args[1] = Const{T}(_replicated_projected_entry(column, i))
        resize!(args, 4)
    elseif length(args) == 4 && oldentry !== entry && isequal(oldentry, _replicated_projected_entry(column, i))
        # A scalar-only substitution still belongs to the same column and row index.
        push!(args, Const{T}(ReplicatedScalarProvenance(column, unwrap_const(i))))
    end
    return nothing
end

function _replicated_search_args(args)
    entry, product, i, j = args
    _is_replication_product(product) || return (product, i, j)
    column, row = arguments(product)
    projection = _replicated_scalar_projection(entry, column, row, i, _replicated_provenance(args))
    projection !== nothing && return (entry, j)
    if iscall(column) && operation(column) === getindex
        return (arguments(column)..., row, i, j)
    end
    return (column, row, i, j)
end

function _replicated_fold_scalar_type(args)
    entry, product, i, j = args
    isconst(entry) && isconst(j) && _is_replication_product(product) || return nothing
    column, row = arguments(product)
    !isconst(column) && isconst(row) || return nothing
    projection = _replicated_scalar_projection(entry, column, row, i, _replicated_provenance(args))
    return projection === nothing ? nothing : projection.scalar_type
end

function _can_fold_replicated_column(args)
    entry, product, i, j = args
    return (isconst(product) && isconst(i) && isconst(j)) ||
        _replicated_fold_scalar_type(args) !== nothing
end

function combine_fold(
        ::Type{T}, op::typeof(_replicated_column_entry), args::Union{ROArgsT{T}, ArgsT{T}},
        meta::MetadataT, ::Bool
    ) where {T}
    entry, product, i, j = args
    if isconst(product) && isconst(i) && isconst(j)
        return Const{T}(op(nothing, unwrap_const(product), unwrap_const(i), unwrap_const(j)))
    end
    E = _replicated_fold_scalar_type(args)
    if E !== nothing
        _, row = arguments(product)
        return Const{T}(_replicated_scalar_entry(E, unwrap_const(entry), unwrap_const(row), unwrap_const(j)))
    end
    return maketerm(BasicSymbolic{T}, op, args, meta)
end

function _promote_symtype(::typeof(_replicated_column_entry), args)
    entry, product = args
    A = symtype(entry)
    if _is_replication_product(product)
        column, row = arguments(product)
        unwrap_const(entry) === nothing && (A = eltype(symtype(column)))
        B = eltype(symtype(row))
    elseif isconst(product) && unwrap_const(product) isa ReplicatedColumn
        B = eltype(unwrap_const(product).row)
    else
        return eltype(symtype(product))
    end
    A === B === Bool && return Int
    return promote_symtype(*, A, B)
end

promote_shape(::typeof(_replicated_column_entry), ::ShapeT, ::ShapeT, ::ShapeT, ::ShapeT, ::ShapeT...) = ShapeVecT()
scalarization_function(::typeof(_replicated_column_entry)) = _scalarize_replicated_column_entry

function _scalarize_replicated_column_entry(f, x::BasicSymbolic{T}, ::Val{toplevel}) where {T, toplevel}
    args = arguments(x)
    if _can_fold_replicated_column(args)
        return combine_fold(T, f, args, metadata(x), false)
    end
    product = args[2]
    if toplevel || (_is_replication_product(product) && all(isconst, arguments(product)))
        return substitute(x, EMPTY_DICT; fold = Val(true))
    end
    return x
end

@cache function _is_dense_replication_row(x::BasicSymbolic)::Bool
    row = unwrap_const(x)
    return row isa Union{ReplicationFloatMatrix, Matrix{<:ReplicationInteger}} && size(row, 1) == 1 && all(isone, row)
end

function _is_dense_replication_column(x::BasicSymbolic)
    symtype(x) <: Matrix || return false
    (issym(x) || isconst(x)) && return true
    return _is_plain_replication_slice(x)
end

function _is_plain_replication_slice(x)
    iscall(x) && operation(x) === getindex || return false
    args = arguments(x)
    length(args) == 3 || return false
    return _is_plain_replication_slice(args[1], Iterators.drop(args, 1))
end

function _is_plain_replication_slice(parent, selectors)
    return issym(parent) && symtype(parent) <: Matrix &&
        all(i -> unwrap_const(i) isa Union{Colon, AbstractRange{Int}}, selectors)
end

# Expand only operations whose selected entry can be computed without scalarizing a parent array.
function _scalarize_slice_entry(x::BasicSymbolic{T}) where {T}
    isterm(x) && operation(x) === getindex || return x
    parent, selectors = Iterators.peel(arguments(x))
    iscall(parent) && operation(parent) === (*) || return x
    sh = shape(parent)
    sh isa ShapeVecT && length(sh) == 2 && all(i -> unwrap_const(i) isa Int, selectors) || return x
    idxs = map(unwrap_const, Tuple(selectors))
    length(idxs) == 2 || return x
    args = arguments(parent)
    length(args) == 2 || return x
    left, right = args
    _is_dense_replication_column(left) && _is_dense_replication_row(right) || return x
    lsh = shape(left)
    lsh isa ShapeVecT && length(lsh) == 2 && length(lsh[2]) == 1 || return x
    lentry = left[idxs[1], only(lsh[2])]
    product = term(_replicated_column_product, left, right; vartype = T)
    result = Term{T}(_replicated_column_entry, (lentry, product, idxs...); shape = ShapeVecT())
    return _scalarize_replicated_column_entry(_replicated_column_entry, result, Val(false))
end

function _getindex_scal(::typeof(getindex), x::BasicSymbolic{T}, ::Val{toplevel}) where {T, toplevel}
    sh = shape(x)
    if length(sh) > 0
        toplevel && return [x[idx] for idx in eachindex(x)]
        parent = arguments(x)[1]
        f = iscall(parent) ? operation(parent) : nothing
        if f === (+) || f === (/)
            return [x[idx] for idx in eachindex(x)]
        end
        return [_scalarize_slice_entry(x[idx]) for idx in eachindex(x)]
    end

    args = MData.variant_getfield(x, BSImpl.Term, :args)
    parent = args[1]
    issym(parent) && return x
    parent_shape = shape(parent)
    parent_shape isa Unknown && return x
    all(arg -> unwrap_const(arg) isa Integer, Iterators.drop(args, 1)) || return x
    _skip_indexed_parent_scalarize(parent, parent_shape) && return x
    if toplevel && iscall(parent) && operation(parent) === (*) && all(isconst, arguments(parent))
        return substitute(x, EMPTY_DICT; fold = Val(true))
    end

    # Indexed lookups share the cached parent and only read from it.
    values = scalarize_cached(parent, Val(false))
    values isa AbstractArray || return x
    idxs = ntuple(length(parent_shape)) do d
        idx = unwrap_const(args[d + 1])::Integer
        return idx - first(parent_shape[d]) + first(axes(values, d))
    end
    return values[idxs...]
end

# `substitute.(arr, rules)` applies elementwise immediately and must not build a symbolic
# `broadcast(substitute, ...)` ArrayOp. Unknown shapes cannot be materialized eagerly.
function _copy_broadcast!(::BroadcastBuffer{T}, bc::Broadcast.Broadcasted{SymBroadcast{T}, A, typeof(substitute)}) where {T, A}
    return _eager_substitute_broadcast_args(T, bc.args)
end

@noinline function _throw_unknown_shape_substitute_broadcast(arg)
    throw(ArgumentError(LazyString(
        "Broadcasting `substitute` over a symbolic array requires a known shape; got ",
        arg, " with unknown shape. Scalarize or materialize the array first, or call ",
        "`substitute` on a concrete `AbstractArray` of symbolic elements."
    )))
end

function _materialize_substitute_broadcast_arg(::Type{T}, arg::Broadcast.Broadcasted{SymBroadcast{T}}) where {T}
    return _materialize_substitute_broadcast_arg(T, _copy_broadcast!(broadcast_buffer(T), Broadcast.instantiate(arg)))
end
function _materialize_substitute_broadcast_arg(::Type{T}, arg::Broadcast.Broadcasted) where {T}
    _throw_nonsymbolic_nested_broadcast(arg)
end
function _materialize_substitute_broadcast_arg(::Type{T}, arg::Base.RefValue) where {T}
    return arg
end
function _materialize_substitute_broadcast_arg(::Type{T}, arg::BasicSymbolic{T}) where {T}
    sh = shape(arg)
    if sh isa Unknown
        _throw_unknown_shape_substitute_broadcast(arg)
    elseif is_array_shape(sh)
        # `scalarize`'s cache is typed `Any`; narrow for the array path used by substitute.
        return scalarize(arg)::AbstractArray
    else
        return Ref(arg)
    end
end
function _materialize_substitute_broadcast_arg(::Type{T}, arg::AbstractArray) where {T}
    return arg
end
function _materialize_substitute_broadcast_arg(::Type{T}, arg) where {T}
    return Ref(arg)
end

@inline function _eager_substitute_broadcast_args(::Type{T}, args::Tuple{}) where {T}
    return broadcast(substitute)
end
@inline function _eager_substitute_broadcast_args(::Type{T}, args::Tuple{A1}) where {T, A1}
    return broadcast(substitute, _materialize_substitute_broadcast_arg(T, args[1]))
end
@inline function _eager_substitute_broadcast_args(::Type{T}, args::Tuple{A1, A2}) where {T, A1, A2}
    return broadcast(substitute,
        _materialize_substitute_broadcast_arg(T, args[1]),
        _materialize_substitute_broadcast_arg(T, args[2]))
end
@inline function _eager_substitute_broadcast_args(::Type{T}, args::Tuple{A1, A2, A3}) where {T, A1, A2, A3}
    return broadcast(substitute,
        _materialize_substitute_broadcast_arg(T, args[1]),
        _materialize_substitute_broadcast_arg(T, args[2]),
        _materialize_substitute_broadcast_arg(T, args[3]))
end
function _eager_substitute_broadcast_args(::Type{T}, args::Tuple) where {T}
    return broadcast(substitute, map(Base.Fix1(_materialize_substitute_broadcast_arg, T), args)...)
end
