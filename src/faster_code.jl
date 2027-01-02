include("stackdict.jl")

# NOTE:
# Codegen relies on fewer invariants than `IRStructure` in general. It is designed to work
# even when `ir.non_canonical_idxs` is non-empty. The invariants that it relies on are:
# 1. `operation(ir[idx::Integer])` is the correct operation to generate.
# 2. `symtype(ir[idx])` and `shape(ir[idx])` are the correct symtype and shape of the expression.
# 3. `outneighbors(ir.dependency_graph, idx)` corresponds in order to `arguments(ir[idx])`. In
#    case `operation(ir[idx]) isa BasicSymbolic{T}`, it is the first element in `outneighbors`,
#    followed by the arguments in order.

struct LoopIndexDependencies
    outermost_start::Int
    memo::Dict{Int32, Bool}
    pending::Vector{Tuple{Int32, Bool}}
end

LoopIndexDependencies(start::Int) = LoopIndexDependencies(start, Dict{Int32, Bool}(), Tuple{Int32, Bool}[])

"""
    $TYPEDEF

Struct used for efficient codegen when coupled with a [`SymbolicUtils.IRStructure`](@ref).
Rewrites can be accessed using `.rewrites`, similar to `NameState`.

## Extended help

The following is an implementation detail and not public API.

### Fields

$TYPEDFIELDS
"""
mutable struct CodegenState{T}
    """
    The expression used as a result when codegen is finished.
    """
    const expr::Expr
    """
    An `Expr(:block)` that aliases some part of `expr`. All generated expressions are
    written to this block.
    """
    const block::Expr
    """
    The underlying `IRStructure`.
    """
    const ir::IRStructure{T}
    """
    A cache from indices of `ir` to the LHS of the assignment statement (name of the
    identifier) where it is calculated. For example, the expression `x + y` may be calculated
    as
    ```julia
    var"%1" = x
    var"%2" = y
    var"%3" = var"%1" + var"%2"
    ```
    In such a case, if we assume that the index of `x + y` in `ir` is `4`, then
    the cached identifier for `4` is `Symbol("%3")`.
    """
    const cache::StackDict{Int32, Symbol}
    """
    Rewrite rules, similar to `NameState`.
    """
    const rewrites::Dict{Any, Any}
    misc_idx::Int
    loop_start::Int # Bookmark of the innermost array loop, or -1 outside loops.
    loop_dependencies::Union{Nothing, LoopIndexDependencies}

    function CodegenState{T}(expr, block, ir, cache, rewrites, misc_idx, loop_start = -1, loop_dependencies = nothing) where {T}
        # Verify that `block` is an `Expr(:block)`.
        @assert Meta.isexpr(block, :block)
        return new{T}(expr, block, ir, cache, rewrites, misc_idx, loop_start, loop_dependencies)
    end
end

"""
    $TYPEDSIGNATURES

Create a `CodegenState` where the resultant expression will be `expr`, IR will be
written to `block` and `ir` is the underlying `IRStructure`. Rewrite rules can optionally
be supplied as the last argument.
"""
function CodegenState(expr::Expr, block::Expr, ir::IRStructure{T}, rewrites = Dict()) where {T}
    return CodegenState{T}(expr, block, ir, StackDict{Int32, Symbol}(), rewrites, 0)
end

"""
Key to use in the `rewrites` dictionary passed to [`fast_toexpr`](@ref) or [`CodegenState`](@ref)
for modifying the LHS of any declarations. The value should be a function which takes
`cs::CodegenState`, `idx::Integer` the integer index in `IRStructure` of the value
being generated (or `-1` if it is a miscellaneous variable), and `lhs::Symbol` the
current assignment LHS.
"""
const LHS_HOOK_KEY = :__lhs_hookₛᵧₘ

"""
    $TYPEDSIGNATURES

Generate the code in `sym` for the symbolic expression at index `idx` in `cs.ir::IRStructure`.
`sym` must be an `Expr`, `Symbol`, or similar which is valid to build an expression. It must
not be or contain other symbolic expressions.

Note that this is intended to be used to generate individual atomic expressions for symbolics.
In case a symbolic requires a larger compound expression, prefer to declare intermediates
via [`SymbolicUtils.Code.declare!`](@ref) and use them here.
"""
function codegen!(cs::CodegenState, idx::Integer, @nospecialize(sym))
    lhs = get_cse_name(length(cs.cache))
    lhs_hook = get(cs.rewrites, LHS_HOOK_KEY, nothing)
    # Declaring as `local` is necessary. Otherwise `symFunc` will
    # overwrite already-declared CSE variables.
    if lhs_hook !== nothing
        push!(cs.block.args, Expr(:local, Expr(:(=), lhs_hook(cs, idx, lhs), sym)))
    else
        push!(cs.block.args, Expr(:local, Expr(:(=), lhs, sym)))
    end
    insert!(cs.cache, idx, lhs, cs.loop_start >= 0)
    return lhs
end

"""
    $TYPEDSIGNATURES

Declare a variable named `lhs` which is assigned the value `rhs`. This is used to declare
ephemeral intermediate values in case the generated code for a symbolic is non-trivial. To
specify generated code for a symbolic, use [`SymbolicUtils.Code.codegen!`](@ref) instead.
`rhs` has the same restrictions as `sym` in that function.

Note that all-underscore identifiers can be assigned to in Julia but not used in later
expressions. Thus side-effecting expressions (such as `setindex!`) whose result is immaterial
can be generated by setting `lhs` to `:_`. The caller is responsible for ensuring the validity
of side-effecting expressions.

This function also does not check if the same `lhs` is declared twice. The variables
declared via this function are intended as temporaries, and repeated declarations will
overwrite the previous value.
"""
function declare!(cs::CodegenState, lhs, @nospecialize(rhs))
    lhs_hook = get(cs.rewrites, LHS_HOOK_KEY, nothing)
    if lhs_hook !== nothing
        push!(cs.block.args, Expr(:(=), lhs_hook(cs, -1, lhs), rhs))
    else
        push!(cs.block.args, Expr(:(=), lhs, rhs))
    end
    return lhs
end

const MISC_PREFIX = Vector{UInt8}("__miscₛᵧₘ")

"""
    $TYPEDSIGNATURES

Get a unique named miscellaneous identifier for use with [`SymbolicUtils.Code.declare!`](@ref).
"""
function get_misc_identifier(cs::CodegenState)
    name = get_numbered_symbol_with_prefix(MISC_PREFIX, cs.misc_idx)
    cs.misc_idx += 1
    return name
end

"""
    $TYPEDSIGNATURES

Get the allocator to use for a symbolic expression. If the rewrite rules contain
an entry for `ALLOCATOR_REWRITES_KEY`, will return that value and erase the rule
(since allocators cannot be reused). Otherwise, returns `default`.
"""
function get_allocator!(cs::CodegenState, @nospecialize(default))
    result = get(cs.rewrites, ALLOCATOR_REWRITES_KEY, default)
    delete!(cs.rewrites, ALLOCATOR_REWRITES_KEY)
    return result
end

const CodegenBookmarkT = Int

"""
    $TYPEDSIGNATURES

Return a bookmark for `cs`, typically used to introduce new scopes and end them via
[`rollback!`](@ref).
"""
function bookmark(cs::CodegenState)
    return length(cs.cache)
end

"""
    $TYPEDSIGNATURES

Discard codegen-cache bindings in `cs` that were inserted after bookmark `bm`, so later
codegen will not reuse identifiers produced after that point.

This only mutates `cs.cache`. It does **not** modify `cs.ir`, remove statements already
written to `cs.block` / `cs.expr`, or otherwise restore an earlier IR or emitted-code state.
The supported way to obtain `bm` is as the bookmark returned by
[`SymbolicUtils.Code.enter_scope`](@ref); [`SymbolicUtils.Code.exit_scope!`](@ref) calls
this function so scoped identifiers are no longer visible from the enclosing `CodegenState`.
"""
function rollback!(cs::CodegenState, bm::CodegenBookmarkT)
    if iszero(bm)
        empty!(cs.cache)
    else
        while length(cs.cache) > bm
            pop_binding!(cs.cache)
        end
    end
    return cs
end

"""
    $TYPEDSIGNATURES

Introduce a new scope to `cs`. Some code generation paths may require inner scopes, for
example a `for` loop or `let` block. `enter_scope` can be used to introduce a new scope,
where expressions can be generated inside the block and are not accessible once the scope
is exited. This function takes the current `CodegenState`. It returns a new `CodegenState`
which contains an alias of this block and will write to it, alongside a bookmark object.
When the scope is exited, the caller is responsible for calling
[`SymbolicUtils.Code.exit_scope!`](@ref) with this returned `CodegenState` and bookmark
object.

Note that expressions generated in this scope may reference already-generated expressions
in the enclosing scope (the scope of `cs`). Calling `enter_scope` without a corresponding
`exit_scope!` is undefined behavior.
"""
function enter_scope(cs::CodegenState{T}) where {T}
    new_scope = Expr(:block)
    bm = bookmark(cs)
    scoped_cs = CodegenState{T}(new_scope, new_scope, cs.ir, cs.cache, cs.rewrites, cs.misc_idx, cs.loop_start, cs.loop_dependencies)

    return scoped_cs, bm
end

"""
    $TYPEDSIGNATURES

End a scope introduced by [`SymbolicUtils.Code.enter_scope`](@ref). This function should
be called with the `CodegenState` and bookmark object returned by that function. It will
return an `Expr(:block)` of all code generated in this scope. Additionally, any subsequent
code generation using the `CodegenState` that `cs` was created from (the `CodegenState`
passed to `enter_scope`) will not reference expressions generated in this scope.

Note that the `Expr(:block)` returned by this function is not yet added to the outer
scope. That is the responsibility of the caller. Calling `exit_scope!` twice on the same
`cs` or with the same bookmark is undefined behavior.
"""
function exit_scope!(cs::CodegenState, bm::CodegenBookmarkT)
    result = cs.block
    rollback!(cs, bm)
    return result
end

function __default_allocator_call_expr(allocator_sym::Symbol, sz_expr::Expr)
    return Expr(:call, allocator_sym, sz_expr)
end

"""
    $TYPEDEF

Wraps an identifier already assigned to in codegen which represents a buffer that
should be written to by `with_allocator`. This pattern avoids having to do something
like

```julia
# Outer `codegen_function!` call
buffer = view(other_buffer, 1:4)
allocator = Returns(buffer)
# Inner `codegen_function!`
my_buffer = allocator((4,))
# stuff...
```

By enabling codegen to call `add_allocator!` with `ExistingBufferAllocator(:buffer)`.
This will then codegen into something like

```julia
# Outer `codegen_function!`
buffer = view(other_buffer, 1:4)
# Inner `codegen_function`
# Do stuff with `buffer`
```
"""
struct ExistingBufferAllocator
    name::Symbol
end

"""
    $TYPEDSIGNATURES

Generate an expression for calling the allocator `allocator` to store the result of `expr`.
"""
function codegen_allocator_call!(
        cs::CodegenState{T}, @nospecialize(allocator), expr::BasicSymbolic{T}, expr_idx::Integer;
        allocator_call_expr = __default_allocator_call_expr
    ) where {T}
    allocator isa ExistingBufferAllocator && return allocator.name
    allocator_sym::Symbol = if allocator isa BasicSymbolic{T}
        # If the allocator is a `Returns(buf)` expression, don't bother calling it. Just generate
        # `buf` and use it.
        @match allocator begin
            BSImpl.Term(; f) && if f === Returns || f isa DataType && f <: Returns end => begin
                allocator_idx = populate_ir!(cs.ir, allocator)
                buffer_sym = cs(cs.ir[Graphs.outneighbors(cs.ir.dependency_graph, allocator_idx)[1]])
                return codegen!(cs, expr_idx, buffer_sym)
            end
            _ => nothing
        end
        cs(allocator)
    else
        declare!(cs, get_misc_identifier(cs), allocator)
    end
    sh = shape(expr)::ShapeVecT
    sz_expr = Expr(:tuple)
    @union_split_smallvec sh for ax in sh
        push!(sz_expr.args, length(ax))
    end
    return codegen!(cs, expr_idx, allocator_call_expr(allocator_sym, sz_expr))
end

"""
    $TYPEDSIGNATURES

Replacement of [`SymbolicUtils.Code.toexpr`](@ref) using IR-based codegen.
"""
function fast_toexpr(sym::BasicSymbolic{T}, rewrites::Dict{Any, Any}) where {T}
    ir = IRStructure{T}()
    return fast_toexpr(sym, ir, rewrites)
end

function fast_toexpr(sym, ir::IRStructure{T}, rewrites::Dict{Any, Any}) where {T}
    expr = block = Expr(:block)
    state = CodegenState(expr, block, ir, rewrites)
    state(sym)
    return expr
end

"""
    $TYPEDSIGNATURES
"""
function fast_toexpr(sym::CodegenPrimitive, ir::IRStructure{T}, rewrites::Dict{Any, Any}) where {T}
    expr = block = Expr(:block)
    state = CodegenState(expr, block, ir, rewrites)
    lhs = state(sym)::Symbol
    for line in expr.args
        if Meta.isexpr(line, :(=)) && line.args[1] === lhs
            return line.args[2]
        end
    end
    return _unreachable()
end

"""
    function codegen_function!(fn::F, cs::CodegenState{T}, expr::BasicSymbolic{T}, expr_idx::Integer) where {F, T}

Generate code for `expr` whose operation is `fn` and index in `cs.ir` is `expr_idx`.
Implementers of this function should _only_ dispatch on `F`, and the rest of the types should
be as provided in the signature above.

This function should generate a Julia expression `result` for `expr`, and call
[`SymbolicUtils.Code.codegen!`](@ref)`(cs, expr_idx, result)`. Temporary intermediate values
may be declared via [`SymbolicUtils.Code.declare!`](@ref). This function should return the
value returned by `SymbolicUtils.Code.codegen!`. Any other return value is undefined behavior.

In case the code generation process here requires the results of other symbolic expressions,
it should call `cs` to obtain them. For example, if it requires the generated code for
`arguments(expr)[1]`, it should call `cs(arguments(expr)[1])` to obtain it. This will return
a `Symbol` indicating the identifier in the generated code which is assigned the requested
value.

This function is allowed to non-destructively mutate `cs.ir`. All information present in
`cs.ir` upon entry to this function should be present when it returns; the implementer must
undo any temporary IR additions before returning.
[`SymbolicUtils.Code.rollback!`](@ref) does **not** restore IR or emitted statements — it
only drops codegen-cache bindings after a bookmark from
[`SymbolicUtils.Code.enter_scope`](@ref) (as used by [`SymbolicUtils.Code.exit_scope!`](@ref)).

In case the code generation process requires creating a new scope such as a `for` loop or
`let` block, it should use [`SymbolicUtils.Code.enter_scope`](@ref) and
[`SymbolicUtils.Code.exit_scope!`](@ref).

The code generation in this function does not need to handle checking if `expr` is in
`cs.rewrites`. That functionality is handled elsewhere.
"""
function codegen_function! end

function hoist_invariant_arrays!(cs::CodegenState{T}, ex::BasicSymbolic{T}) where {T}
    invariant(x) = !SymbolicUtils.query(_is_index_variable, cs.ir, x; recurse = x -> iscall(x) && !binds_array_indices(x))
    @match ex begin
        BSImpl.Term(; f, args) && if f === getindex end => begin
            arr = args[1]
            iscall(arr) && is_array_shape(shape(arr)) && invariant(arr) && cs(arr)
        end
        BSImpl.Term(; f, args) && if f === ifelse_branching end => begin
            invariant(ex) ? cs(ex) : hoist_invariant_arrays!(cs, args[1])
        end
        _ => if iscall(ex)
            for a in arguments(ex)
                hoist_invariant_arrays!(cs, a)
            end
        end
    end
    return nothing
end

function loop_index_dependent!(deps::LoopIndexDependencies, predicate::F, ir::IRStructure, idx::Int32) where {F}
    (; memo, pending) = deps
    cached = get(memo, idx, nothing)
    cached === nothing || return cached
    graph = ir.dependency_graph
    push!(pending, (idx, false))
    while !isempty(pending)
        node, expanded = pop!(pending)
        if expanded
            memo[node] = any(child -> memo[child], Graphs.outneighbors(graph, node))
        elseif !haskey(memo, node)
            expr = ir[node]
            if predicate(expr)
                memo[node] = true
            elseif iscall(expr) && !binds_array_indices(expr)
                push!(pending, (node, true))
                for child in Graphs.outneighbors(graph, node)
                    haskey(memo, child) || push!(pending, (child, false))
                end
            else
                memo[node] = false
            end
        end
    end
    return memo[idx]
end

function cached_binding(cs::CodegenState, idx::Integer)
    lhs = get(cs.cache, idx, nothing)
    lhs === nothing && return nothing
    deps = cs.loop_dependencies
    if deps !== nothing && deps.outermost_start < cs.loop_start
        pos = get(cs.cache.scoped_positions, idx, 0)
        # The inner loop rebinds canonical indices used by the enclosing loop.
        if 0 < pos <= cs.loop_start && loop_index_dependent!(deps, _is_index_variable, cs.ir, Int32(idx))
            return nothing
        end
    end
    return lhs
end

function codegen_function!(::Type{ArrayOp{T}}, cs::CodegenState{T}, expr::BasicSymbolic{T}, expr_idx::Integer) where {T}
    _allocator = get_allocator!(cs, zeros)
    output_buffer = codegen_allocator_call!(cs, _allocator, expr, expr_idx)

    # Use graph instead of destructuring `expr`
    nbors = Graphs.outneighbors(cs.ir.dependency_graph, expr_idx)
    innerexpr = SymbolicUtils.get_canonical_expr!(cs.ir, nbors[2])::BasicSymbolic{T}
    reducer = unwrap_const(cs.ir[nbors[3]])
    ranges = unwrap_const(cs.ir[nbors[5]])::SymbolicUtils.RangesT{T}

    new_ranges = RangesT{T}()
    new_expr = unidealize_indices(innerexpr, ranges, new_ranges)
    merge!(new_ranges, ranges)
    hoist_invariant_arrays!(cs, new_expr)

    scoped_cs, bm = enter_scope(cs)
    scoped_cs.loop_start = bm
    if cs.loop_dependencies === nothing
        scoped_cs.loop_dependencies = LoopIndexDependencies(bm)
    end

    inner_result = scoped_cs(new_expr)

    loopvar_order = BasicSymbolic{T}[]
    index_expr = Expr(:call, CartesianIndex)

    # `output_idxs` can be empty/all integers/symbolic. The first two cases are captured by
    # the `Const`, where all loops are reduction loops and we output a scalar or singleton
    # array. If we have parallel loops, then `output_idxs` will contain symbolic entries and
    # it will thus be present as an `array_literal`.
    out_idx_sym = cs.ir[nbors[1]]
    @match out_idx_sym begin
        BSImpl.Const(; val) && if val isa SymbolicUtils.OutIdxT{T} end => begin
            # If this is a `Const`, then none of the elements in `output_idx` are symbolic,
            # so we never populate `loopvar_order`.
            output_idx = val::SymbolicUtils.OutIdxT{T}
            @union_split_smallvec output_idx for (dim, i) in enumerate(output_idx)
                push!(index_expr.args, scoped_cs(i))
                if i isa BasicSymbolic{T}
                    add_output_range!(new_ranges, i, shape(expr), dim)
                    push!(loopvar_order, i)
                end
            end
        end
        BSImpl.Term(; f) && if f === SymbolicUtils.array_literal end => begin
            # Get the neighbors of the `array_literal`.
            out_idx_nbors = Graphs.outneighbors(cs.ir.dependency_graph, nbors[1])
            # The first neighbor is the size tuple, so ignore it.
            for (dim, out_idx_i) in enumerate(Iterators.drop(out_idx_nbors, 1))
                out_idx = cs.ir[out_idx_i]
                @match out_idx begin
                    # Constant index - singleton dimension
                    BSImpl.Const(; val) => push!(index_expr.args, val::Int)
                    # Symbolic index - parallel loop
                    _ => begin
                        add_output_range!(new_ranges, out_idx, shape(expr), dim)
                        push!(index_expr.args, scoped_cs(out_idx))
                        push!(loopvar_order, out_idx)
                    end
                end
            end
        end
    end
    reverse!(loopvar_order)
    ref_expr = Expr(:ref, output_buffer, index_expr)

    declare!(scoped_cs, :__accum, Expr(:call, reducer, ref_expr, inner_result))
    declare!(scoped_cs, :_, Expr(:(=), ref_expr, :__accum))

    append!(loopvar_order, keys(new_ranges))
    unique!(loopvar_order)

    outer_expr = Expr(:block)
    cur_expr = outer_expr
    for lv in loopvar_order
        new_cur_expr = Expr(:block)
        push!(cur_expr.args, Expr(:for, Expr(:(=), scoped_cs(lv), new_ranges[lv]), new_cur_expr))
        cur_expr = new_cur_expr
    end

    scoped_block = exit_scope!(scoped_cs, bm)
    push!(cur_expr.args, scoped_block)

    declare!(cs, :_, outer_expr)

    return declare!(cs, get_misc_identifier(cs), output_buffer)
end

function codegen_function!(f::SymbolicUtils.Fill, cs::CodegenState{T}, expr::BasicSymbolic{T}, expr_idx::Integer) where {T}
    _allocator = get_allocator!(cs, nothing)
    result = Expr(:call)
    if _allocator === nothing
        push!(result.args, fill)
    else
        push!(result.args, fill!)
        output_buffer = codegen_allocator_call!(cs, _allocator, expr, expr_idx)
        push!(result.args, output_buffer)
    end

    push!(result.args, cs(cs.ir[Graphs.outneighbors(cs.ir.dependency_graph, expr_idx)[1]]))
    if _allocator === nothing
        for ax in f.sh
            push!(result.args, length(ax))
        end
        return codegen!(cs, expr_idx, result)
    end
    declare!(cs, get_misc_identifier(cs), result)
    return output_buffer
end

function write_constant_array!(cs::CodegenState{T}, vw::Symbol, val::AbstractArray) where {T}
    for (i, v) in enumerate(val)
        write_target = Expr(:ref, vw, i)
        declare!(cs, write_target, v)
    end
    return
end

@generated function fill_arr!(buffer::AbstractArray, ::Val{sz}, args...) where {sz}
    @assert prod(sz) == length(args)
    result = Expr(:block)
    for (i, idx) in enumerate(CartesianIndices(sz))
        push!(result.args, :(buffer[$(Tuple(idx)...)] = args[$i]))
    end
    push!(result.args, :(return buffer))
    return result
end

@generated function fill_sarr(::Val{sz}, args...) where {sz}
    @assert prod(sz) == length(args)
    return :(SArray{Tuple{$(sz...)}}(args))
end

"""
Maximum total element count for which `fill_sarr` (returning a StaticArray) will be used
instead of the mutable `fill_arr!`.
"""
const STATIC_ARRAY_LIMIT::Int = 16

"""
Limit until which the generated code for an `ArrayMaker`/`array_literal` will use
`fill_sarr`/`fill_arr!` over the standard codegen.
"""
const FILL_ARR_LIMIT = 16

@noinline function get_allocator_and_fill_zero!(allocator, sz)
    buffer = allocator(sz)
    fill!(buffer, 0)
    return buffer
end

function __allocator_call_and_fill_expr(allocator_sym::Symbol, sz_expr::Expr)
    return Expr(:call, get_allocator_and_fill_zero!, allocator_sym, sz_expr)
end

function __is_fill_zero(ex::BasicSymbolic{T}) where {T}
    return @match ex begin
        BSImpl.ArrayOp(; term) && if term !== nothing end => @match term begin
            BSImpl.Term(; f, args) => f isa SymbolicUtils.Fill && SymbolicUtils._iszero(args[1])
            _ => false
        end
        _ => false
    end
end

function __allocator_is_returns_expr(::Type{T}, @nospecialize(ex)) where {T}
    if ex isa BasicSymbolic{T}
        @match ex begin
            BSImpl.Term(; f) => return f === Returns || f isa DataType && f <: Returns
            _ => return false
        end
    end
    return false
end

"""
    batched_setindex!(buffer, idxs, values...)

Write `values[i]` to index `idxs[i]` of `buffer`, in order.

The values are separate arguments instead of a tuple. A tuple of them is built in memory
by the caller and read back here, while some of the arguments are passed in registers.
"""
@noinline function batched_setindex!(buffer::AbstractArray{T, D}, idxs::NTuple{N, CartesianIndex{D}}, values::Vararg{T, N}) where {T, D, N}
    return @inbounds for i in 1:N
        buffer[idxs[i]] = values[i]
    end
end

"""
    fill_value_at!(buffer, value, idxs)

Write `value` to the indices `idxs` of `buffer`.

This is not a method of `batched_setindex!`: for a buffer of `Any`, a call with one index
and a value that is an array of indices would be ambiguous.
"""
@noinline function fill_value_at!(buffer::AbstractArray{T, D}, value::T, idxs::AbstractArray{CartesianIndex{D}}) where {T, D}
    return @inbounds for idx in idxs
        buffer[idx] = value
    end
end

"""
Number of values written by one call of `batched_setindex!`.

Compile time is flat between 16 and 64, and the larger the batch, the slower the generated
code runs.
"""
BATCHED_SETINDEX_BATCH_SIZE::Int = 16

"""
Key in `CodegenState.rewrites` that enables fused broadcast codegen when set to `true`
(default `false`). Elementwise array expressions (symbolic `broadcast`s, sums of arrays and
products of an array with scalars) are then evaluated as one lazy `Broadcast.broadcasted`
tree per expression, slices of read-only arrays are read through `view`s, and `ArrayMaker`
regions are written in place with `Broadcast.materialize!`: one kernel per region on GPU
arrays instead of one per operation and slice, and no temporaries. Each fused expression is
its own broadcast specialization to compile, so it is opt-in.

On the CPU, fused and eager results are bitwise identical. On GPU arrays they can differ by
floating-point contraction: within one fused kernel the GPU compiler turns a multiply and a
following add into an FMA, which eager evaluation, storing to memory between kernels, cannot.
Differences are typically 1 ulp, and larger in ulp on entries that cancel to near zero.
"""
const FUSE_BROADCASTS_KEY = :fuse_broadcasts

"""
Key in `CodegenState.rewrites` that, while an `ArrayMaker` is generated, maps the IR index
of each array its fused regions read through a `view` to the identifier holding that array
unaliased from the output buffer.
"""
const FUSION_SOURCES_KEY = :__fusion_sourcesₛᵧₘ

"""
Key in `CodegenState.rewrites` that, when `false` (default `true`), generates fused
`ArrayMaker` regions without unaliasing their inputs from the output buffer: no input is
copied on entry, and no broadcast copies its inputs, on the CPU or on GPU arrays. Set it
only when no region reads memory that a region of the same `ArrayMaker` writes, except the
elements a region reads at the same index it writes them, as in `u[r] .= u[r] .+ dt .* f`.
"""
const FUSE_UNALIAS_KEY = :fuse_unalias

"""
Key in `CodegenState.rewrites` that, when `true` (default `false`), converts each
floating-point scalar argument of a fused `ArrayMaker` region, such as a literal `4.0` or a
scalar parameter, to the element type of the output buffer, once per call outside the
broadcast. A `Float32` output is then computed in `Float32` arithmetic rather than promoted to
`Float64` by its constants, at the cost of rounding them to `Float32`. Array arguments are not
converted.
"""
const FUSE_OUTPUT_ELTYPE_KEY = :fuse_output_eltype

"""
Key in `CodegenState.rewrites` that, while an `ArrayMaker` is generated with
[`FUSE_OUTPUT_ELTYPE_KEY`](@ref), holds the identifier bound to the output's element type.
"""
const FUSION_ELTYPE_KEY = :__fusion_eltypeₛᵧₘ

# `x` as a `T` when both are floating-point (see `FUSE_OUTPUT_ELTYPE_KEY`); otherwise `x`.
@inline scalar_as(::Type{T}, x::AbstractFloat) where {T <: AbstractFloat} = convert(T, x)
@inline scalar_as(::Type, x) = x

"""
    fused_materialize(bc)
    fused_materialize!(dest, bc)

`Broadcast.materialize` and `Broadcast.materialize!` behind a call that is never inlined, so
a function with many fused broadcasts makes one call per broadcast instead of inlining every
broadcast loop into its own body.
"""
@noinline fused_materialize(bc) = Base.Broadcast.materialize(bc)
@noinline fused_materialize!(dest, bc) = Base.Broadcast.materialize!(dest, bc)

"""
    NoUnalias(f)

Calls `f`. As the function of a `Broadcasted`, it makes `Broadcast.preprocess` skip
unaliasing the broadcast's inputs from its destination. CPU broadcasts and GPUArrays both
preprocess through it.
"""
struct NoUnalias{F}
    f::F
end
@inline (n::NoUnalias)(args...) = n.f(args...)

@inline function Base.Broadcast.preprocess(
        _, bc::Base.Broadcast.Broadcasted{S, A, <:NoUnalias}
    ) where {S <: Union{Nothing, Base.Broadcast.BroadcastStyle}, A}
    return Base.Broadcast.Broadcasted{S}(
        bc.f, Base.Broadcast.preprocess_args(nothing, bc.args), bc.axes
    )
end

"""
    fused_materialize_noalias!(dest, bc)

[`fused_materialize!`](@ref) without unaliasing the inputs of `bc` from `dest` (see
[`FUSE_UNALIAS_KEY`](@ref)). Broadcast copies every input that might share memory with
`dest`, which for views into one state vector is all of them, on the CPU and on GPU arrays.
"""
@noinline function fused_materialize_noalias!(dest, bc::Base.Broadcast.Broadcasted{S}) where {S}
    return Base.Broadcast.materialize!(dest, Base.Broadcast.Broadcasted{S}(NoUnalias(bc.f), bc.args, bc.axes))
end
@noinline fused_materialize_noalias!(dest, bc) = Base.Broadcast.materialize!(dest, bc)

"""
    is_elementwise_call(f)

Whether a call `f(g, As...)` computes `broadcast(g, As...)`, so that fused broadcast codegen
(see [`FUSE_BROADCASTS_KEY`](@ref)) treats a term `f(g, As...)` as an elementwise node with
function `g`. `true` only for `broadcast`; a package that spells its broadcasts through a
wrapper of `broadcast`, for example one that is never inlined, adds a method for it.
"""
is_elementwise_call(f) = f === broadcast

"""
    $TYPEDEF

The parts of an elementwise array expression (see [`fusable_parts`](@ref)): `f` is the IR
index of the broadcast function, or `+` / `*` themselves, and `args` the IR indices of its
arguments.

$TYPEDFIELDS
"""
struct FusableParts
    f::Union{Int32, typeof(+), typeof(*)}
    args::Vector{Int32}
end

"""
    $TYPEDSIGNATURES

The parts of the elementwise array expression at `idx` as a [`FusableParts`](@ref).
Elementwise expressions are symbolic `broadcast`s, sums of arrays of one shape and
products of one array with scalars. Returns `nothing` for anything else, including matrix
products.
"""
function fusable_parts(cs::CodegenState{T}, idx::Integer) where {T}
    get(cs.rewrites, FUSE_BROADCASTS_KEY, false)::Bool || return nothing
    sym = cs.ir[idx]
    return @match sym begin
        BSImpl.ArrayOp(; term) => if term isa BasicSymbolic{T} && is_elementwise_call(operation(term))::Bool
            elementwise_call_parts(cs, idx)
        else
            nothing
        end
        BSImpl.Term(; f) && if is_elementwise_call(f)::Bool end => elementwise_call_parts(cs, idx)
        BSImpl.AddMul() => elementwise_addmul_parts(cs, sym, idx)
        BSImpl.Term(; f) && if f === (+) || f === (*) end => elementwise_addmul_parts(cs, sym, idx)
        _ => nothing
    end
end

# `f(g, As...)` at `idx`, with `is_elementwise_call(f)`: the function `g` and arrays `As`.
function elementwise_call_parts(cs::CodegenState, idx::Integer)
    nbors = collect(Int32, Graphs.outneighbors(cs.ir.dependency_graph, idx))
    return FusableParts(first(nbors), nbors[2:end])
end

# `+` of arrays of one shape, or `*` of one array and scalars, at `idx`.
function elementwise_addmul_parts(cs::CodegenState{T}, sym::BasicSymbolic{T}, idx::Integer) where {T}
    sh = shape(sym)
    (sh isa ShapeVecT && !isempty(sh)) || return nothing
    args = collect(Int32, addmul_arg_idxs(cs, sym, idx))
    if operation(sym) === (+)
        all(a -> isequal(shape(cs.ir[a]), sh), args) || return nothing
        return FusableParts(+, args)
    end
    arrays = filter(a -> !(symtype(cs.ir[a]) <: Number), args)
    length(arrays) == 1 && isequal(shape(cs.ir[only(arrays)]), sh) || return nothing
    return FusableParts(*, args)
end

"""
    $TYPEDSIGNATURES

Whether the array at `idx` is read-only for the duration of the generated function: a named
variable (a function argument or a bound name) or a `reshape` / `view` of one with constant
arguments. Computed arrays are excluded, since an output buffer is computed and written in
place.
"""
function is_readonly_source(cs::CodegenState{T}, idx::Integer) where {T}
    sym = cs.ir[idx]
    get(cs.rewrites, sym, nothing) isa Symbol && return true
    issym(sym) && return true
    iscall(sym) && (operation(sym) === reshape || operation(sym) === view) || return false
    nbors = collect(Int32, Graphs.outneighbors(cs.ir.dependency_graph, idx))
    return all(i -> SymbolicUtils.isconst(cs.ir[i]), nbors[2:end]) &&
        is_readonly_source(cs, first(nbors))
end

"""
    $TYPEDSIGNATURES

For a slice `A[r...]` at `idx` with constant ranges `r` of a read-only array `A` (see
[`is_readonly_source`](@ref)), the IR indices of `A` and the ranges, so a fused broadcast can
read it through a `view` instead of a copy. `nothing` otherwise.
"""
function view_slice_parts(cs::CodegenState{T}, idx::Integer) where {T}
    sym = cs.ir[idx]
    iscall(sym) && operation(sym) === getindex || return nothing
    nbors = collect(Int32, Graphs.outneighbors(cs.ir.dependency_graph, idx))
    length(nbors) >= 2 || return nothing
    for i in nbors[2:end]
        r = cs.ir[i]
        SymbolicUtils.isconst(r) && unwrap_const(r) isa AbstractRange{<:Integer} || return nothing
    end
    is_readonly_source(cs, first(nbors)) || return nothing
    return nbors
end

# Number of uses of each elementwise node and slice within the fused tree rooted at `idx`.
# Nodes used more than once are materialized once rather than recomputed per use.
function count_fused_uses!(uses::Dict{Int32, Int}, cs::CodegenState, idx::Integer)
    parts = fusable_parts(cs, idx)
    parts === nothing && return uses
    for a in parts.args
        n = get(uses, a, 0)
        uses[a] = n + 1
        n == 0 && count_fused_uses!(uses, cs, a)
    end
    return uses
end

function lazy_broadcast_expr(cs::CodegenState{T}, idx::Integer, uses, sources) where {T}
    parts = fusable_parts(cs, idx)
    # An integer power is `literal_pow`, as in eager codegen, so fused results match it.
    if use_literal_pow(cs.rewrites) && parts.f isa Int32 && length(parts.args) == 2 && unwrap_const(cs.ir[parts.f]) === (^)
        p = literal_pow_exponent(unwrap_const(cs.ir[parts.args[2]]))
        if p !== nothing
            base = fused_arg_expr(cs, parts.args[1], uses, sources)
            return Expr(:call, Base.Broadcast.broadcasted, Base.literal_pow, ^, base, p)
        end
    end
    f = parts.f isa Int32 ? cs(cs.ir[parts.f]) : parts.f
    ex = Expr(:call, Base.Broadcast.broadcasted, f)
    for a in parts.args
        push!(ex.args, fused_arg_expr(cs, a, uses, sources))
    end
    return ex
end

# A non-elementwise argument of a fused tree, with scalars converted to the output's element
# type when `FUSE_OUTPUT_ELTYPE_KEY` is set.
function fused_leaf_expr(cs::CodegenState{T}, idx::Integer) where {T}
    ex = cs(cs.ir[idx])
    eltype_expr = get(cs.rewrites, FUSION_ELTYPE_KEY, nothing)::Union{Nothing, Symbol}
    (eltype_expr === nothing || !(symtype(cs.ir[idx]) <: Number)) && return ex
    return declare!(cs, get_misc_identifier(cs), Expr(:call, scalar_as, eltype_expr, ex))
end

function fused_arg_expr(cs::CodegenState{T}, idx::Integer, uses, sources) where {T}
    if uses[idx] == 1 && fusable_parts(cs, idx) !== nothing
        return lazy_broadcast_expr(cs, idx, uses, sources)
    end
    nbors = view_slice_parts(cs, idx)
    nbors === nothing && return fused_leaf_expr(cs, idx)
    src = sources === nothing ? nothing : get(sources, first(nbors), nothing)
    src === nothing && (src = cs(cs.ir[first(nbors)]))
    ex = Expr(:call, view, src)
    for i in nbors[2:end]
        push!(ex.args, cs(cs.ir[i]))
    end
    return ex
end

"""
    $TYPEDSIGNATURES

The elementwise expression at `idx` as one lazy `Broadcast.broadcasted` tree: elementwise
arguments used once are nested lazily, slices of read-only arrays become `view`s, and every
other argument is generated as usual.
"""
function fused_broadcast_expr(cs::CodegenState{T}, idx::Integer) where {T}
    uses = count_fused_uses!(Dict{Int32, Int}(), cs, idx)
    sources = get(cs.rewrites, FUSION_SOURCES_KEY, nothing)::Union{Nothing, Dict{Int32, Symbol}}
    return lazy_broadcast_expr(cs, idx, uses, sources)
end

function codegen_fused_root!(cs::CodegenState{T}, idx::Integer) where {T}
    return codegen!(cs, idx, Expr(:call, fused_materialize, fused_broadcast_expr(cs, idx)))
end

# The elementwise expression an `ArrayMaker` region value at `idx` evaluates: the value
# itself, or the argument of `vec(value)`. `nothing` if it is not elementwise.
function fused_region_root(cs::CodegenState{T}, idx::Integer) where {T}
    fusable_parts(cs, idx) === nothing || return idx
    sym = cs.ir[idx]
    iscall(sym) && operation(sym) === vec || return nothing
    nbors = collect(Int32, Graphs.outneighbors(cs.ir.dependency_graph, idx))
    length(nbors) == 1 && fusable_parts(cs, only(nbors)) !== nothing || return nothing
    return only(nbors)
end

# Evaluate the region value rooted at `root_idx` in one broadcast straight into the view `vw`
# of the output, reshaped when the value's shape differs from the region's (`copyto!` order).
function write_fused_region!(cs::CodegenState{T}, vw::Symbol, region, root_idx::Integer) where {T}
    sh = shape(cs.ir[root_idx])::ShapeVecT
    dest = vw
    if length(region) != length(sh) || any(i -> length(region[i]) != length(sh[i]), eachindex(sh))
        dims = Expr(:tuple)
        for ax in sh
            push!(dims.args, length(ax))
        end
        dest = declare!(cs, get_misc_identifier(cs), Expr(:call, reshape, vw, dims))
    end
    bc = fused_broadcast_expr(cs, root_idx)
    materialize = get(cs.rewrites, FUSE_UNALIAS_KEY, true)::Bool ? fused_materialize! :
        fused_materialize_noalias!
    return declare!(cs, :_, Expr(:call, materialize, dest, bc))
end

# Declare each read-only array the fused regions among `value_idxs` read through a view as
# `Base.unalias(output_buffer, A)`, so the regions read the inputs as they were on entry even
# if an input shares memory with the output being written.
function unaliased_fusion_sources!(cs::CodegenState{T}, output_buffer, value_idxs) where {T}
    srcs = OrderedSet{Int32}()
    seen = Set{Int32}()
    for val_idx in value_idxs
        root = fused_region_root(cs, val_idx)
        root === nothing || collect_fusion_sources!(srcs, seen, cs, root)
    end
    sources = Dict{Int32, Symbol}()
    for s in srcs
        sources[s] = declare!(
            cs, get_misc_identifier(cs),
            Expr(:call, Base.unalias, output_buffer, cs(cs.ir[s]))
        )
    end
    return sources
end

function collect_fusion_sources!(srcs, seen, cs::CodegenState, idx::Integer)
    idx in seen && return
    push!(seen, idx)
    parts = fusable_parts(cs, idx)
    if parts === nothing
        nbors = view_slice_parts(cs, idx)
        nbors === nothing || push!(srcs, first(nbors))
        return
    end
    for a in parts.args
        collect_fusion_sources!(srcs, seen, cs, a)
    end
    return
end

function is_materialized(cs::CodegenState{T}, val, idx) where {T}
    cached_binding(cs, idx) isa Symbol && return true
    rewritten = get(cs.rewrites, val, nothing)
    return rewritten !== nothing && !(rewritten isa BasicSymbolic{T})
end

function codegen_function!(::Type{ArrayMaker{T}}, cs::CodegenState{T}, expr::BasicSymbolic{T}, expr_idx::Integer) where {T}
    _allocator = get_allocator!(cs, zeros)
    len = length(expr)::Int

    # We can only rely on the graph during codegen, so this is a roundabout way of obtaining
    # the `regions` and `values` fields of the `ArrayMaker`.
    expr_nbors = Graphs.outneighbors(cs.ir.dependency_graph, expr_idx)
    regions = unwrap_const(cs.ir[expr_nbors[1]])::SymbolicUtils.RegionsT
    values_expr_idx = expr_nbors[2]
    values_args = Graphs.outneighbors(cs.ir.dependency_graph, values_expr_idx)
    # Indices of the expressions in `values`.
    values_exprs_idxs = collect(Iterators.drop(values_args, 1))
    sh = shape(expr)

    # The array is small enough, so scalarize it and use `fill_arr!` or `fill_sarr`.
    if len <= FILL_ARR_LIMIT
        expr = SymbolicUtils.get_canonical_expr!(cs.ir, expr_idx)
        sz_expr = Expr(:tuple)
        for ax in sh
            push!(sz_expr.args, length(ax))
        end
        if len <= STATIC_ARRAY_LIMIT && _allocator === zeros
            result = Expr(:call, fill_sarr, Expr(:call, Val, sz_expr))
            for idx in SymbolicUtils.stable_eachindex(expr)
                push!(result.args, cs(expr[idx]))
            end
        else
            output_buffer = codegen_allocator_call!(cs, _allocator, expr, expr_idx)
            result = Expr(:call, fill_arr!, output_buffer)
            push!(result.args, Expr(:call, Val, sz_expr))
            for idx in SymbolicUtils.stable_eachindex(expr)
                push!(result.args, cs(expr[idx]))
            end
        end
        return declare!(cs, get_misc_identifier(cs), result)
    end

    if _allocator !== zeros && !__allocator_is_returns_expr(T, _allocator) &&
            !(_allocator isa ExistingBufferAllocator) && isequal(regions[1], sh) && __is_fill_zero(cs.ir[first(values_exprs_idxs)])
        output_buffer = codegen_allocator_call!(
            cs, _allocator, expr, expr_idx;
            allocator_call_expr = __allocator_call_and_fill_expr
        )
        ndrop = 1
    else
        output_buffer = codegen_allocator_call!(cs, _allocator, expr, expr_idx)
        ndrop = 0
    end
    old_fusion_sources = get(cs.rewrites, FUSION_SOURCES_KEY, nothing)::Union{Nothing, Dict{Int32, Symbol}}
    cs.rewrites[FUSION_SOURCES_KEY] = if get(cs.rewrites, FUSE_UNALIAS_KEY, true)::Bool
        unaliased_fusion_sources!(cs, output_buffer, Iterators.drop(values_exprs_idxs, ndrop))
    else
        Dict{Int32, Symbol}()
    end

    # Indices and values of regions that write to a scalar
    scalar_idxs = Dict{ShapeVecT, Any}()
    # `false` writes single-element regions holding an array expression through a view
    # of the output, like other regions, instead of scalarizing them.
    scalarize_single_element_regions = get(cs.rewrites, :scalarize_single_element_regions, true)::Bool
    D = length(sh)::Int
    eltype_expr = declare!(cs, get_misc_identifier(cs), Expr(:call, eltype, output_buffer))
    old_fusion_eltype = get(cs.rewrites, FUSION_ELTYPE_KEY, nothing)::Union{Nothing, Symbol}
    cs.rewrites[FUSION_ELTYPE_KEY] = get(cs.rewrites, FUSE_OUTPUT_ELTYPE_KEY, false)::Bool ?
        eltype_expr : nothing
    one_expr = Expr(:call, one, eltype_expr)
    negone_expr = Expr(:call, :(-), one_expr)

    # With `EAGER_SCALAR_WRITES_KEY`: the regions whose value is in a variable and not
    # written yet, and whether a call of `batched_setindex!` was inlined already.
    eager = eager_scalar_writes(cs)
    pending_regions = ShapeVecT[]
    inlined_call = false

    function materialize_scalar_writes(scalar_regions = collect(keys(scalar_idxs)))
        idxs = CartesianIndex{D}[CartesianIndex{D}(Tuple(map(first, region))) for region in scalar_regions]
        # The regions are distinct, so the order of the writes is free: write in the
        # order of the memory of an `Array`.
        order = sortperm(idxs)
        idxs = idxs[order]
        tables = scalar_write_tables(cs)
        values = Any[]
        isconst = Bool[]
        for region in view(scalar_regions, order)
            _val = scalar_idxs[region]
            if _val === 1 || _val === -1
                # Evaluated once for all the indices it is written to.
                push!(values, _val === 1 ? one_expr : negone_expr)
                push!(isconst, true)
            elseif _val isa ScalarConstant
                push!(values, _val.value)
                push!(isconst, true)
            else
                # Anything that is not a number is the name of a variable holding the value.
                push!(values, _val)
                push!(isconst, tables && _val isa Number)
            end
        end
        inlined_call |= emit_scalar_writes!(
            cs, output_buffer, idxs, values, isconst, eltype_expr; inline_last = !inlined_call
        )
        return nothing
    end

    # Write the regions whose value is in a variable, so that those variables are not
    # needed any longer. A region that was given another value since is skipped: the
    # later one is what `scalar_idxs` holds.
    function materialize_pending_writes()
        ready = unique!(filter!(region -> get(scalar_idxs, region, nothing) isa Symbol, pending_regions))
        isempty(ready) || materialize_scalar_writes(copy(ready))
        foreach(region -> delete!(scalar_idxs, region), ready)
        empty!(pending_regions)
        return nothing
    end

    # The value of the element of a single-element region at `idx` in the IR: the number
    # itself if it is a numeric constant that may be written from a table, and the name
    # of the variable holding it otherwise.
    function scalar_region_value(idx)
        node = cs.ir[idx]
        const_val = @match node begin
            BSImpl.Const(; val) => val
            _ => nothing
        end
        (const_val isa Number && scalar_write_tables(cs)) || return cs(node)
        return ScalarConstant(const_val)
    end

    for cur_region in Iterators.drop(eachindex(regions), ndrop)
        region = regions[cur_region]
        val_idx = values_exprs_idxs[cur_region]
        val = cs.ir[val_idx]
        # We are writing to a single element
        if all(isone ∘ length, region)
            # The goal is to batch scalar writes, so we defer them. Storing them in a
            # `Dict` allows later writes to overwrite earlier ones without additional
            # codegen.
            deferred = @match val begin
                BSImpl.Const(; val = _val) => begin
                    _inner = first(_val)
                    if _isone(_inner)
                        scalar_idxs[region] = 1
                    elseif _isone(-_inner)
                        scalar_idxs[region] = -1
                    else
                        scalar_idxs[region] = _inner
                    end
                    true
                end
                BSImpl.Term(; f) && if f === SymbolicUtils.array_literal end => begin
                    first_val_idx = Graphs.outneighbors(cs.ir.dependency_graph, val_idx)[2]
                    scalar_idxs[region] = scalar_region_value(first_val_idx)
                    true
                end
                BSImpl.Term(; f) && if f isa Union{DataType, UnionAll} && f <: StaticArraysCore.StaticArray end => begin
                    first_val_idx = Graphs.outneighbors(cs.ir.dependency_graph, val_idx)[1]
                    scalar_idxs[region] = scalar_region_value(first_val_idx)
                    true
                end
                # Any other value is an array expression. Scalarizing it indexes its inputs
                # and the output elementwise, which arrays that disallow scalar indexing
                # (such as GPU arrays) reject, so callers can opt into writing it as a
                # block below instead.
                _ => if scalarize_single_element_regions
                    # Unfortunately, scalarizing `val` requires getting the canonical expr.
                    canon_ex = SymbolicUtils.get_canonical_expr!(cs.ir, val_idx)
                    scalar_idxs[region] = cs(canon_ex[SymbolicUtils.stable_eachindex(canon_ex)[1]])
                    true
                else
                    false
                end
            end
            if deferred
                if eager && scalar_idxs[region] isa Symbol
                    push!(pending_regions, region)
                    length(pending_regions) >= BATCHED_SETINDEX_BATCH_SIZE && materialize_pending_writes()
                end
                continue
            end
        end

        # We are writing to a block. First, materialize all scalar writes that happened until now.
        # This is operating on the assumption that non-scalar writes conflict with all scalar writes.
        # If this case is hit frequently, it might be useful to check for actual conflicts.
        if !isempty(scalar_idxs)
            materialize_scalar_writes()
        end
        empty!(scalar_idxs)
        empty!(pending_regions)
        # Materialize the view into the output buffer that we will write to.
        view_expr = Expr(:call, view, output_buffer)
        @union_split_smallvec region append!(view_expr.args, region)
        vw = declare!(cs, get_misc_identifier(cs), view_expr)
        inner_idx = val_idx
        if iscall(val) && operation(val) === with_allocator
            inner_idx = Graphs.outneighbors(cs.ir.dependency_graph, val_idx)[2]
        end
        inner = cs.ir[inner_idx]
        source = nothing
        if is_materialized(cs, val, val_idx)
            source = val
        elseif is_materialized(cs, inner, inner_idx)
            source = inner
        end
        @match val begin
            _ && if source !== nothing end => declare!(cs, get_misc_identifier(cs), Expr(:call, copyto!, vw, cs(source)))
            # Replace the allocator. We want it to write directly to the output
            # No point constructing a new expression, just do what `with_allocator`
            # would do in `codegen_ir!`.
            BSImpl.Term(; f) && if f === with_allocator end => begin
                old_allocator = add_allocator!(cs, ExistingBufferAllocator(vw))
                cs(inner)
                reset_allocator!(cs, old_allocator)
            end
            # Any other operation that supports `with_allocator` should be generated to
            # write to the buffer directly.
            _ && if supports_with_allocator(val) end => begin
                old_allocator = add_allocator!(cs, ExistingBufferAllocator(vw))
                cs(val)
                reset_allocator!(cs, old_allocator)
            end
            # Constant arrays can special-case
            BSImpl.Const(; val) => write_constant_array!(cs, vw, val)
            # An elementwise value is evaluated in one fused broadcast into the output.
            _ && if fused_region_root(cs, val_idx) !== nothing end => begin
                root_idx = fused_region_root(cs, val_idx)
                write_fused_region!(cs, vw, region, root_idx)
            end
            # We don't have a fallback, so materialize the array corresponding to `val`
            # and `copyto!` it into the output buffer.
            _ => begin
                temp_array = cs(val)
                declare!(cs, get_misc_identifier(cs), Expr(:call, copyto!, vw, temp_array))
            end
        end
    end
    if !isempty(scalar_idxs)
        materialize_scalar_writes()
    end
    if old_fusion_sources === nothing
        delete!(cs.rewrites, FUSION_SOURCES_KEY)
    else
        cs.rewrites[FUSION_SOURCES_KEY] = old_fusion_sources
    end
    if old_fusion_eltype === nothing
        delete!(cs.rewrites, FUSION_ELTYPE_KEY)
    else
        cs.rewrites[FUSION_ELTYPE_KEY] = old_fusion_eltype
    end
    return declare!(cs, get_misc_identifier(cs), output_buffer)
end

function codegen_function!(
        ::typeof(SymbolicUtils.array_literal), cs::CodegenState{T}, expr::BasicSymbolic{T},
        expr_idx::Integer
    ) where {T}
    _allocator = get_allocator!(cs, nothing)
    if _allocator === nothing
        return codegen_function_no_nanmath!(SymbolicUtils.array_literal, cs, expr, expr_idx)
    end
    args_idxs = Graphs.outneighbors(cs.ir.dependency_graph, expr_idx)
    sh = @match expr begin
        BSImpl.Term(; shape) => shape
    end
    len = length(expr)::Int

    if len <= FILL_ARR_LIMIT
        sz_val = unwrap_const(cs.ir[first(args_idxs)])
        if len <= STATIC_ARRAY_LIMIT && _allocator === zeros
            result = Expr(:call, fill_sarr, Expr(:call, Val, sz_val))
            for arg_idx in Iterators.drop(args_idxs, 1)
                push!(result.args, cs(cs.ir[arg_idx]))
            end
        else
            output_buffer = codegen_allocator_call!(cs, _allocator, expr, expr_idx)
            result = Expr(:call, fill_arr!, output_buffer, Expr(:call, Val, sz_val))
            for arg_idx in Iterators.drop(args_idxs, 1)
                push!(result.args, cs(cs.ir[arg_idx]))
            end
        end
        return declare!(cs, get_misc_identifier(cs), result)
    end
    output_buffer = codegen_allocator_call!(cs, _allocator, expr, expr_idx)

    eltype_expr = declare!(cs, get_misc_identifier(cs), Expr(:call, eltype, output_buffer))
    cart_idxs = CartesianIndices(Tuple(sh::ShapeVecT))
    # In the order of the elements, as the constants among them are written with the rest.
    idxs = vec(collect(cart_idxs))
    values = Any[cs(cs.ir[arg_idx]) for arg_idx in Iterators.drop(args_idxs, 1)]
    emit_scalar_writes!(cs, output_buffer, idxs, values, falses(length(values)), eltype_expr)

    return output_buffer
end

"""
Somewhat arbitrary limit for the maximum number of arguments when calling n-ary
functions such as `+` or `*`.
"""
const NARY_CALL_LIMIT = 12

function addmul_arg_idxs(cs::CodegenState{T}, expr::BasicSymbolic{T}, expr_idx::Integer) where {T}
    if get(cs.rewrites, :sort_addmul, true)::Bool
        @assert isempty(cs.ir.non_canonical_idxs) "Sorted add/mul requires canonical IRStructure"
        args_idxs = Int32[]
        sargs = sorted_arguments(expr)
        for arg in sargs
            push!(args_idxs, cs.ir[arg])
        end
        # For type-stability, so it matches with the other branch
        return SymbolicUtils.AdjView{Int32}(args_idxs)
    else
        return Graphs.outneighbors(cs.ir.dependency_graph, expr_idx)
    end
end

function codegen_function!(@nospecialize(op::Union{typeof(*), typeof(+)}), cs::CodegenState{T}, expr::BasicSymbolic{T}, expr_idx::Integer) where {T}
    if !(symtype(expr) <: Number) && fusable_parts(cs, expr_idx) !== nothing
        return codegen_fused_root!(cs, expr_idx)
    end
    args_idxs = addmul_arg_idxs(cs, expr, expr_idx)

    if length(args_idxs) == 1
        return codegen!(cs, expr_idx, Expr(:call, op, cs(cs.ir[first(args_idxs)])))
    elseif length(args_idxs) == 2
        return codegen!(cs, expr_idx, Expr(:call, op, cs(cs.ir[args_idxs[1]]), cs(cs.ir[args_idxs[2]])))
    end

    if symtype(expr) <: Number
        cur = Expr(:call, op)
        for (i, idx) in enumerate(args_idxs)
            if i % NARY_CALL_LIMIT == 0
                cur = Expr(:call, op, cur, cs(cs.ir[idx]))
            else
                push!(cur.args, cs(cs.ir[idx]))
            end
        end
        return codegen!(cs, expr_idx, cur)
    end

    # This is tensor add/mul. Do a `foldl`-esque implementation reinserting into the IR. This
    # CSEs identical matrix multiplications reliably. `A * B * C` and `A * B * D` will
    # reuse the common prefix result. Reuse in addition relies on hash ordering.
    prefix_args = ArgsT{T}()
    resize!(prefix_args, length(args_idxs) - 1)
    for i in 1:length(prefix_args)
        prefix_args[i] = cs.ir[args_idxs[i]]
    end
    # Yes, we could call `promote_symtype` and `promote_shape` but those don't really make
    # a difference in codegen and the entire point is to reuse common prefixes. Reusing
    # `symtype` and `shape` of `expr` is problematic because of `Matrix * Vector` et. al.
    # All we want is to recurse back into this method and for identical prefixes to hashcons
    # identically, which this accomplishes.
    prefix_term = BSImpl.Term{T}(op, prefix_args; type = Any, shape = Unknown(-1))
    prefix_expr = cs(prefix_term)
    last_term = cs.ir[args_idxs[length(args_idxs)]]
    last_expr = cs(last_term)
    return codegen!(cs, expr_idx, Expr(:call, op, prefix_expr, last_expr))
end

function _ir_product_root_factors(cs::CodegenState, product, product_idx)
    factors = Expr(:tuple)
    for idx in addmul_arg_idxs(cs, product, product_idx)
        factor = cs.ir[idx]
        base, n = factor, 1
        if SymbolicUtils.isterm(factor) && operation(factor) === (^) && get(cs.rewrites, factor, nothing) === nothing
            children = Graphs.outneighbors(cs.ir.dependency_graph, idx)
            if length(children) == 2
                exponent = unwrap_const(cs.ir[children[2]])
                if SymbolicUtils._positive_root_factor_exponent(exponent)
                    base, n = cs.ir[children[1]], exponent
                end
            end
        end
        push!(factors.args, Expr(:call, Pair, cs(base), n))
    end
    return factors
end

function codegen_function!(op::typeof(^), cs::CodegenState{T}, expr::BasicSymbolic{T}, expr_idx::Integer) where {T}
    base_idx, exp_idx = Graphs.outneighbors(cs.ir.dependency_graph, expr_idx)
    base_node = cs.ir[base_idx]
    exp = cs.ir[exp_idx]
    use_nanmath = __use_nanmath(cs.rewrites, expr, base_node, exp)
    if SymbolicUtils._is_grouped_root_product(base_node) && !is_array_shape(shape(expr)) &&
            get(cs.rewrites, base_node, nothing) === nothing && _codegen_fractional_exponent(exp)
        root_op = use_nanmath ? NaNMath.pow : op
        factors = _ir_product_root_factors(cs, base_node, base_idx)
        exponent = SymbolicUtils.isconst(exp) ? unwrap_const(exp) : cs(exp)
        return codegen!(cs, expr_idx, Expr(:call, SymbolicUtils._evaluate_product_power, root_op, exponent, factors))
    end
    base_sym = cs(base_node)
    return @match exp begin
        BSImpl.Const(; val) => begin
            if val isa Real
                if _isone(val)
                    return codegen!(cs, expr_idx, base_sym)
                end
                if _isone(-val)
                    return codegen!(cs, expr_idx, Expr(:call, inv, base_sym))
                end
                if use_literal_pow(cs.rewrites)
                    p = literal_pow_exponent(val)
                    if p !== nothing
                        return codegen!(cs, expr_idx, Expr(:call, Base.literal_pow, ^, base_sym, p))
                    end
                end
                if !(val isa Integer) && use_nanmath
                    op = NaNMath.pow
                end
            end
            return codegen!(cs, expr_idx, Expr(:call, op, base_sym, val))
        end
        _ => begin
            exp_sym = cs(exp)
            if use_nanmath
                return codegen!(cs, expr_idx, Expr(:call, NaNMath.pow, base_sym, exp_sym))
            else
                return codegen!(cs, expr_idx, Expr(:call, ^, base_sym, exp_sym))
            end
        end
    end
end

function widen_float(x::AbstractFloat, other::Real)
    T = typeof(other)
    return promote_type(typeof(x), T) === T ? convert(T, x) : x
end
widen_float(x, other) = x

function widen_literal(x::Integer, other::Real)
    T = typeof(other)
    return !(T <: Integer) && -maxintfloat(Float16) <= x <= maxintfloat(Float16) && promote_type(typeof(x), T) === T ? convert(T, x) : x
end
widen_literal(x, other) = widen_float(x, other)

function widened_branches(cs::CodegenState{T}, true_idx, false_idx) where {T}
    a, b = cs(cs.ir[true_idx]), cs(cs.ir[false_idx])
    lit_a, lit_b = SymbolicUtils.isconst(cs.ir[true_idx]), SymbolicUtils.isconst(cs.ir[false_idx])
    return (lit_b ? a : Expr(:call, lit_a ? widen_literal : widen_float, a, b)),
        (lit_a ? b : Expr(:call, lit_b ? widen_literal : widen_float, b, a))
end

function codegen_function!(op::typeof(broadcast), cs::CodegenState{T}, expr::BasicSymbolic{T}, expr_idx::Integer) where {T}
    fusable_parts(cs, expr_idx) === nothing || return codegen_fused_root!(cs, expr_idx)
    args_idxs = Graphs.outneighbors(cs.ir.dependency_graph, expr_idx)
    if use_literal_pow(cs.rewrites) && length(args_idxs) == 3 && unwrap_const(cs.ir[args_idxs[1]]) === (^)
        p = literal_pow_exponent(unwrap_const(cs.ir[args_idxs[3]]))
        if p !== nothing
            base_sym = cs(cs.ir[args_idxs[2]])
            return codegen!(cs, expr_idx, Expr(:call, fused_materialize, Expr(:call, Base.Broadcast.broadcasted, Base.literal_pow, ^, base_sym, p)))
        end
    end
    return codegen_function_no_nanmath!(op, cs, expr, expr_idx)
end

function codegen_function!(::typeof(ifelse), cs::CodegenState{T}, expr::BasicSymbolic{T}, expr_idx::Integer) where {T}
    cond_idx, true_idx, false_idx = Graphs.outneighbors(cs.ir.dependency_graph, expr_idx)
    cond = cs(cs.ir[cond_idx])
    a, b = widened_branches(cs, true_idx, false_idx)
    return codegen!(cs, expr_idx, Expr(:if, cond, a, b))
end

function codegen_function!(::typeof(SymbolicUtils.ifelse_eager), cs::CodegenState{T}, expr::BasicSymbolic{T}, expr_idx::Integer) where {T}
    cond_idx, true_idx, false_idx = Graphs.outneighbors(cs.ir.dependency_graph, expr_idx)
    cond = cs(cs.ir[cond_idx])
    a, b = widened_branches(cs, true_idx, false_idx)
    return codegen!(cs, expr_idx, Expr(:call, SymbolicUtils.ifelse_eager, cond, a, b))
end

# `ifelse_branching` emits each branch body into its own codegen scope so it lands inside the
# corresponding `if`/`else` arm rather than being hoisted ahead of the conditional. Together
# with `cse_inside_expr(_, ::typeof(ifelse_branching)) = false`, this guarantees the untaken
# branch is never evaluated, even when CSE is enabled.
function codegen_function!(::typeof(ifelse_branching), cs::CodegenState{T}, expr::BasicSymbolic{T}, expr_idx::Integer) where {T}
    cond_idx, true_idx, false_idx = Graphs.outneighbors(cs.ir.dependency_graph, expr_idx)
    cond = cs(cs.ir[cond_idx])

    true_cs, true_bm = enter_scope(cs)
    true_val = true_cs(cs.ir[true_idx])
    true_block = exit_scope!(true_cs, true_bm)
    push!(true_block.args, true_val)

    false_cs, false_bm = enter_scope(cs)
    false_val = false_cs(cs.ir[false_idx])
    false_block = exit_scope!(false_cs, false_bm)
    push!(false_block.args, false_val)

    # Arm locals can be captured by closures and CSE names are reused after rollback.
    true_block = Expr(:let, Expr(:block), true_block)
    false_block = Expr(:let, Expr(:block), false_block)
    return codegen!(cs, expr_idx, Expr(:if, cond, true_block, false_block))
end

function codegen_function_no_nanmath!(@nospecialize(op), cs::CodegenState{T}, expr::BasicSymbolic{T}, expr_idx::Integer) where {T}
    result = Expr(:call)
    if !(op isa BasicSymbolic{T})
        push!(result.args, op)
    end
    # If the operation is symbolic, we'll push it as the function to call here.
    # If it isn't symbolic, we'll push it above and here we add the arguments.
    nbors = Graphs.outneighbors(cs.ir.dependency_graph, expr_idx)
    for nbor in nbors
        push!(result.args, cs(cs.ir[nbor]))
    end
    return codegen!(cs, expr_idx, result)
end

@inline function _ir_has_complex_symtype(cs::CodegenState{T}, expr::BasicSymbolic{T}, expr_idx::Integer) where {T}
    SymbolicUtils.safe_eltype(symtype(expr)) <: Complex && return true
    for nbor in Graphs.outneighbors(cs.ir.dependency_graph, expr_idx)
        SymbolicUtils.safe_eltype(symtype(cs.ir[nbor])) <: Complex && return true
    end
    return false
end

function codegen_function!(@nospecialize(op), cs::CodegenState{T}, expr::BasicSymbolic{T}, expr_idx::Integer) where {T}
    if op === sqrt && !is_array_shape(shape(expr))
        children = Graphs.outneighbors(cs.ir.dependency_graph, expr_idx)
        if length(children) == 1
            product_idx = only(children)
            product = cs.ir[product_idx]
            if SymbolicUtils._is_grouped_root_product(product) && get(cs.rewrites, product, nothing) === nothing
                nanmath = get(cs.rewrites, :nanmath, false)::Bool && !_has_complex_symtype(expr)
                root = nanmath ? NaNMath.sqrt : sqrt
                factors = _ir_product_root_factors(cs, product, product_idx)
                return codegen!(cs, expr_idx, Expr(:call, SymbolicUtils._evaluate_product_root, root, factors))
            end
        end
    end
    # A wrapper of `broadcast` (see `is_elementwise_call`) fuses like `broadcast` itself.
    if get(cs.rewrites, FUSE_BROADCASTS_KEY, false)::Bool && is_elementwise_call(op)::Bool &&
            fusable_parts(cs, expr_idx) !== nothing
        return codegen_fused_root!(cs, expr_idx)
    end
    # Compare against each function since `op in (...)` is dynamic dispatch.
    # Also avoid using `nameof(op)` for the same reason.
    if !get(cs.rewrites, :nanmath, false)::Bool
        return codegen_function_no_nanmath!(op, cs, expr, expr_idx)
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
        return codegen_function_no_nanmath!(op, cs, expr, expr_idx)
    end
    _ir_has_complex_symtype(cs, expr, expr_idx) &&
        return codegen_function_no_nanmath!(op, cs, expr, expr_idx)
    op = GlobalRef(NaNMath, name)
    return codegen_function_no_nanmath!(op, cs, expr, expr_idx)
end

function codegen_function!(::typeof(getindex), cs::CodegenState{T}, expr::BasicSymbolic{T}, expr_idx::Integer) where {T}
    args_idxs = Graphs.outneighbors(cs.ir.dependency_graph, expr_idx)
    if isequal(cs.ir[first(args_idxs)], SymbolicUtils.idxs_for_arrayop(T))
        offset = unwrap_const(cs.ir[args_idxs[2]])::Int
        return codegen_arrayop_indexer(offset)
    end
    result = Expr(:ref)
    for idx in args_idxs
        push!(result.args, cs(cs.ir[idx]))
    end
    return codegen!(cs, expr_idx, result)
end

function codegen_function!(@nospecialize(op::SymbolicUtils.Mapper), cs::CodegenState{T}, expr::BasicSymbolic{T}, expr_idx::Integer) where {T}
    result = Expr(:call, map)
    fn = op.f
    if fn isa BasicSymbolic{T}
        push!(result.args, cs(fn))
    else
        push!(result.args, fn)
    end
    args_idxs = Graphs.outneighbors(cs.ir.dependency_graph, expr_idx)
    for idx in args_idxs
        push!(result.args, cs(cs.ir[idx]))
    end
    return codegen!(cs, expr_idx, result)
end

function codegen_function!(@nospecialize(op::SymbolicUtils.Mapreducer), cs::CodegenState{T}, expr::BasicSymbolic{T}, expr_idx::Integer) where {T}
    result = Expr(:call, mapreduce)
    kws = Expr(:parameters)
    if !(op.dims isa Colon)
        dims = op.dims
        if dims isa BasicSymbolic{T}
            push!(kws.args, Expr(:kw, :dims, cs(dims)))
        else
            push!(kws.args, Expr(:kw, :dims, dims))
        end
    end
    if op.init !== nothing
        init = op.init
        if init isa BasicSymbolic{T}
            push!(kws.args, Expr(:kw, :init, cs(init)))
        else
            push!(kws.args, Expr(:kw, :init, init))
        end
    end
    if !isempty(kws.args)
        push!(result.args, kws)
    end
    fn = op.f
    if fn isa BasicSymbolic{T}
        push!(result.args, cs(fn))
    else
        push!(result.args, fn)
    end
    reducer = op.reduce
    if reducer isa BasicSymbolic{T}
        push!(result.args, cs(reducer))
    else
        push!(result.args, reducer)
    end
    args_idxs = Graphs.outneighbors(cs.ir.dependency_graph, expr_idx)
    for idx in args_idxs
        push!(result.args, cs(cs.ir[idx]))
    end
    return codegen!(cs, expr_idx, result)
end

function add_allocator!(cs::CodegenState, @nospecialize(alloc))
    old_allocator = get(cs.rewrites, ALLOCATOR_REWRITES_KEY, nothing)
    cs.rewrites[ALLOCATOR_REWRITES_KEY] = alloc
    return old_allocator
end

function reset_allocator!(cs::CodegenState, @nospecialize(old_alloc))
    if old_alloc === nothing
        delete!(cs.rewrites, ALLOCATOR_REWRITES_KEY)
    else
        cs.rewrites[ALLOCATOR_REWRITES_KEY] = old_alloc
    end
    return nothing
end

function codegen_ir!(cs::CodegenState{T}, idx::Integer) where {T}
    cached = cached_binding(cs, idx)
    if cached isa Symbol
        return cached
    end
    ir = cs.ir
    sym = ir[idx]
    if !SymbolicUtils.isconst(sym)
        new_expr = get(cs.rewrites, sym, nothing)
        if new_expr isa BasicSymbolic{T}
            new_idx = populate_ir!(ir, new_expr)
            return codegen_ir!(cs, new_idx)
        elseif new_expr isa Expr
            return codegen!(cs, idx, new_expr)
        elseif new_expr isa Symbol
            return codegen!(cs, idx, new_expr)
        elseif new_expr !== nothing
            _unreachable()
        end
    end

    return @match sym begin
        BSImpl.Const(; val) => if val isa CodegenPrimitive
            return cs(val)
        else
            return codegen!(cs, idx, val)
        end
        BSImpl.Sym(; name) => return codegen!(cs, idx, name)
        BSImpl.ArrayOp(; term) => if term isa BasicSymbolic{T}
            # NOTE: This used to call `populate_ir!(ir, term)` and
            # then `codegen_ir!` on that. However, if the IR is non-canonical
            # this leads to incorrect results since `term` is incorrect
            # and we should use the graph at this node (which reflects what
            # `term` should be). `codegen_function!` overcomes this by doing
            # the "normal" thing with the correct operation.
            return codegen_function!(operation(term), cs, sym, idx)
        else
            return codegen_function!(ArrayOp{T}, cs, sym, idx)
        end
        BSImpl.ArrayMaker() => return codegen_function!(ArrayMaker{T}, cs, sym, idx)
        BSImpl.Term(; f) => begin
            if f === (^)
                return codegen_function!(^, cs, sym, idx)
            elseif f === ifelse
                return codegen_function!(ifelse, cs, sym, idx)
            elseif f === getindex
                return codegen_function!(getindex, cs, sym, idx)
            elseif f === with_allocator
                args_idxs = Graphs.outneighbors(ir.dependency_graph, idx)
                new_allocator = ir[first(args_idxs)]
                old_allocator = add_allocator!(cs, new_allocator)
                result = cs(ir[args_idxs[2]])
                reset_allocator!(cs, old_allocator)
                return result
            else
                return codegen_function!(f, cs, sym, idx)::Symbol
            end
        end
        BSImpl.Div() => begin
            num_idx, den_idx = Graphs.outneighbors(ir.dependency_graph, idx)
            return codegen!(cs, idx, Expr(:call, /, cs(ir[num_idx]), cs(ir[den_idx])))
        end
        BSImpl.AddMul(; variant) => if variant === AddMulVariant.ADD
            return codegen_function!((+), cs, sym, idx)
        else
            return codegen_function!((*), cs, sym, idx)
        end
    end
end

function (cs::CodegenState)(arr::AbstractArray)
    uarr = unwrap(arr)
    if uarr !== arr
        return cs(uarr)
    end
    return cs(MakeArray(arr, typeof(arr)))
end

function (cs::CodegenState)(arr::Union{SparseVector, SparseMatrixCSC})
    return cs(MakeSparseArray(arr))
end

function (cs::CodegenState)(@nospecialize(thing))
    uthing = unwrap(thing)
    if uthing !== thing
        return cs(uthing)
    end
    return declare!(cs, get_misc_identifier(cs), thing)
end

function (cs::CodegenState)(expr::BasicSymbolic{T})::Symbol where {T}
    idx = populate_ir!(cs.ir, expr)
    return codegen_ir!(cs, idx)
end

function (cs::CodegenState)(expr::Assignment)
    lhs = manual_dispatch_toexpr(expr.lhs, NameState(cs.rewrites))
    # Previously this only generated a block if `Meta.isexpr(lhs, :call)` for inline
    # function declarations. This was changed when CSE variables were made to declare
    # as `local`, since `let` block's don't allow `local` for assignments in the header.
    scs, bm = enter_scope(cs)
    scs(expr.rhs)
    rhs = exit_scope!(scs, bm)

    return declare!(cs, lhs, rhs)
end

const ARGNAME_PREFIX = Vector{UInt8}("__argₛᵧₘ")

function add_arg_to_rewrites!(rewrites::Dict{Any, Any}, lhs::BasicSymbolic{T}) where {T}
    return rewrites[lhs] = if get(rewrites, :readable_variables, false)::Bool
        Symbol(string(lhs)::String)
    else
        get_numbered_symbol_with_prefix(ARGNAME_PREFIX, hash(lhs))
    end
end

function (cs::CodegenState{T})(l::Let) where {T}
    if all(x -> x isa Assignment && !(x.lhs isa DestructuredArgs), l.pairs)
        dargs = Vector{Assignment}(l.pairs)
    else
        dargs = Assignment[]
        for x in l.pairs
            handle_let_pair!(dargs, x, cs)
        end
    end

    if l.let_block
        scs, bm = enter_scope(cs)
        for asg in dargs
            lhs = asg.lhs
            if lhs isa BasicSymbolic{T} && iscall(lhs)
                add_arg_to_rewrites!(scs.rewrites, lhs)
            end
            scs(asg)
        end
        bindings = exit_scope!(scs, bm)

        scs, bm = enter_scope(cs)
        scs(l.body)
        body = exit_scope!(scs, bm)
        result = Expr(:let, bindings, body)
        return declare!(cs, get_misc_identifier(cs), result)
    end
    isempty(dargs) && return cs(l.body)

    for asg in dargs
        lhs = asg.lhs
        if lhs isa BasicSymbolic{T} && iscall(lhs)
            add_arg_to_rewrites!(cs.rewrites, lhs)
        end
        cs(asg)
    end

    return cs(l.body)
end

function (cs::CodegenState{T})(fn::Func) where {T}
    dargs = Union{Assignment, DestructuredArgs}[]
    for arg in fn.args
        if arg isa BasicSymbolic{T}
            add_arg_to_rewrites!(cs.rewrites, arg)
        elseif arg isa Assignment
            lhs = arg.lhs
            if lhs isa BasicSymbolic{T}
                add_arg_to_rewrites!(cs.rewrites, lhs)
            end
        elseif arg isa DestructuredArgs
            push!(dargs, arg)
        end
    end
    for kw in fn.kwargs
        lhs = kw.lhs
        if lhs isa BasicSymbolic{T}
            # Does not use `add_arg_to_rewrites!` because kwarg names matter
            cs.rewrites[lhs] = Symbol(string(lhs)::String)
        end
    end

    scs, bm = enter_scope(cs)
    scs(Let(dargs, fn.body, false))
    body = exit_scope!(scs, bm)

    fn_args = Expr(:tuple)
    if !isempty(fn.kwargs)
        fn_kws = Expr(:parameters)
        for asg in fn.kwargs
            lhs = manual_dispatch_toexpr(asg.lhs, NameState(cs.rewrites))
            asg_cs, bm = enter_scope(cs)
            asg_cs(asg.rhs)
            rhs = exit_scope!(asg_cs, bm)
            push!(fn_kws.args, Expr(:kw, lhs, rhs))
        end
        push!(fn_args.args, fn_kws)
    end

    for arg in fn.args
        if arg isa BasicSymbolic{T}
            push!(fn_args.args, cs.rewrites[arg]::Symbol)
        elseif arg isa Assignment
            asg_cs, bm = enter_scope(cs)
            asg_cs(arg.rhs)
            rhs = exit_scope!(asg_cs, bm)
            lhs = manual_dispatch_toexpr(arg.lhs, NameState(cs.rewrites))
            push!(fn_args.args, Expr(:(=), lhs, rhs))
        elseif arg isa DestructuredArgs
            name = arg.name
            if name isa BasicSymbolic{T}
                push!(fn_args.args, manual_dispatch_toexpr(name, NameState(cs.rewrites)))
            else
                push!(fn_args.args, name::Symbol)
            end
        else
            push!(fn_args.args, manual_dispatch_toexpr(arg, NameState(cs.rewrites)))
        end
    end

    fn_body = Expr(:block)
    append!(fn_body.args, fn.pre)
    push!(fn_body.args, body)
    return declare!(cs, get_misc_identifier(cs), Expr(:function, fn_args, fn_body))
end

"""
Key in `CodegenState.rewrites` that controls whether numeric constants among the
single-element regions of an `ArrayMaker` are written from tables instead of like the
other values (default `true`). See `emit_scalar_writes!`.

The constants are written before the other values. Distinct indices of the output must
refer to distinct storage locations: if indices share storage, as in a view with a repeated
index, which value is left there is unspecified.
"""
const SCALAR_WRITE_TABLES_KEY = :scalar_write_tables

# A numeric constant that is the value of a single-element region of an `ArrayMaker`. The
# integers `1` and `-1` stand for `one` of the element type and its negation there.
struct ScalarConstant
    value::Number
end

# Whether constants may be taken out of the sight of a hook on the left-hand sides.
function scalar_write_tables(cs::CodegenState)
    return get(cs.rewrites, SCALAR_WRITE_TABLES_KEY, true)::Bool &&
        get(cs.rewrites, LHS_HOOK_KEY, nothing) === nothing
end

"""
Key in `CodegenState.rewrites` that makes the single-element regions of an `ArrayMaker` be
written as soon as there are enough of them for a call of `batched_setindex!`, instead of
after all of them were evaluated (default `false`).

Evaluating everything first keeps every value alive until the end of the function. With
thousands of values, each of them needs a place on the stack, which takes the compiler time
that grows faster than their number, and makes the generated code store and reload them.
Writing them as they come avoids both. It changes what the generated function does in
these ways, which is why it has to be asked for:

- **The output must not alias anything the values are computed from.** An element
  evaluated after a write would read what was written.
- A value that a later region replaces may have been written already. It is then
  converted to the element type and written, where it would otherwise have been dropped.
- As without this option, distinct indices of the output must refer to distinct storage
  locations. If indices share storage, as in a view with a repeated index, which value is
  left there is unspecified, and differs from what it is without this option.
"""
const EAGER_SCALAR_WRITES_KEY = :eager_scalar_writes

eager_scalar_writes(cs::CodegenState) = get(cs.rewrites, EAGER_SCALAR_WRITES_KEY, false)::Bool

"""
Fewest numeric constants among the scalar writes of `emit_scalar_writes!` for them to be
written from tables.
"""
const SCALAR_WRITE_TABLES_MIN = 16

"""
A numeric constant has to repeat at least this often among the scalar writes of
`emit_scalar_writes!` to be written to a list of indices instead of from a table of
values.
"""
const SCALAR_WRITE_REPEAT_MIN = 8

"""
    set_constants!(buffer, values, idxs)

Write `values[i]`, converted to the element type of `buffer`, to index `idxs[i]` of it.
"""
@noinline function set_constants!(buffer::AbstractArray{T, D}, values::Vector, idxs::Vector{CartesianIndex{D}}) where {T, D}
    @inbounds for i in eachindex(values, idxs)
        buffer[idxs[i]] = convert(T, values[i])
    end
    return nothing
end

"""
    fill_constant_at!(buffer, value, idxs)

Write `value`, converted to the element type of `buffer`, to the indices `idxs` of it. It
is converted for every index, so that the elements of an array of mutable numbers stay
distinct objects.
"""
@noinline function fill_constant_at!(buffer::AbstractArray{T, D}, value, idxs::Vector{CartesianIndex{D}}) where {T, D}
    @inbounds for idx in idxs
        buffer[idx] = convert(T, value)
    end
    return nothing
end

"""
    emit_scalar_writes!(cs, dest, idxs, values, isconst, eltype_expr; inline_last = true)

Generate the code that writes `values[k]`, converted to the element type of the array
`dest`, to index `idxs[k]` of it, for every `k`. `eltype_expr` is the name of a variable
holding that element type. This is the one place that decides how the scalar writes of
the single-element regions of an `ArrayMaker` and of `array_literal` are generated.

A value for which `isconst` holds is a constant, which the caller allows to be written
before the other values and together with the constants identical to it. It is either

- an expression, which is evaluated once and written to all the indices it is given for,
  or
- a number. If there are at least `SCALAR_WRITE_TABLES_MIN` of them, they and their
  indices are arrays interpolated into the generated code, so that they cost no statement
  each: a number repeating at least `SCALAR_WRITE_REPEAT_MIN` times with the list of its
  indices, the others in one table of values per type. Otherwise they are written like
  the other values.

Only identical (`===`) constants count as a repeat, so every index is written with the
very value given for it: equal numbers of different types, `NaN`s with different payloads
and distinct mutable numbers such as `BigFloat`s stay apart.

Any other value is the code of an expression that was already generated. Those are
written in the order given, `BATCHED_SETINDEX_BATCH_SIZE` at a time.

`inline_last` is whether the last call of `batched_setindex!` is inlined. One such call
per function is needed, see the comment where it is done. A caller that writes the scalars
of one function in several steps asks for it once. Returns whether a call was inlined.
"""
function emit_scalar_writes!(
        cs::CodegenState, dest::Symbol, idxs::Vector{CartesianIndex{D}}, values::Vector{Any},
        isconst::AbstractVector{Bool}, eltype_expr::Symbol; inline_last::Bool = true
    ) where {D}
    inlined = false
    numbers = count(k -> isconst[k] && !(values[k] isa Expr), eachindex(values)) >= SCALAR_WRITE_TABLES_MIN
    tabled = Bool[isconst[k] && (numbers || values[k] isa Expr) for k in eachindex(values)]
    any(tabled) && emit_constant_writes!(cs, dest, idxs[tabled], values[tabled], eltype_expr)
    batches = collect(Iterators.partition(findall(!, tabled), BATCHED_SETINDEX_BATCH_SIZE))
    for (b, ks) in enumerate(batches)
        idxs_expr = Expr(:tuple)
        call = Expr(:call, batched_setindex!, dest, idxs_expr)
        for k in ks
            push!(idxs_expr.args, idxs[k])
            push!(call.args, Expr(:call, convert, eltype_expr, values[k]))
        end
        if inline_last && b == length(batches)
            inlined = true
            # The last call is inlined on purpose. If every statement of a function is
            # free of effects other than calls that write to an argument, as it is for
            # one that only computes the values, Julia runs its escape analysis on the
            # function, which takes time quadratic in the number of values read from one
            # array (JuliaLang/julia#65304). An inlined store is an effect.
            call = Expr(:macrocall, GlobalRef(Base, Symbol("@inline")), LineNumberNode(0), call)
        end
        declare!(cs, :_, call)
    end
    return inlined
end

# The writes of the constants `values` to `idxs`, see `emit_scalar_writes!`.
function emit_constant_writes!(
        cs::CodegenState, dest::Symbol, idxs::Vector{CartesianIndex{D}}, values::Vector{Any},
        eltype_expr::Symbol
    ) where {D}
    by_value = IdDict{Any, Vector{CartesianIndex{D}}}()
    order = Any[]
    for (idx, val) in zip(idxs, values)
        vidxs = get!(by_value, val) do
            push!(order, val)
            CartesianIndex{D}[]
        end
        push!(vidxs, idx)
    end
    tables = Dict{DataType, Tuple{Vector{Any}, Vector{CartesianIndex{D}}}}()
    table_types = DataType[]
    for val in order
        vidxs = by_value[val]
        if val isa Expr
            # Directly interpolating an array into an expression avoids the allocation.
            declare!(cs, :_, Expr(:call, fill_value_at!, dest, val, vidxs))
        elseif length(vidxs) >= SCALAR_WRITE_REPEAT_MIN
            declare!(cs, :_, Expr(:call, fill_constant_at!, dest, val, vidxs))
        else
            VT = typeof(val)
            vals, tidxs = get!(tables, VT) do
                push!(table_types, VT)
                (Any[], CartesianIndex{D}[])
            end
            append!(vals, Iterators.repeated(val, length(vidxs)))
            append!(tidxs, vidxs)
        end
    end
    for VT in table_types
        vals, tidxs = tables[VT]
        declare!(cs, :_, Expr(:call, set_constants!, dest, Vector{VT}(vals), tidxs))
    end
    return nothing
end

# Amortize a non-inlined call and two literal tables over at least eight stores.
const SETARRAY_MIN_RUN = 8

# The numbers that `SetArray` writes from tables: `unwrap` is known to leave them alone, and
# storing one of them from a table is the same as storing it from a literal.
const SetArrayMachineInt = Union{
    Int8, Int16, Int32, Int64, Int128, UInt8, UInt16, UInt32, UInt64, UInt128,
}
const SetArrayMachineFloat = Union{Float16, Float32, Float64}
const SetArrayLiteral = Union{
    Bool, SetArrayMachineInt, SetArrayMachineFloat, BigInt, BigFloat,
    Rational{<:Union{SetArrayMachineInt, BigInt}},
    Complex{<:Union{SetArrayMachineInt, SetArrayMachineFloat}},
}
const SetArrayIndex = Union{SetArrayMachineInt, CartesianIndex}

"""
    setarray_constant_run!(arr, indices, values, Val(inbounds))

Do `arr[indices[k]] = values[k]` for every `k`, in order. The stores of a run of constants
in a `SetArray` are one call of this instead of one statement each.
"""
@noinline function setarray_constant_run!(arr, indices, values::AbstractVector, ::Val{inbounds}) where {inbounds}
    for (idx, value) in zip(indices, values)
        if inbounds
            @inbounds arr[idx] = value
        else
            arr[idx] = value
        end
    end
    return nothing
end

"""
    setarray_constant_fill!(arr, indices, value, Val(inbounds))

Do `arr[idx] = value` for every `idx` of `indices`, in order.
"""
@noinline function setarray_constant_fill!(arr, indices, value, ::Val{inbounds}) where {inbounds}
    for idx in indices
        if inbounds
            @inbounds arr[idx] = value
        else
            arr[idx] = value
        end
    end
    return nothing
end

# The literal that `x`, an index or a value of a `SetArray`, stands for, or `nothing`.
setarray_literal(::Type{T}, x) where {T} = x isa Union{SetArrayLiteral, SetArrayIndex} ? x : nothing
function setarray_literal(::Type{T}, x::BasicSymbolic{T}) where {T}
    value = unwrap_const(x)
    return value isa SetArrayLiteral ? value : nothing
end

function (cs::CodegenState{T})(ex::SetArray) where {T}
    arr = cs(ex.arr)::Symbol
    # Not `collect`: the elements only have to be iterable.
    entries = Any[]
    for entry in enumerate(ex.elems)
        push!(entries, entry)
    end
    n = length(entries)
    # The literal index and value of every store that has both.
    indices = Vector{Any}(nothing, n)
    values = Vector{Any}(nothing, n)
    # A hook on the left-hand sides has to be given every store.
    if get(cs.rewrites, LHS_HOOK_KEY, nothing) === nothing
        for (k, (i, elem)) in enumerate(entries)
            index = elem isa AtIndex ? setarray_literal(T, elem.i) : i
            value = setarray_literal(T, elem isa AtIndex ? elem.elem : elem)
            if index isa SetArrayIndex && value isa SetArrayLiteral
                indices[k], values[k] = index, value
            end
        end
    end
    # A run: consecutive stores of literals, with values of one type and indices of one type,
    # so that the tables are concrete. `run_stop[k]` is the last store of the run that
    # starts at `k`, and `in_run` marks all of its stores.
    run_stop = zeros(Int, n)
    in_run = falses(n)
    k = 1
    while k <= n
        stop = k
        if values[k] !== nothing
            while stop < n && values[stop + 1] !== nothing &&
                    typeof(values[stop + 1]) === typeof(values[k]) &&
                    typeof(indices[stop + 1]) === typeof(indices[k])
                stop += 1
            end
        end
        if stop - k + 1 >= SETARRAY_MIN_RUN
            run_stop[k] = stop
            in_run[k:stop] .= true
        end
        k = stop + 1
    end

    # Every index and value is lowered in order, before the first store. What a store of a
    # run would lower to is not used, but the names of everything else have to be what they
    # would be without the runs, and a symbolic constant has to end up in the `IRStructure`:
    # a literal that would only be bound to a name of its own takes the name, and a
    # symbolic constant is lowered.
    skip(x) = x isa BasicSymbolic{T} ? cs(x) : get_misc_identifier(cs)
    lhss = Vector{Any}(undef, n)
    rhss = Vector{Symbol}(undef, n)
    for (k, (i, elem)) in enumerate(entries)
        if in_run[k]
            elem isa AtIndex && skip(elem.i)
            skip(elem isa AtIndex ? elem.elem : elem)
        elseif elem isa AtIndex
            lhss[k] = cs(elem.i)
            rhss[k] = cs(elem.elem)
        else
            lhss[k] = i
            rhss[k] = cs(elem)
        end
    end

    scs, bm = enter_scope(cs)
    k = 1
    while k <= n
        if in_run[k]
            stop = run_stop[k]
            idxs = typeof(indices[k])[indices[j] for j in k:stop]
            if idxs isa Vector{Int} && idxs[1] < idxs[end] && all(j -> idxs[j] == idxs[1] + j - 1, eachindex(idxs))
                idxs = idxs[1]:idxs[end]
            end
            if all(j -> values[j] === values[k], k:stop)
                call = Expr(:call, setarray_constant_fill!, arr, idxs, values[k], Val(ex.inbounds))
            else
                vals = typeof(values[k])[values[j] for j in k:stop]
                call = Expr(:call, setarray_constant_run!, arr, idxs, vals, Val(ex.inbounds))
            end
            declare!(scs, :_, call)
            k = stop + 1
        else
            declare!(scs, Expr(:ref, arr, lhss[k]), rhss[k])
            k += 1
        end
    end
    declare!(scs, get_misc_identifier(cs), ex.return_arr ? arr : nothing)
    body = exit_scope!(scs, bm)
    if ex.inbounds
        body = Expr(:macrocall, nameof(var"@inbounds"), LineNumberNode(0), body)
    end
    return declare!(cs, get_misc_identifier(cs), body)
end

function (cs::CodegenState)(ex::MakeArray)
    _similarto = ex.similarto
    if _similarto isa Type
        similarto = cs(_similarto)
    else
        similarto = declare!(cs, get_misc_identifier(cs), Expr(:call, typeof, cs(_similarto)))
    end
    ndim = ndims(ex.elems)::Int
    elT = ex.output_eltype
    result = Expr(
        :call, create_array, similarto, elT, Expr(:call, Expr(:curly, Val, ndim)),
        Expr(:call, Expr(:curly, Val, size(ex.elems)))
    )
    for x in ex.elems
        push!(result.args, cs(x))
    end
    return declare!(cs, get_misc_identifier(cs), result)
end

function (cs::CodegenState{T})(a::MakeSparseArray{<:SparseMatrixCSC}) where {T}
    I, J, V = findnz(a.array)
    m, n = size(a.array)
    result = Expr(:call, sparse, I, J, cs(Const{T}(V)), m, n)
    return declare!(cs, get_misc_identifier(cs), result)
end

function (cs::CodegenState{T})(a::MakeSparseArray{<:SparseVector}) where {T}
    I, V = findnz(a.array)
    n = length(a.array)
    result = Expr(:call, SparseVector, n, I, cs(Const{T}(V)))
    return declare!(cs, get_misc_identifier(cs), result)
end

function (cs::CodegenState)(a::MakeTuple)
    result = Expr(:tuple)
    for ex in a.elems
        push!(result.args, cs(ex))
    end
    return declare!(cs, get_misc_identifier(cs), result)
end

function (cs::CodegenState)(ex::LiteralExpr)
    return declare!(cs, get_misc_identifier(cs), recurse_expr(ex.ex, NameState(cs.rewrites)))
end

function (cs::CodegenState)(f::ForLoop)
    st = NameState(cs.rewrites)
    result = Expr(
        :for, Expr(
            :(=), manual_dispatch_toexpr(f.itervar, st), manual_dispatch_toexpr(f.range, st)
        )
    )
    scs, bm = enter_scope(cs)
    scs(f.body)
    body = exit_scope!(scs, bm)
    push!(result.args, body)
    return declare!(cs, get_misc_identifier(cs), result)
end

function codegen_function!(::Type{Let}, cs::CodegenState{T}, expr::BasicSymbolic{T}, expr_idx::Integer) where {T}
    nbors = Graphs.outneighbors(cs.ir.dependency_graph, expr_idx)
    n = length(nbors)
    body_idx = nbors[n]

    # Codegen each symAssignment as a side effect in order
    for i in 1:(n - 1)
        cs(cs.ir[nbors[i]])
    end

    return codegen!(cs, expr_idx, cs(cs.ir[body_idx]))
end

function codegen_function!(::Type{Assignment}, cs::CodegenState{T}, expr::BasicSymbolic{T}, expr_idx::Integer) where {T}
    nbors = Graphs.outneighbors(cs.ir.dependency_graph, expr_idx)
    lhs_expr = cs.ir[nbors[1]]
    rhs = cs.ir[nbors[2]]

    # Generate the RHS before the LHS in its own scope. If the RHS involves the LHS
    # (e.g. `x ← x + y`) The `x` on the RHS will not generate correctly without this.
    # The scope allows `x + y` to refer to the symbol `x`, and then for the assignment
    # to redefine `x` as the rewrite created below.
    scoped_cs, bm = enter_scope(cs)
    scoped_cs(rhs)
    rhs_result = exit_scope!(scoped_cs, bm)
    # This is intentionally different from normal assignment codegen. That has to be
    # backward compatible, but this comes from `symAssignment` and doesn't. The old
    # version turns `Assignment(x(t), rhs)` into `x(t) = rhs` which is an inline
    # function. `symAssignment` turns it into `var"x(t)" = rhs`, and to declare
    # a function the user can use `symFunc`.
    lhs = add_arg_to_rewrites!(cs.rewrites, lhs_expr)
    return codegen!(cs, expr_idx, Expr(:(=), lhs, rhs_result))
end

function codegen_function!(::Type{Func}, cs::CodegenState{T}, expr::BasicSymbolic{T}, expr_idx::Integer) where {T}
    nbors = Graphs.outneighbors(cs.ir.dependency_graph, expr_idx)
    args_term_idx = nbors[1]
    body_idx = nbors[2]

    args_nbors = Graphs.outneighbors(cs.ir.dependency_graph, args_term_idx)
    n_args = length(args_nbors)
    body = cs.ir[body_idx]

    # We actually want to use a whole now `CodegenState` here. The arguments to this function
    # can be variables already present in the outer code. An expression already generated in `cs`
    # involving these arguments would then point to the outer code instead of something
    # dependent on the argument of this inner closure.
    #
    # Since we're copying the current `rewrites`, arguments passed to the outer function
    # will be available to the closure.
    new_rewrites = copy(cs.rewrites)

    # (name, elems): array param + the element variables to bind inside the body
    dargs_info = Tuple{BasicSymbolic{T}, Vector{BasicSymbolic{T}}}[]

    for i in 1:n_args
        arg = cs.ir[args_nbors[i]]
        @match arg begin
            BSImpl.Sym() => begin
                add_arg_to_rewrites!(new_rewrites, arg)
            end
            BSImpl.Term(; f) && if f === DestructuredArgs end => begin
                da_nbors = Graphs.outneighbors(cs.ir.dependency_graph, args_nbors[i])
                name = cs.ir[da_nbors[1]]
                elems = BasicSymbolic{T}[cs.ir[da_nbors[j]] for j in 2:length(da_nbors)]
                add_arg_to_rewrites!(new_rewrites, name)
                push!(dargs_info, (name, elems))
            end
            _ => nothing
        end
    end

    fn_body_block = let block = Expr(:block), expr = block, inner_cs = CodegenState(
            expr, block, cs.ir, new_rewrites
        )
        # Emit destructuring bindings — elem_i = array_param[i] — before the body
        for (name, elems) in dargs_info
            name_sym = inner_cs.rewrites[name]::Symbol
            for (i, elem) in enumerate(elems)
                elem_name = manual_dispatch_toexpr(elem, NameState(inner_cs.rewrites))
                declare!(inner_cs, elem_name, Expr(:ref, name_sym, i))
            end
        end

        inner_cs(body)
        inner_cs.expr
    end

    fn_args = Expr(:tuple)
    for i in 1:n_args
        arg = cs.ir[args_nbors[i]]
        @match arg begin
            BSImpl.Sym() => push!(fn_args.args, new_rewrites[arg]::Symbol)
            BSImpl.Term(; f) && if f === DestructuredArgs end => begin
                da_nbors = Graphs.outneighbors(cs.ir.dependency_graph, args_nbors[i])
                name = cs.ir[da_nbors[1]]
                push!(fn_args.args, new_rewrites[name]::Symbol)
            end
            _ => push!(fn_args.args, manual_dispatch_toexpr(arg, NameState(cs.rewrites)))
        end
    end

    result = codegen!(cs, expr_idx, Expr(:function, fn_args, Expr(:block, fn_body_block)))

    return result
end
