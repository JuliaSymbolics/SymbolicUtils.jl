"""
    $TYPEDSIGNATURES

Extract the operation (function) from a symbolic function call expression.
Only valid for expressions where `iscall(expr)` returns `true`.

Returns the function/operator that is being applied in the expression. For basic
arithmetic, this returns the operator function (+, -, *, /, ^). For function calls
like `sin(x)`, this returns the function `sin`.

# Examples
```julia
using SymbolicUtils
@variables x y

# Arithmetic operations
expr1 = x + y
operation(expr1)    # returns +

expr2 = x * y
operation(expr2)    # returns *

# Function calls
expr3 = sin(x)
operation(expr3)    # returns sin

# Nested expressions
expr4 = sin(x + y)
operation(expr4)    # returns sin
operation(arguments(expr4)[1])  # returns +
```

See also: [`TermInterface.iscall`](@ref), [`arguments`](@ref)
"""
@inline function TermInterface.operation(x::BSImpl.Type{T}) where {T}
    @nospecialize x
    return @match x begin
        BSImpl.Const(_) => throw(ArgumentError("`Const` does not have an operation."))
        BSImpl.Sym(_) => throw(ArgumentError("`Sym` does not have an operation."))
        BSImpl.Term(; f) => f
        BSImpl.AddMul(; variant) => @match variant begin
            AddMulVariant.ADD => (+)
            AddMulVariant.MUL => (*)
        end
        BSImpl.Div(_) => (/)
        BSImpl.ArrayOp(; term) => begin
            if term === nothing
                ArrayOp{T}
            elseif term isa BasicSymbolic{T}
                operation(term)
            end
        end
        BSImpl.ArrayMaker() => ArrayMaker{T}
    end
end

"""
    sorted_arguments(x::BasicSymbolic)

Get the arguments of a symbolic expression in canonical sorted order.

For commutative operations like addition and multiplication, the arguments
are sorted according to a canonical ordering. This ensures that equivalent
expressions have the same representation.

# Arguments
- `x::BasicSymbolic`: The symbolic expression

# Returns
A vector of the arguments in sorted order. For non-commutative operations,
returns the arguments in their original order.

# Examples
```julia
julia> @syms x y z
(x, y, z)

julia> expr = x + z + y
x + y + z

julia> sorted_arguments(expr)
3-element Vector{Any}:
 x
 y
 z
```
"""
function TermInterface.sorted_arguments(x::BasicSymbolic{T})::ROArgsT{T} where {T}
    if T === SymReal
        return _sorted_args1(x)
    elseif T === SafeReal
        return _sorted_args2(x)
    elseif T === TreeReal
        return _sorted_args3(x)
    end
    return _unreachable()
end

@cache function _sorted_args1(x::BasicSymbolic{SymReal})::ROArgsT{SymReal}
    __sorted_args(x)
end
@cache function _sorted_args2(x::BasicSymbolic{SafeReal})::ROArgsT{SafeReal}
    __sorted_args(x)
end
@cache function _sorted_args3(x::BasicSymbolic{TreeReal})::ROArgsT{TreeReal}
    __sorted_args(x)
end
function __sorted_args(x::BasicSymbolic{T})::ROArgsT{T} where {T}
    return @match x begin
        BSImpl.AddMul(; variant) => begin
            args = copy(parent(arguments(x)))
            @match variant begin
                AddMulVariant.ADD => begin
                    @union_split_smallvec args begin
                        sort!(args; lt = <ₑ)
                    end
                    return ROArgsT{T}(ArgsT{T}(args))
                end
                AddMulVariant.MUL => begin
                    degrees = SmallV{RODegreesT}()
                    sizehint!(degrees, length(args))
                    @union_split_smallvec args begin
                        for arg in args
                            push!(degrees, get_degrees(arg))
                        end
                    end
                    idxs = @union_split_smallvec degrees begin
                        sortperm(degrees)
                    end
                    return ROArgsT{T}(ArgsT{T}(args[idxs]))
                end
            end
        end
        _ => return arguments(x)
    end
end

struct _StructuralKey{F}
    atom_key::F
    memo::IdDict{BasicSymbolic, Tuple}
end

"""
    sorted_arguments(x::BasicSymbolic, atom_key)

Order the operands of a commutative sum or product by degree. Break ties by
comparing the operations and arguments recursively. Symbols compare by name.
A nested commutative sum or product has the same key for every permutation of
its arguments. Other calls retain their argument order.

For literals and non-symbolic operations, `atom_key(value, key_of)` supplies
the comparison key. A callback can use `key_of(field)` to include a field in
its key. This uses the same ordering and per-sort cache as an ordinary
argument. Use `key_of` only during the sort and recurse only into components
of the value. A callback for a literal can ignore its second argument.

Keys returned by `atom_key` must be mutually orderable by `isless`. Use
stable, distinct keys for atoms whose relative order matters. Operands with equal
structural keys retain their input order.

Keys are computed only to break ties and are cached for this call, so the
callback can use context such as the names assigned by a code generator.
"""
function TermInterface.sorted_arguments(x::BasicSymbolic{T}, atom_key::F)::ROArgsT{T} where {T, F}
    args = arguments(x)
    if !isaddmul(x)
        return args
    end
    degree_lt = isadd(x) ? monomial_lt : isless
    key_of = Ref{_StructuralKey{F}}()
    function before(a, b)
        da, db = get_degrees(a), get_degrees(b)
        if degree_lt(da, db)
            return true
        elseif degree_lt(db, da)
            return false
        elseif length(da) != length(db)
            # monomial_lt treats a proper prefix as a tie at equal total degree.
            return length(da) < length(db)
        end
        if !isassigned(key_of)
            key_of[] = _StructuralKey(atom_key, IdDict{BasicSymbolic, Tuple}())
        end
        key = key_of[]
        return isless(key(a), key(b))
    end
    return ROArgsT{T}(sort!(copy(parent(args)); lt = before))
end

(key_of::_StructuralKey)(x) = (:atom, key_of.atom_key(x, key_of))

function (key_of::_StructuralKey)(x::BasicSymbolic)
    if isconst(x)
        return key_of(unwrap_const(x))
    elseif !iscall(x)
        return (:symbol, getname(x))
    end
    return get!(key_of.memo, x) do
        children = Tuple[key_of(a) for a in arguments(x)]
        if isaddmul(x)
            sort!(children)
        end
        return (:term, key_of(operation(x)), children)
    end
end

@inline function _get_cached_arguments(cache::ArgsCacheT{T}) where {T}
    return @atomic :acquire cache.value
end

@inline function _publish_cached_arguments!(cache::ArgsCacheT{T}, candidate::ArgsT{T}) where {T}
    result = @atomicreplace :acquire_release :acquire cache.value nothing => candidate
    return result.success ? candidate : result.old::ArgsT{T}
end

"""
    arguments(expr)

Extract the arguments from a symbolic function call expression.
Only valid for expressions where `iscall(expr)` returns `true`.

Returns a collection (typically a vector) containing the arguments passed to the operation.
For binary operations like `+` or `*`, this returns a collection of all operands.
For function calls, this returns the function arguments.

# Examples
```julia
using SymbolicUtils
@variables x y z

# Binary arithmetic operations
expr1 = x + y
arguments(expr1)    # returns collection containing x and y

expr2 = x * y * z
arguments(expr2)    # returns collection containing x, y, and z

# Function calls
expr3 = sin(x)
arguments(expr3)    # returns collection containing x

# Nested expressions
expr4 = sin(x + y)
arguments(expr4)             # returns collection containing (x + y)
arguments(arguments(expr4)[1])  # returns collection containing x and y
```

See also: [`iscall`](@ref), [`operation`](@ref)
"""
function TermInterface.arguments(x::BSImpl.Type{T})::ROArgsT{T} where {T}
    return @match x begin
        BSImpl.Const(_) => throw(ArgumentError("`Const` does not have arguments."))
        BSImpl.Sym(_) => throw(ArgumentError("`Sym` does not have arguments."))
        BSImpl.Term(; args) => ROArgsT{T}(args)
        BSImpl.AddMul(; coeff, dict, variant, args, shape, type) => begin
            cached = _get_cached_arguments(args)
            cached === nothing || return ROArgsT{T}(cached)

            newargs = ArgsT{T}()
            @match variant begin
                AddMulVariant.ADD => begin
                    if !iszero(coeff)
                        push!(newargs, Const{T}(coeff))
                    end
                    for (k, v) in dict
                        newterm = @match k begin
                            BSImpl.AddMul(; dict = d2, variant = v2, type, shape, metadata) && if v2 == AddMulVariant.MUL end => begin
                                Mul{T}(v, d2; shape, type, metadata)
                            end
                            _ => Mul{T}(v, ACDict{T}(k => 1); shape, type)
                        end
                        push!(newargs, newterm)
                    end
                end
                AddMulVariant.MUL => begin
                    if !_isone(coeff)
                        push!(newargs, Const{T}(coeff))
                    end
                    for (k, v) in dict
                        push!(newargs, k^v)
                    end
                end
            end
            return ROArgsT{T}(_publish_cached_arguments!(args, newargs))
        end
        BSImpl.Div(num, den) => ROArgsT{T}(ArgsT{T}((num, den)))
        BSImpl.ArrayOp(; output_idx, expr, reduce, term, ranges, shape, type, args) => begin
            if term === nothing
                cached = _get_cached_arguments(args)
                cached === nothing || return ROArgsT{T}(cached)

                newargs = ArgsT{T}()
                push!(newargs, Const{T}(output_idx))
                push!(newargs, Const{T}(expr))
                push!(newargs, Const{T}(reduce))
                push!(newargs, Const{T}(term))
                push!(newargs, Const{T}(ranges))
                return ROArgsT{T}(_publish_cached_arguments!(args, newargs))
            elseif term isa BasicSymbolic{T}
                return arguments(term)
            end
        end
        BSImpl.ArrayMaker(; regions, values, args) => begin
            cached = _get_cached_arguments(args)
            cached === nothing || return ROArgsT{T}(cached)

            newargs = ArgsT{T}()
            push!(newargs, BSImpl.Const{T}(regions))
            push!(newargs, BSImpl.Const{T}(values))
            return ROArgsT{T}(_publish_cached_arguments!(args, newargs))
        end
    end
end

"""
    $TYPEDSIGNATURES

Check if a symbolic expression `expr` represents a function call. Returns `true` if the
expression is a composite expression with an operation and arguments, `false` otherwise.

This function is fundamental for traversing and analyzing symbolic expressions. In
SymbolicUtils.jl, an expression is considered a "call" if it represents a function
application (including operators like +, -, *, etc.).

# Examples
```julia
using SymbolicUtils
@variables x y

# Basic variables are not calls
iscall(x)           # false

# Function calls are calls
expr = sin(x + y)
iscall(expr)        # true

# Arithmetic expressions are calls
iscall(x + y)       # true
iscall(x * y)       # true
```

See also: [`operation`](@ref), [`arguments`](@ref)
"""
function TermInterface.iscall(s::BSImpl.Type)
    return !MData.isa_variant(s, BSImpl.Sym) && !MData.isa_variant(s, BSImpl.Const)
end

# Remaining TermInterface API functions
isexpr(s::BSImpl.Type) = iscall(s)
head(s::BSImpl.Type) = operation(s)
children(s::BSImpl.Type) = arguments(s)
sorted_children(s::BSImpl.Type) = sorted_arguments(s)

function TermInterface.maketerm(::Type{BasicSymbolic{TreeReal}}, f, args, metadata; @nospecialize(type = _promote_symtype(f, args)))
    # `shape` cannot distinguish a 0-dim array from a scalar; `symtype` can.
    sh = f === in && length(args) > 1 && symtype(args[2]) <: AbstractArray{<:Any, 0} ? ShapeVecT() :
        promote_shape(f, shape.(args)...)::ShapeT
    return Term{TreeReal}(f, args; type, shape = sh, metadata = metadata)
end

function TermInterface.maketerm(::Type{BasicSymbolic{T}}, f, args, metadata; @nospecialize(type = _promote_symtype(f, args))) where {T}
    @nospecialize f
    args = unwrap_args(args)
    if f isa Symbol
        error(LazyString(f, " must not be a Symbol"))
    elseif f === ArrayOp{T}
        return ArrayOp{T}(args...)::BasicSymbolic{T}
    elseif f isa Mapper
        return f(args...)::BasicSymbolic{T}
    elseif f isa Mapreducer
        return f(args...)::BasicSymbolic{T}
    elseif f === ArrayMaker{T}
        values_arg = args[2]
        @match values_arg begin
            BSImpl.Term(; f = vf, args = vargs) => if vf === array_literal
                return ArrayMaker{T}(unwrap_const(args[1])::RegionsT, @view(vargs[2:end]))
            elseif vf <: StaticArraysCore.SVector
                return ArrayMaker{T}(unwrap_const(args[1])::RegionsT, vargs)
            else
                _unreachable()
            end
            BSImpl.Const(; val) => return ArrayMaker{T}(unwrap_const(args[1])::RegionsT, val)
            _ => _unreachable()
        end
    elseif f === broadcast
        _f, _args = Iterators.peel(args)
        res = broadcast(unwrap_const(_f), _args...)
        if metadata !== nothing && iscall(res)
            @reset res.metadata = metadata
        end
        return res::BasicSymbolic{T}
    elseif f isa Fill
        return f(args[1])
    elseif f === getindex
        # This can't call `getindex` because that goes through `@cache`, which is unstable
        # and doesn't precompile.
        # A loop, because broadcasting over `args` infers through generic iteration methods,
        # which any package that adds an integer type invalidates.
        idxs = Any[]
        for arg in args
            push!(idxs, unwrap_const(arg))
        end
        res = _getindex(T, idxs...)
        if metadata !== nothing && iscall(res)
            @reset res.metadata = metadata
        end
        return res::BasicSymbolic{T}
    elseif f === array_literal
        sh = ShapeVecT()
        for dim in unwrap_const(args[1])
            push!(sh, 1:dim)
        end
        BSImpl.Term{T}(f, args; type, shape = sh)
    elseif _numeric_or_arrnumeric_type(type)
        if f === (+)
            res = add_worker(T, args)
            if metadata !== nothing && (isadd(res) || (isterm(res) && operation(res) == (+)))
                @reset res.metadata = metadata
            end
            return res
        elseif f === (-)
            if length(args) == 1
                res = mul_worker(T, (-1, args[1]))
            else
                res = add_worker(T, (args[1], -args[2]))
            end
            if metadata !== nothing && (isadd(res) || (isterm(res) && operation(res) == (+)))
                @reset res.metadata = metadata
            end
            return res
        elseif f === (*)
            res = mul_worker(T, args)
            if metadata !== nothing && (ismul(res) || (isterm(res) && operation(res) == (*)))
                @reset res.metadata = metadata
            end
            return res
        elseif f === (/)
            @assert length(args) == 2
            res = args[1] / args[2]
            if metadata !== nothing && isdiv(res)
                @reset res.metadata = metadata
            end
            return res
        elseif f === (^) && length(args) == 2
            base, exponent = args
            base_value, exponent_value = unwrap_const(base), unwrap_const(exponent)
            if _keep_exact_power(base_value, exponent_value)
                @goto FALLBACK
            end
            if base_value isa Number && exponent_value isa Rational
                # See `_constant_rational_power` for the `invokelatest`.
                value = invokelatest(_fold_rational_power, base_value, exponent_value)
                return base isa BasicSymbolic || exponent isa BasicSymbolic ? Const{T}(value) : value
            end
            res = base^exponent
            if metadata !== nothing && ispow(res)
                @reset res.metadata = metadata
            end
            return res
        else
            @goto FALLBACK
        end
    else
        @label FALLBACK
        # `shape` cannot distinguish a 0-dim array from a scalar; `symtype` can.
        sh = f === in && length(args) > 1 && symtype(args[2]) <: AbstractArray{<:Any, 0} ? ShapeVecT() :
            promote_shape(f, shape.(args)...)
        Term{T}(f, args; type, shape = sh, metadata = metadata)
    end
end
