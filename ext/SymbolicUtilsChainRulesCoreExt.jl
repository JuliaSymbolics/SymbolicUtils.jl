module SymbolicUtilsChainRulesCoreExt

using ChainRulesCore
import ChainRulesCore: rrule
import SymbolicUtils
import SymbolicUtils.Code
using SymbolicUtils: BasicSymbolic

# Calling a symbolic function with only symbolic arguments builds a term with no
# numeric dependency, so it is safe to treat as opaque to reverse-mode AD.
# This lets `sol[u(t, x)]`-style terms be built inside a differentiated function
# without hoisting (SciML/MethodOfLines.jl#309).
# Do NOT extend to numeric args: the call stores them as `Const` (recoverable via
# `arguments`/`unwrap_const`, which ForwardDiff/ReverseDiff differentiate through),
# so `NoTangent` would silently zero real gradients. Numeric-arg calls stay outside
# `withgradient` and error if traced, rather than returning wrong gradients.
ChainRulesCore.@non_differentiable (f::BasicSymbolic)(args::BasicSymbolic...)

# One tangent per primal argument (f, A, T, Val{nd}, Val{dims}, elems...); N static so the pullback infers.
function rrule(
        ::typeof(Code.create_array), A::Type{<:AbstractArray}, T, u::Val{j}, d::Val{dims},
        elems::Vararg{Any, N}
    ) where {dims, j, N}
    y = Code.create_array(A, T, u, d, elems...)
    function create_array_pullback(Δ)
        dx = unthunk(Δ)
        return (NoTangent(), NoTangent(), NoTangent(), NoTangent(), NoTangent(), ntuple(i -> dx[i], Val(N))...)
    end
    return y, create_array_pullback
end

# The pieces of chunked `MakeArray` code. The pullbacks only index, so they can be
# differentiated again.
ChainRulesCore.@non_differentiable Code._promote_into(::Any...)

function rrule(::typeof(Code._typed_chunk), ::Type{T}, values::Vararg{Any, N}) where {T, N}
    y = Code._typed_chunk(T, values...)
    function typed_chunk_pullback(Δ)
        dy = unthunk(Δ)
        return (NoTangent(), NoTangent(), ntuple(i -> dy[i], Val(N))...)
    end
    return y, typed_chunk_pullback
end

function rrule(::typeof(Code._concat_chunks), chunks::Vararg{Vector, N}) where {N}
    y = Code._concat_chunks(chunks...)
    lengths = map(length, chunks)
    stops = cumsum(collect(lengths))
    function concat_chunks_pullback(Δ)
        dy = unthunk(Δ)
        dy isa AbstractZero && return (NoTangent(), ntuple(_ -> dy, Val(N))...)
        return (NoTangent(), ntuple(i -> dy[(stops[i] - lengths[i] + 1):stops[i]], Val(N))...)
    end
    return y, concat_chunks_pullback
end

function rrule(
        ::typeof(Code._scatter), values::Vector, value, positions::Vector{Int},
        dims::Vararg{Int, D}
    ) where {D}
    y = Code._scatter(values, value, positions, dims...)
    function scatter_pullback(Δ)
        dy = unthunk(Δ)
        dvalues = dy isa AbstractZero ? dy : dy[positions]
        return (NoTangent(), dvalues, NoTangent(), NoTangent(), ntuple(_ -> NoTangent(), Val(D))...)
    end
    return y, scatter_pullback
end

function rrule(::typeof(SymbolicUtils.array_literal), sz::NTuple{D, Int}, elems::Vararg{Any, N}) where {D, N}
    y = SymbolicUtils.array_literal(sz, elems...)
    project = ntuple(i -> ProjectTo(elems[i]), Val(N))
    function array_literal_pullback(Δ)
        dx = unthunk(Δ)
        return ntuple(i -> i <= 2 ? NoTangent() : project[i - 2](dx[i - 2]), Val(N + 2))
    end
    return y, array_literal_pullback
end

end
