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
function rrule(::typeof(Code.create_array), A::Type{<:AbstractArray}, T, u::Val{j}, d::Val{dims},
               elems::Vararg{Any,N}) where {dims, j, N}
  y = Code.create_array(A, T, u, d, elems...)
  function create_array_pullback(Δ)
    dx = unthunk(Δ)
    (NoTangent(), NoTangent(), NoTangent(), NoTangent(), NoTangent(), ntuple(i -> dx[i], Val(N))...)
  end
  y, create_array_pullback
end

# The pieces of chunked `MakeArray` code. The pullbacks only index, so they can be
# differentiated again.
ChainRulesCore.@non_differentiable Code._all_true(::Any...)

function rrule(::typeof(Code._tuple_chunk), ::Type{T}, values::Vararg{Any, N}) where {T, N}
    y = Code._tuple_chunk(T, values...)
    function tuple_chunk_pullback(Δ)
        dy = unthunk(Δ)
        dvalues = ntuple(i -> dy isa AbstractZero ? dy : dy[i], Val(N))
        return (NoTangent(), NoTangent(), dvalues...)
    end
    return y, tuple_chunk_pullback
end

# The cotangent of each chunk, taken from the elements of `dy` at `positions`.
function _chunk_cotangents(dy, positions, lengths::NTuple{M, Int}) where {M}
    dy isa AbstractZero && return ntuple(_ -> dy, Val(M))
    stops = cumsum(collect(lengths))
    return ntuple(
        k -> ntuple(j -> dy[positions[stops[k] - lengths[k] + j]], lengths[k]), Val(M)
    )
end

function rrule(
        ::typeof(Code._assemble_chunks), ::Type{T}, dims::Dims, chunks::Vararg{Tuple, M}
    ) where {T, M}
    y = Code._assemble_chunks(T, dims, chunks...)
    lengths = map(length, chunks)
    function assemble_chunks_pullback(Δ)
        dchunks = _chunk_cotangents(unthunk(Δ), LinearIndices(dims), lengths)
        return (NoTangent(), NoTangent(), NoTangent(), dchunks...)
    end
    return y, assemble_chunks_pullback
end

function rrule(
        ::typeof(Code._scatter_chunks), ::Type{T}, dims::Dims, value, positions::Vector{Int},
        chunks::Vararg{Tuple, M}
    ) where {T, M}
    y = Code._scatter_chunks(T, dims, value, positions, chunks...)
    lengths = map(length, chunks)
    function scatter_chunks_pullback(Δ)
        dchunks = _chunk_cotangents(unthunk(Δ), positions, lengths)
        return (NoTangent(), NoTangent(), NoTangent(), NoTangent(), NoTangent(), dchunks...)
    end
    return y, scatter_chunks_pullback
end

function rrule(::typeof(SymbolicUtils.array_literal), sz::NTuple{D, Int}, elems::Vararg{Any, N}) where {D, N}
  y = SymbolicUtils.array_literal(sz, elems...)
  project = ntuple(i -> ProjectTo(elems[i]), Val(N))
  function array_literal_pullback(Δ)
    dx = unthunk(Δ)
    ntuple(i -> i <= 2 ? NoTangent() : project[i - 2](dx[i - 2]), Val(N + 2))
  end
  y, array_literal_pullback
end

end
