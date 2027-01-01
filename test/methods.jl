using SymbolicUtils
using SymbolicUtils: Sym, Term, Add, Mul, node_count, symtype, BasicSymbolic, Const, ArgsT, promote_symtype, promote_shape, ShapeVecT, Unknown, array_literal, Fill, SymbolicRound, FnType, SymReal
using SymbolicUtils: arguments, iscall, operation, unwrap_const
using Test
import NaNMath
import LinearAlgebra
import SparseArrays
using StaticArrays: SVector
using SparseArrays: sparse

struct NoMatrixVector{T} <: AbstractVector{T}
    data::Vector{T}
end
Base.size(x::NoMatrixVector) = size(x.data)
Base.getindex(x::NoMatrixVector, i::Int) = x.data[i]

module MapreduceMethodsFixture
    using SymbolicUtils

    struct WrappedArray{T, N} <: AbstractArray{T, N}
        value::Array{T, N}
    end
    Base.size(x::WrappedArray) = size(x.value)
    unwrap(x::WrappedArray) = x.value
    SymbolicUtils.@mapreduce_methods WrappedArray unwrap identity
end
Base.Matrix(::LinearAlgebra.Diagonal{T, V}) where {T, V <: NoMatrixVector} =
    error("unexpected dense conversion")

@testset "public shape promotion interface" begin
    if isdefined(Base, :ispublic)
        @test Base.ispublic(SymbolicUtils, :Unknown)
        @test Base.ispublic(SymbolicUtils, :ShapeVecT)
        @test Base.ispublic(SymbolicUtils, :ShapeT)
        @test Base.ispublic(SymbolicUtils, :shape)
        @test Base.ispublic(SymbolicUtils, :promote_shape)
        @test Base.ispublic(SymbolicUtils, :Term)
        @test Base.ispublic(SymbolicUtils, :Add)
        @test Base.ispublic(SymbolicUtils, :Mul)
        @test Base.ispublic(SymbolicUtils, :node_count)
    end
end

@testset "public API docstrings" begin
    @test @doc(SymbolicUtils.FnType) !== nothing
    @test @doc(SymbolicUtils.Term) !== nothing
    @test @doc(SymbolicUtils.Add) !== nothing
    @test @doc(SymbolicUtils.Mul) !== nothing
    @test @doc(SymbolicUtils.node_count) !== nothing
end

import SpecialFunctions: besselj, bessely, besseli, besselk, polygamma, beta, logbeta, hankelh1, hankelh2, expint, gamma, erf

@testset "promote_symtype with BigInt" begin
    # promote_symtype with BigInt combinations
    @test promote_symtype(+, BigInt, BigInt) == BigInt
    @test promote_symtype(+, BigInt, Int) == promote_type(Int, Integer)
    @test promote_symtype(+, Int, BigInt) == promote_type(Int, Integer)
    @test promote_symtype(-, BigInt, BigInt) == BigInt
    @test promote_symtype(*, BigInt, BigInt) == BigInt
    @test promote_symtype(^, BigInt, BigInt) == BigInt
    @test promote_symtype(max, BigInt, BigInt) == BigInt
    @test promote_symtype(min, BigInt, BigInt) == BigInt
end

@testset "promote_symtype with BigFloat" begin
    # promote_symtype with BigFloat combinations
    @test promote_symtype(+, BigFloat, BigFloat) == BigFloat
    @test promote_symtype(+, BigFloat, Int) == promote_type(Int, Real)
    @test promote_symtype(+, Int, BigFloat) == promote_type(Int, Real)
    @test promote_symtype(+, BigInt, BigFloat) == BigFloat
    @test promote_symtype(+, BigFloat, BigInt) == BigFloat
    @test promote_symtype(-, BigFloat, BigFloat) == BigFloat
    @test promote_symtype(*, BigFloat, BigFloat) == BigFloat
end

@testset "promote_symtype with Rational and BigInt" begin
    # Rational and BigInt combinations
    @test promote_symtype(+, Rational{Int}, BigInt) == Real
    @test promote_symtype(+, BigInt, Rational{Int}) == Real
end

@testset "promote_symtype with Rational and Integer" begin
    # Rational and Integer combinations
    @test promote_symtype(+, Rational{Int}, Int) == Real
    @test promote_symtype(+, Int, Rational{Int}) == Real
    @test promote_symtype(+, Complex{Rational{Int}}, Int) == Complex{Real}
    @test promote_symtype(+, Int, Complex{Rational{Int}}) == Complex{Real}
end

@testset "promote_symtype with Complex{Rational} and BigInt" begin
    # Complex{Rational} and BigInt
    @test promote_symtype(+, Complex{Rational{Int}}, BigInt) == Complex{Real}
    @test promote_symtype(+, BigInt, Complex{Rational{Int}}) == Complex{Real}
end

@testset "promote_symtype for division with Integer/Rational" begin
    # division promote_symtype
    @test promote_symtype(/, Int, Int) == Real
    @test promote_symtype(/, Rational{Int}, Int) == Real
    @test promote_symtype(/, Int, Rational{Int}) == Real
    @test promote_symtype(/, Complex{Int}, Int) == Complex{promote_type(Int, Real)}
    @test promote_symtype(/, Int, Complex{Int}) == Complex{promote_type(Real, Int)}
    @test promote_symtype(/, Complex{Float64}, Complex{Int}) == Complex{promote_type(promote_type(Float64, Int), Real)}

    # Backslash operator
    @test promote_symtype(\, Int, Int) == Real
    @test promote_symtype(\, Rational{Int}, Int) == Real
    @test promote_symtype(\, Int, Rational{Int}) == Real
end

@testset "promote_symtype for identity" begin
    @test promote_symtype(identity, Float64) == Float64
    @test promote_symtype(identity, Int) == Int
end

@testset "promote_shape for identity" begin
    @test promote_shape(identity, ShapeVecT()) == ShapeVecT()
    @test promote_shape(identity, ShapeVecT((1:2, 1:3))) == ShapeVecT((1:2, 1:3))
end
@testset "promote_symtype for `array_literal`" begin
    @test promote_symtype(array_literal, NTuple{2, Int}, Int, Float64, Int32) == Array{Float64, 2}
    @test promote_symtype(array_literal, NTuple{3, Int}, Int, Int, Int) == Array{Int, 3}
end

@testset "promote_symtype for rem2pi" begin
    @test promote_symtype(rem2pi, Float64, typeof(RoundNearest)) == Float64
end

@testset "promote_shape for diadic functions with arrays" begin
    sh_arr = ShapeVecT((1:2,))
    @test_throws ArgumentError promote_shape(max, sh_arr, ShapeVecT())
    @test_throws ArgumentError promote_shape(max, ShapeVecT(), sh_arr)
end

@testset "promote_shape for NaNMath.pow" begin
    @test promote_shape(NaNMath.pow, ShapeVecT(), ShapeVecT()) == ShapeVecT()
end

@testset "promote_shape for log with matrices" begin
    @test promote_shape(log, Unknown(2)) == Unknown(2)
    @test promote_shape(log, Unknown(-1)) == Unknown(-1)
    @test promote_shape(log, ShapeVecT()) == ShapeVecT()
    @test promote_shape(log, ShapeVecT((1:2, 1:2))) == ShapeVecT((1:2, 1:2))
    @test_throws ArgumentError promote_shape(log, ShapeVecT((1:3,)))

    @test promote_shape(NaNMath.log, Unknown(2)) == Unknown(2)
end

@testset "promote_shape for monadic functions with arrays" begin
    @test_throws ArgumentError promote_shape(sin, ShapeVecT((1:2,)))
end

@testset "promote_shape for rem2pi" begin
    @test promote_shape(rem2pi, ShapeVecT(), ShapeVecT()) == ShapeVecT()
    @test_throws ArgumentError promote_shape(rem2pi, ShapeVecT((1:2,)), ShapeVecT())
end

@testset "promote_symtype for inv with error" begin
    @test_throws ErrorException promote_symtype(inv, String)
end

@testset "promote_shape for inv" begin
    @test promote_shape(inv, Unknown(-1)) == Unknown(-1)
    @test promote_shape(inv, Unknown(2)) == Unknown(2)
    @test promote_shape(inv, ShapeVecT()) == ShapeVecT()
    @test promote_shape(inv, ShapeVecT((1:2, 1:3))) == ShapeVecT((1:3, 1:2))
    @test_throws ArgumentError promote_shape(inv, ShapeVecT((1:2,)))
end

@testset "literal_pow promote_symtype" begin
    result = promote_symtype(Base.literal_pow, typeof(^), Float64, Type{Val{2}})
    @test result == promote_symtype(^, Float64, Int) || result == Any
end

@testset "default promote_symtype" begin
    function foofn end
    @test promote_symtype(foofn, Float64) == promote_type(Float64, Real)
end

@testset "promote_symtype for real" begin
    @test promote_symtype(real, Complex{Float64}) == Float64
    @test promote_symtype(real, Float64) == Float64
end

@testset "promote_shape for real/imag/conj" begin
    @test promote_shape(real, ShapeVecT((1:2, 1:3))) == ShapeVecT((1:2, 1:3))
    @test promote_shape(imag, ShapeVecT((1:2,))) == ShapeVecT((1:2,))
    @test promote_shape(conj, ShapeVecT()) == ShapeVecT()
end

@testset "promote_shape for complex" begin
    @test promote_shape(complex, ShapeVecT()) == ShapeVecT()
    @test promote_shape(complex, ShapeVecT(), ShapeVecT()) == ShapeVecT()
    for sha in (ShapeVecT(), Unknown(-1)), shb in (ShapeVecT(), Unknown(-1))
        @test promote_shape(complex, sha, shb) == ShapeVecT()
    end
    for sh in (ShapeVecT((1:2,)), Unknown(1))
        @test_throws ArgumentError promote_shape(complex, sh, ShapeVecT())
        @test_throws ArgumentError promote_shape(complex, ShapeVecT(), sh)
    end

    @syms x::Real
    ex = real(SymbolicUtils.term(complex, x, x)^0.5) + 1
    @test SymbolicUtils.shape(ex) == ShapeVecT()
    res = substitute(ex, Dict(x => 2.0))
    @test SymbolicUtils.shape(res) == ShapeVecT()
end

@testset "Substitution into complex terms" begin
    @syms x::Real z::Complex{Float64}
    c = term(complex, x, x)
    @test symtype(c) == Complex{Real}
    @test_throws MethodError complex(z, x)
    @test_throws AssertionError promote_symtype(complex, Complex{Float64}, Real)
    @test_throws AssertionError substitute(c, Dict(x => 1.0 + 2.0im); fold = Val(false))
    @test_throws MethodError substitute(c, Dict(x => 1.0 + 2.0im); fold = Val(true))

    res = substitute(c, Dict(x => 2.0); fold = Val(false))
    @test iscall(res) && operation(res) === complex
    @test unwrap_const.(arguments(res)) == [2.0, 2.0]
    @test unwrap_const(substitute(c, Dict(x => 2.0); fold = Val(true))) === 2.0 + 2.0im
end

@testset "complex of an unknown-shape real term" begin
    twice(x) = 2x
    @syms x::Real y::Real
    t = SymbolicUtils.term(twice, x; type = Real)
    @test SymbolicUtils.shape(t) == Unknown(-1)

    c = SymbolicUtils.term(complex, t, y)
    @test SymbolicUtils.shape(c) == ShapeVecT()
    partial = substitute(c, Dict(y => 3); fold = Val(false))
    @test SymbolicUtils.shape(partial) == ShapeVecT()
    @test unwrap_const(substitute(partial, Dict(x => -2); fold = Val(true))) === -4 + 3im
end

@testset "Unary complex of a symbolic array" begin
    @syms a[1:2]::Int v::Vector{Int}
    for arr in (a, v)
        c = SymbolicUtils.term(complex, arr; type = Vector{Complex{Int}})
        @test SymbolicUtils.shape(c) == SymbolicUtils.shape(arr)
        res = substitute(c, Dict(arr => [-2, 3]); fold = Val(true))
        @test unwrap_const(res) == [-2 + 0im, 3 + 0im]
    end
end

@testset "real on symbolic" begin
    @syms z::Complex{Float64}
    r = real(z)
    @test symtype(r) == Float64

    @syms x::Real
    @test real(x) === x
end

@testset "promote_symtype for imag" begin
    @test promote_symtype(imag, Complex{Float64}) == Float64
    @test promote_symtype(imag, Float64) == Float64
end

@testset "promote_symtype for adjoint" begin
    @test promote_symtype(adjoint, Float64) == Float64
    @test promote_symtype(adjoint, Matrix{Float64}) == LinearAlgebra.Adjoint{Float64, Matrix{Float64}}
end

@testset "promote_shape for adjoint" begin
    @test promote_shape(adjoint, Unknown(2)) == Unknown(2)
    @test_throws ArgumentError promote_shape(adjoint, Unknown(3))
    @test_throws ArgumentError promote_shape(adjoint, Unknown(0))
    @test promote_shape(adjoint, ShapeVecT()) == ShapeVecT()
    @test promote_shape(adjoint, ShapeVecT((1:3,))) == ShapeVecT((1:1, 1:3))
    @test promote_shape(adjoint, ShapeVecT((1:2, 1:3))) == ShapeVecT((1:3, 1:2))
    @test_throws ArgumentError promote_shape(adjoint, Unknown(0))
end

@testset "Boolean operators with type errors" begin
    @syms a::Real b::Real
    @syms p::Bool q::Bool

    # Test that operations work
    @test symtype(a == b) == Bool
    @test symtype(a != b) == Bool
    @test symtype(a < b) == Bool
    @test symtype(a <= b) == Bool
    @test symtype(a > b) == Bool
    @test symtype(a >= b) == Bool
    @test symtype(isless(a, b)) == Bool
    @test symtype(p & q) == Bool
    @test symtype(p | q) == Bool
    @test symtype(xor(p, q)) == Bool

    # Test with mixed symbolic and concrete
    @test symtype(a == 1.0) == Bool
    @test symtype(1.0 == a) == Bool
end

@testset "Boolean negation" begin
    @syms p::Bool
    @test symtype(!p) == Bool
    @test symtype(~p) == Bool

    @syms x::Real
    @test_throws MethodError !x
end

@testset "Boolean operators short-circuit on constant arguments" begin
    @syms p::Bool q::Bool
    ct = Const{SymReal}(true)
    cf = Const{SymReal}(false)

    # `&`: a literal `true` drops out, a literal `false` short-circuits to `false`
    @test isequal(p & true, p)
    @test isequal(true & p, p)
    @test isequal(p & false, cf)
    @test isequal(false & p, cf)
    @test operation(p & q) === (&)

    # `|`: a literal `false` drops out, a literal `true` short-circuits to `true`
    @test isequal(p | false, p)
    @test isequal(false | p, p)
    @test isequal(p | true, ct)
    @test isequal(true | p, ct)
    @test operation(p | q) === (|)

    # `xor`: only a literal `false` short-circuits (to the other argument);
    # a literal `true` does not fold to a negation
    @test isequal(xor(p, false), p)
    @test isequal(xor(false, p), p)
    @test operation(xor(p, true)) === xor
    @test operation(xor(true, p)) === xor
    @test operation(xor(p, q)) === xor
end

@testset "Boolean negation short-circuits on constant arguments" begin
    ct = Const{SymReal}(true)
    cf = Const{SymReal}(false)
    @test isequal(!ct, cf)
    @test isequal(!cf, ct)
    @test isequal(~ct, cf)
    @test isequal(~cf, ct)
end

@testset "ifelse with error" begin
    @syms x::Real
    @test_throws ArgumentError promote_symtype(ifelse, Real, Int, Float64)
end

@testset "ifelse short-circuits on constant condition" begin
    @syms cond::Bool x::Real y::Real
    ct = Const{SymReal}(true)
    cf = Const{SymReal}(false)
    @test isequal(ifelse(ct, x, y), x)
    @test isequal(ifelse(cf, x, y), y)
    @test operation(ifelse(cond, x, y)) === ifelse
end

@testset "ifelse short-circuits on constant boolean branches" begin
    @syms cond::Bool
    ct = Const{SymReal}(true)
    cf = Const{SymReal}(false)
    @test isequal(ifelse(cond, ct, cf), cond)
    @test isequal(ifelse(cond, cf, ct), !cond)
end

@testset "IndexStyle" begin
    @test Base.IndexStyle(BasicSymbolic) == Base.IndexCartesian()
end

@testset "CartesianIndex promote" begin
    @test promote_symtype(CartesianIndex, Int, Int) == CartesianIndex{2}
    @test promote_symtype(CartesianIndex{3}, Int, Int, Int) == CartesianIndex{3}
end

@testset "CartesianIndex promote_shape" begin
    sh1 = promote_shape(CartesianIndex, ShapeVecT(), ShapeVecT())
    @test sh1 == ShapeVecT((1:2,))

    sh2 = promote_shape(CartesianIndex{2}, ShapeVecT(), ShapeVecT())
    @test sh2 == ShapeVecT((1:2,))
end

@testset "clamp promote_symtype" begin
    @test promote_symtype(clamp, Float64, Int, Float32) == Float64
    @test promote_symtype(clamp, Vector{Float64}, Vector{Int}, Vector{Float32}) == Vector{Float64}
end

@testset "clamp promote_shape" begin
    sh = promote_shape(clamp, ShapeVecT(), ShapeVecT(), ShapeVecT())
    @test sh == ShapeVecT()
    shu = promote_shape(clamp, Unknown(1), Unknown(1), Unknown(1))
    @test shu == Unknown(1)
end

@testset "LinearAlgebra.dot promote" begin
    sh = promote_shape(LinearAlgebra.dot, ShapeVecT((1:3,)), ShapeVecT((1:3,)))
    @test sh == ShapeVecT()

    @test promote_symtype(LinearAlgebra.dot, Float64, Int) == Float64
    @test promote_symtype(LinearAlgebra.dot, Vector{Float64}, Vector{Int}) == Float64
end

@testset "LinearAlgebra.det promote" begin
    @test promote_symtype(LinearAlgebra.det, Float64) == Float64
    @test promote_symtype(LinearAlgebra.det, Matrix{Float64}) == Float64

    sh1 = promote_shape(LinearAlgebra.det, Unknown(-1))
    @test sh1 == ShapeVecT()

    sh2 = promote_shape(LinearAlgebra.det, Unknown(2))
    @test sh2 == ShapeVecT()

    sh3 = promote_shape(LinearAlgebra.det, ShapeVecT())
    @test sh3 == ShapeVecT()

    sh4 = promote_shape(LinearAlgebra.det, ShapeVecT((1:2, 1:2)))
    @test sh4 == ShapeVecT()

    @test_throws ArgumentError promote_shape(LinearAlgebra.det, Unknown(3))
    @test_throws ArgumentError promote_shape(LinearAlgebra.det, ShapeVecT((1:3,)))
end

@testset "LinearAlgebra.mul! promote" begin
    shC = ShapeVecT((1:2, 1:3))
    shA = ShapeVecT((1:2, 1:4))
    shB = ShapeVecT((1:4, 1:3))
    @test promote_symtype(LinearAlgebra.mul!, Matrix{Real}, Matrix{Real}, Matrix{Real}) == Matrix{Real}
    @test promote_shape(LinearAlgebra.mul!, shC, shA, shB) == shC
    @test promote_shape(LinearAlgebra.mul!, shC, shA, shB, ShapeVecT(), ShapeVecT()) == shC
    @test promote_shape(LinearAlgebra.mul!, ShapeVecT((1:2,)), shA, ShapeVecT((1:4,))) == ShapeVecT((1:2,))
    @test promote_shape(LinearAlgebra.mul!, Unknown(2), shA, shB) == Unknown(2)

    # Rebuilding a `mul!` term from its operation and arguments keeps the output's shape
    @syms c[1:2, 1:3] a[1:2, 1:4] b[1:4, 1:3] α β
    for args in ([c, a, b], [c, a, b, α, β])
        t = Term{SymReal}(LinearAlgebra.mul!, args; type = symtype(c), shape = SymbolicUtils.shape(c))
        rebuilt = SymbolicUtils.maketerm(typeof(t), operation(t), arguments(t), nothing)
        @test SymbolicUtils.shape(rebuilt) == SymbolicUtils.shape(c)
        @test symtype(rebuilt) == symtype(c)
    end
end

@testset "Array symbolic operations" begin
    @syms a[1:3]::Float64 b[1:3]::Float64

    # Test size, axes, length operations
    @test size(a) == (3,)
    @test length(a) == 3
    @test ndims(a) == 1
    ax = axes(a)
    @test ax == (1:3,)
    ax1 = axes(a, 1)
    @test ax1 == 1:3

    bc = Base.broadcastable(a)
    @test bc === a

    @syms x::Float64
    bc_scalar = Base.broadcastable(x)
    @test isa(bc_scalar, Base.RefValue)

    # First iteration
    iter_result = iterate(a)
    @test iter_result !== nothing

    ei = eachindex(a)
    @test isa(ei, CartesianIndices)
end

@testset "Complex number operations with Const" begin
    @syms z::Complex{Float64}

    # Create a symbolic Const
    c1 = Const{SymReal}(1.0 + 2.0im)

    @test isequal(real(c1), Const{SymReal}(1.0))
    @test isequal(conj(c1), Const{SymReal}(1.0 - 2.0im))
    @test isequal(imag(c1), Const{SymReal}(2.0))
end

@testset "More numeric operations on symbolics" begin
    @syms x::Float64

    # Test various functions to increase coverage
    @test operation(sign(x)) === sign
    @test operation(signbit(x)) === signbit
    @test operation(ceil(x)) === ceil
    @test operation(floor(x)) === floor

    @syms n::Int
    @test operation(factorial(n)) === factorial
end

@testset "CartesianIndex with symbolics" begin
    @syms i::Int j::Int
    ci = CartesianIndex(i, j)
    @test isa(ci, BasicSymbolic)
end

@testset "Promote symtype for array operations" begin
    @test promote_symtype(+, Matrix{Float64}, Matrix{Int}) == Matrix{Float64}
    @test promote_symtype(*, Matrix{Float64}, Matrix{Int}) == Matrix{Float64}
    @test promote_symtype(*, Matrix{Float64}, Vector{Int}) == Vector{Float64}
    @test promote_symtype(*, Vector{Float64}, Int) == Vector{promote_symtype(*, Float64, Int)}
    @test promote_symtype(*, Int, Vector{Float64}) == Vector{promote_symtype(*, Int, Float64)}
    @test promote_symtype(^, Float64, Matrix{Int}) == Matrix{promote_type(Float64, Int)}
    @test promote_symtype(\, Float64, Vector{Int}) == Vector{promote_symtype(/, Int, Float64)}
    @test promote_symtype(\, Vector{Float64}, Vector{Int}) == promote_symtype(/, Int, Float64)
    @test promote_symtype(\, Matrix{Float64}, Vector{Int}) == Vector{promote_symtype(/, Int, Float64)}
    @test promote_symtype(\, Matrix{Float64}, Matrix{Int}) == Matrix{promote_symtype(/, Int, Float64)}
    @test promote_symtype(/, Matrix{Float64}, Matrix{Int}) == Matrix{promote_symtype(/, Float64, Int)}
    @test promote_symtype(/, Float64, Vector{Int}) == Matrix{promote_symtype(/, Float64, Int)}
    @test promote_symtype(/, Vector{Float64}, Float64) == Vector{promote_symtype(/, Float64, Float64)}
end

@testset "Map operations on symbolics" begin
    @syms a[1:3]::Float64 b[1:3]::Float64 f(..)
    @syms safe_f(..) safe_a[1:3]::Float64 vartype = SafeReal

    result = map(sin, a)
    @test isequal(collect(result), [sin(a[1]), sin(a[2]), sin(a[3])])

    result2 = map(+, a, b)
    @test isequal(collect(result2), [a[1] + b[1], a[2] + b[2], a[3] + b[3]])

    result3 = map(+, a, [1.0, 2.0, 3.0])
    @test isequal(collect(result3), [a[1] + 1.0, a[2] + 2.0, a[3] + 3.0])

    diagonal = LinearAlgebra.Diagonal([1, 2])
    mapped_diagonal = map(f, diagonal)
    @test mapped_diagonal isa BasicSymbolic
    @test isequal(collect(mapped_diagonal), [f(1) f(0); f(0) f(2)])
    no_matrix = LinearAlgebra.Diagonal(NoMatrixVector([1, 2]))
    mapped_no_matrix = map(f, no_matrix)
    @test mapped_no_matrix isa BasicSymbolic
    @test size(mapped_no_matrix) == (2, 2)
    sparse_lower = LinearAlgebra.LowerTriangular(SparseArrays.spdiagm([1, 2]))
    mapped_sparse_lower = map(f, sparse_lower)
    @test mapped_sparse_lower isa BasicSymbolic
    @test size(mapped_sparse_lower) == (2, 2)
    @test isequal(mapreduce(f, +, diagonal), f(1) + f(2) + 2f(0))

    sparse_diagonal = sparse([1 0; 0 2])
    mapped_sparse_diagonal = map(f, sparse_diagonal)
    @test mapped_sparse_diagonal isa BasicSymbolic
    @test isequal(collect(mapped_sparse_diagonal), [f(1) f(0); f(0) f(2)])
    mapped_sparse_diagonals = map(f, sparse_diagonal, sparse_diagonal)
    @test mapped_sparse_diagonals isa BasicSymbolic
    @test isequal(
        collect(mapped_sparse_diagonals),
        [f(1, 1) f(0, 0); f(0, 0) f(2, 2)]
    )
    sparse_vector = SparseArrays.sparsevec([1, 3], [1, 2], 3)
    mapped_sparse_vector = map(f, sparse_vector)
    @test mapped_sparse_vector isa BasicSymbolic
    @test isequal(collect(mapped_sparse_vector), [f(1), f(0), f(2)])
    # A symbolic callable over any constant array traces lazily, whatever the array type.
    dense = [1 0; 0 2]
    for arr in (
            dense, [1, 2], 1:2, view([1, 2], 1:2), transpose(dense), LinearAlgebra.Symmetric(dense),
            LinearAlgebra.Hermitian(dense), LinearAlgebra.UpperHessenberg(dense),
            SVector(1, 2), [1, 2]', transpose([1, 2]), SparseArrays.spdiagm([1, 2])[:, 1:2],
            BitVector([true, false]), reshape(1:4, 2, 2),
        )
        mapped = map(f, arr)
        @test mapped isa BasicSymbolic
        @test isequal(collect(mapped), map(v -> f(v), collect(arr)))
    end
    @test isequal(collect(map(f, dense)), [f(1) f(0); f(0) f(2)])
    @test symtype(map(f, dense)) == Matrix{Number}
    for zerodim in (fill(1), reshape(1:1, ()))
        mapped_zerodim = map(f, zerodim)
        @test mapped_zerodim isa BasicSymbolic
        @test symtype(mapped_zerodim) == Array{Number, 0}
        @test isempty(SymbolicUtils.shape(mapped_zerodim))
        @test isequal(collect(mapped_zerodim), f(1))
    end
    sym_zerodim = Sym{SymReal}(:sym_zerodim; type = Array{Real, 0}, shape = SymbolicUtils.ShapeVecT())
    mapped_sym_zerodim = map(sin, sym_zerodim)
    @test symtype(mapped_sym_zerodim) == Array{Real, 0}
    @test symtype(only(SymbolicUtils.arguments(mapped_sym_zerodim[]))) == Real
    @test symtype(only(SymbolicUtils.arguments(collect(mapped_sym_zerodim)))) == Real
    @test isequal(
        substitute(mapped_sym_zerodim[], Dict(sym_zerodim => fill(1)); fold = Val(true)),
        Const{SymReal}(sin(1))
    )
    for (x, y) in ((diagonal, dense), (dense, diagonal), (sparse_diagonal, dense), (SVector(1, 2), [1, 2]), ([1, 2], SVector(1, 2)))
        mapped = map(f, x, y)
        @test mapped isa BasicSymbolic
        @test isequal(collect(mapped), map((v, w) -> f(v, w), collect(x), collect(y)))
    end
    @test_throws ArgumentError map(safe_f, a)
    @test_throws ArgumentError map(+, a, a, safe_a)
    @test_throws ArgumentError mapreduce(safe_f, +, a)
    @test_throws ArgumentError mapreduce(+, +, a, a, safe_a)
end

struct MapTestCSC{Tv, Ti} <: SparseArrays.AbstractSparseMatrixCSC{Tv, Ti}
    data::SparseArrays.SparseMatrixCSC{Tv, Ti}
end
Base.size(x::MapTestCSC) = size(x.data)
Base.getindex(x::MapTestCSC, i::Int, j::Int) = x.data[i, j]
SparseArrays.nnz(x::MapTestCSC) = SparseArrays.nnz(x.data)
SparseArrays.nonzeros(x::MapTestCSC) = SparseArrays.nonzeros(x.data)

@testset "Map over sparse and structured arrays" begin
    @syms f(..)
    csc = sparse([1 0 0; 3 0 2])
    complex_csc = sparse(Complex{Int}[1 + 2im 0 3; 0 2 - im 0])
    sparse_vector = SparseArrays.sparsevec([1, 3], [1, 2], 4)
    square_csc = csc[:, 1:2]
    other_csc = MapTestCSC(square_csc)
    fixed_csc = SparseArrays.fixed(square_csc)
    diagonal = LinearAlgebra.Diagonal([1, 2])
    symmetric = LinearAlgebra.Symmetric([1 3; 0 2])
    hermitian = LinearAlgebra.Hermitian(Complex{Int}[1 2 - im; 0 3])
    column_block = view(csc, :, 1:2)

    for (label, xs) in (
            "CSC transpose" => (transpose(csc),),
            "CSC adjoint" => (adjoint(complex_csc),),
            "CSC column view" => (view(csc, :, 1),),
            "full sparse vector view" => (view(sparse_vector, :),),
            "partial sparse vector view" => (view(sparse_vector, 2:4),),
            "Symmetric" => (symmetric,),
            "Hermitian" => (hermitian,),
            "structured matrices" => (diagonal, symmetric),
            "distinct CSC types" => (square_csc, other_csc),
            "fixed and concrete CSC" => (fixed_csc, square_csc),
            "abstract CSC and diagonal" => (other_csc, diagonal),
            "Hermitian, CSC column block and diagonal" => (hermitian, column_block, diagonal),
        )
        @testset "$label" begin
            expected = map(CartesianIndices(first(xs))) do i
                f(map(x -> x[i], xs)...)
            end
            mapped = map(f, xs...)
            @test mapped isa BasicSymbolic
            @test operation(mapped) isa SymbolicUtils.Mapper
            @test size(mapped) == size(expected)
            @test isequal(collect(mapped), expected)
        end
    end

    @test map(-, square_csc) isa SparseArrays.SparseMatrixCSC
    @test collect(map(-, transpose(csc))) == -transpose(collect(csc))
    @test collect(map(conj, adjoint(complex_csc))) == conj.(adjoint(collect(complex_csc)))
end

@testset "@mapreduce_methods" begin
    using .MapreduceMethodsFixture: MapreduceMethodsFixture, WrappedArray

    ambiguities = Test.detect_ambiguities(
        SymbolicUtils, MapreduceMethodsFixture; recursive = true
    )
    # The macro can only close intersections with methods in modules
    # SymbolicUtils controls; third-party `mapreduce` overloads (e.g.
    # FillArrays', loaded transitively by other test files) intersect the
    # generated methods by construction and are out of scope here.
    fixture_ambiguities = filter(ambiguities) do (first_method, second_method)
        mod1 = first_method.module
        mod2 = second_method.module
        (mod1 === MapreduceMethodsFixture || mod2 === MapreduceMethodsFixture) &&
            mod1 in (Base, SymbolicUtils, MapreduceMethodsFixture) &&
            mod2 in (Base, SymbolicUtils, MapreduceMethodsFixture)
    end
    @test isempty(fixture_ambiguities)

    w1 = WrappedArray([1, 2])
    w2 = WrappedArray([3, 4])
    @test mapreduce(identity, +, w1) == 3
    @test mapreduce(+, +, w1, w2) == mapreduce(+, +, [1, 2], [3, 4])
    @test mapreduce(+, +, [10, 20], w2) == mapreduce(+, +, [10, 20], [3, 4])
    @test mapreduce(+, +, w1, [10, 20]) == mapreduce(+, +, [1, 2], [10, 20])
    @test mapreduce(+, +, w1, Broadcast.broadcasted(+, [3, 4])) ==
        mapreduce(+, +, [1, 2], [3, 4])
    @syms f(..) g(..) c[1:2]
    @test isequal(mapreduce(f, +, w1), f(1) + f(2))
    @test isequal(mapreduce(f, g, w1), g(f(1), f(2)))
    @test mapreduce(+, +, w1, c) isa BasicSymbolic
    @test mapreduce(+, +, c, w1) isa BasicSymbolic
    @syms sf(..) vartype = SafeReal
    @test_throws ErrorException mapreduce(f, sf, w1)
end

@testset "in operator on symbolics" begin
    @syms x::Float64 a[1:3]::Float64

    @test promote_symtype(in, Float64, Vector{Float64}) == Bool

    psh = promote_shape(in, ShapeVecT(), ShapeVecT((1:3,)))
    @test psh == ShapeVecT()

    result = in(x, a)
    @test isa(result, BasicSymbolic)
    @test symtype(result) == Bool

    result2 = in(1.0, a)
    @test isa(result2, BasicSymbolic)

    result3 = in(x, [1.0, 2.0, 3.0])
    result4 = in(x, SVector(1.0, 2.0, 3.0))
    @test isa(result4, BasicSymbolic)
    @test symtype(result4) == Bool
    @test isa(result3, BasicSymbolic)
    result5 = in(x, reshape(1.0:4.0, 2, 2))
    @test isa(result5, BasicSymbolic)
    @test symtype(result5) == Bool

    @syms y::Float64
    for zerodim in (fill(1), reshape(1:1, ()))
        result_zerodim = in(x, zerodim)
        @test isa(result_zerodim, BasicSymbolic)
        @test symtype(result_zerodim) == Bool
        @test SymbolicUtils.operation(result_zerodim) === in
        @test isequal(substitute(result_zerodim, Dict(x => y)), in(y, zerodim))
        @test isequal(
            substitute(result_zerodim, Dict(x => 1.0); fold = Val(true)),
            Const{SymReal}(1.0 in zerodim)
        )
    end
    @test_throws ArgumentError Base.in(x, y)
    scalar_shaped_arr = Sym{SymReal}(:scalar_shaped_arr; type = Vector{Real}, shape = ShapeVecT())
    @test_throws ArgumentError Base.in(x, scalar_shaped_arr)
end

@testset "Symbol conversion" begin
    @syms x::Float64
    sym = Symbol(x)
    @test isa(sym, Symbol)
end

@testset "Fill" begin
    f1 = Fill(ShapeVecT((1:3,)))
    f2 = Fill(ShapeVecT((1:2, 1:4)))

    @testset "promote_symtype" begin
        @test promote_symtype(f1, Float64) == Array{Float64, 1}
        @test promote_symtype(f2, Int) == Array{Int, 2}
        @test promote_symtype(f1, Real) == Array{Real, 1}
    end

    @testset "promote_shape" begin
        @test promote_shape(f1, ShapeVecT()) == ShapeVecT((1:3,))
        @test promote_shape(f2, ShapeVecT()) == ShapeVecT((1:2, 1:4))
        @test promote_shape(f1, ShapeVecT((1:5,))) == ShapeVecT((1:3,))
    end

    @testset "symbolic expression" begin
        @syms x::Real
        expr = f1(x)
        @test symtype(expr) == Array{Real, 1}
        @test SymbolicUtils.shape(expr) == ShapeVecT((1:3,))
        @test SymbolicUtils.operation(expr) === f1
        @test isequal(SymbolicUtils.arguments(expr), [x])
    end
end

@testset "SymbolicRound promote_symtype" begin
    sr = SymbolicRound{Int, typeof(RoundNearest)}(RoundNearest)
    @test promote_symtype(sr, Float64) == Int
    @test promote_symtype(sr, Real) == Int

    sr2 = SymbolicRound{Float32, typeof(RoundDown)}(RoundDown)
    @test promote_symtype(sr2, Float64) == Float32
end

@testset "SymbolicRound promote_shape" begin
    sr = SymbolicRound{Int, typeof(RoundNearest)}(RoundNearest)
    @test promote_shape(sr, ShapeVecT()) == ShapeVecT()
    @test promote_shape(sr, ShapeVecT((1:3,))) == ShapeVecT((1:3,))
    @test promote_shape(sr, ShapeVecT((1:2, 1:4))) == ShapeVecT((1:2, 1:4))
end

@testset "Base.round on symbolic" begin
    @syms x::Float64

    expr = round(Int, x, RoundNearest)
    @test isa(expr, BasicSymbolic)
    @test symtype(expr) == Int
    @test isa(operation(expr), SymbolicRound{Int, typeof(RoundNearest)})
    @test isequal(arguments(expr), [x])

    expr_down = round(Int, x, RoundDown)
    @test isa(expr_down, BasicSymbolic)
    @test symtype(expr_down) == Int
    @test isa(operation(expr_down), SymbolicRound{Int, typeof(RoundDown)})

    expr_up = round(Float32, x, RoundUp)
    @test isa(expr_up, BasicSymbolic)
    @test symtype(expr_up) == Float32
end

@testset "Base.round on concrete value via SymbolicRound" begin
    sr = SymbolicRound{Int, typeof(RoundNearest)}(RoundNearest)
    @test sr(3.7) == 4
    @test sr(3.2) == 3

    sr_down = SymbolicRound{Int, typeof(RoundDown)}(RoundDown)
    @test sr_down(3.9) == 3
    @test sr_down(-3.1) == -4
end

@testset "Base.round printing" begin
    @syms x::Float64
    expr = round(Int, x, RoundNearest)
    str = string(expr)
    @test occursin("round", str)
    @test occursin("Int", str)
    @test occursin(string(x), str)
    @test occursin("Nearest", str)
end

@testset "promote_symtype and promote_shape for Returns" begin
    @test promote_symtype(Returns{Float64}, Vector{Float64}) == FnType{Tuple, Vector{Float64}, Nothing}
    @test promote_symtype(Returns{Int}, Matrix{Int}) == FnType{Tuple, Matrix{Int}, Nothing}
    @test promote_symtype(Returns{Nothing}, Int) == FnType{Tuple, Int, Nothing}

    sh1d = ShapeVecT((1:3,))
    sh2d = ShapeVecT((1:2, 1:4))
    @test promote_shape(Returns{Float64}, sh1d) === sh1d
    @test promote_shape(Returns{Float64}, sh2d) === sh2d
    @test promote_shape(Returns{Int}, Unknown(1)) == Unknown(1)
    @test promote_shape(Returns{Int}, Unknown(-1)) == Unknown(-1)
end

@testset "`ifelse` with array cases" begin
    @syms cond::Bool x[1:3] y[1:3] z[1:4]
    @test_throws ErrorException ifelse(cond, x, z)
    @test SymbolicUtils.shape(ifelse(cond, x, y)) == [1:3]
end

@testset "`promote_symtype`, `promote_shape` for `tuple`" begin
    @test SymbolicUtils.promote_symtype(tuple) == Tuple{}
    @test SymbolicUtils.promote_symtype(tuple, Real) == Tuple{Real}
    @test SymbolicUtils.promote_symtype(tuple, Real, Int) == Tuple{Real, Int}
    @test SymbolicUtils.promote_symtype(tuple, Float64, Float64, Int) == Tuple{Float64, Float64, Int}
    @test SymbolicUtils.promote_shape(tuple, Unknown(1), ShapeVecT((1:3, 1:3)), ShapeVecT()) == [1:3]
end


@testset "`Fill` with non-symbolic argument" begin
    f = Fill(ShapeVecT((1:3, 1:3)))
    @test f(1) == fill(1, 3, 3)
end

@testset "`promote_symtype` for `reshape`" begin
    @test SymbolicUtils.promote_symtype(reshape, Vector{Int}, Int, Int) === Matrix{Int}
    @test SymbolicUtils.promote_symtype(reshape, Vector{Real}, Int, Int, Int) === Array{Real, 3}
end

@testset "`sqrt` simplification rule" begin
    # exact results stay exact numbers, not symbolic expressions
    @test SymbolicUtils.unwrap_const(simplify(term(sqrt, 0))) === 0
    @test SymbolicUtils.unwrap_const(simplify(term(sqrt, 1))) === 1
    @test SymbolicUtils.unwrap_const(simplify(term(sqrt, 4))) === 2
    @test SymbolicUtils.unwrap_const(simplify(term(sqrt, 49))) === 7
    @test SymbolicUtils.unwrap_const(simplify(term(sqrt, 1024))) === 32
    @test SymbolicUtils.unwrap_const(simplify(term(sqrt, 9 // 4))) === 3 // 2

    # irrational results are unevaluated `sqrt` terms, never floats
    @test isequal(simplify(term(sqrt, 2)), term(sqrt, 2))
    @test isequal(simplify(term(sqrt, 3)), term(sqrt, 3))

    # the largest perfect square factor is pulled out of the radicand
    @test isequal(simplify(term(sqrt, 12)), simplify(2 * term(sqrt, 3)))
    @test isequal(simplify(term(sqrt, 8)), simplify(2 * term(sqrt, 2)))
    @test isequal(simplify(term(sqrt, 12 // 49)), simplify((2 // 7) * term(sqrt, 3)))
    @test isequal(simplify(term(sqrt, 1 // 3)), simplify((1 // 3) * term(sqrt, 3)))
    @test isequal(simplify(term(sqrt, 7 // 2)), simplify((1 // 2) * term(sqrt, 14)))

    # the value is the square root it claims to be
    fold(v) = let v = SymbolicUtils.unwrap_const(v)
        v isa Number ? float(v) :
            SymbolicUtils.operation(v)(map(fold, SymbolicUtils.arguments(v))...)
    end
    for x in (2, 3, 5, 8, 12, 1024, 12 // 49, 1 // 3, 7 // 2, 9 // 4)
        @test fold(simplify(term(sqrt, x))) ≈ sqrt(float(x))
    end

    # a radicand whose prime factors all lie beyond the trial division bound is
    # still correct, and found quickly
    p = 1_000_003
    @test SymbolicUtils.unwrap_const(simplify(term(sqrt, big(p)^2))) === p
    s, r = SymbolicUtils._split_perfect_square(big(p)^2 * 3)
    @test s^2 * r == big(p)^2 * 3

    # Negative arguments are not simplified by the rule, they stay un-evaluated
    @test isequal(simplify(term(sqrt, -1)), term(sqrt, -1))
    @test isequal(simplify(term(sqrt, -1 // 2)), term(sqrt, -1 // 2))
end

@testset "`hankelh1` and `hankelh2` promote to Complex" begin
    @syms x::Real xf::Float64 xf32::Float32 z::Complex{Real} n
    for f in (SymbolicUtils.SpecialFunctions.hankelh1, SymbolicUtils.SpecialFunctions.hankelh2)
        @test promote_symtype(f, Int, Real) === Complex{Real}
        @test promote_symtype(f, Real, Real) === Complex{Real}
        @test promote_symtype(f, Int, Float64) === Complex{Float64}
        @test promote_symtype(f, Int, Float32) === Complex{Float32}
        @test promote_symtype(f, Real, Complex{Real}) === Complex{Real}
        @test promote_symtype(f, Int, Complex{Float64}) === Complex{Float64}
        @test promote_symtype(f, Int, Complex{Int}) === Complex{Real}
        @test promote_symtype(f, Int, Number) === Complex{Real}
        @test symtype(f(0, x)) === Complex{Real}
        @test symtype(f(0, xf)) === Complex{Float64}
        @test symtype(f(0, xf32)) === Complex{Float32}
        @test symtype(f(0, z)) === Complex{Real}
        @test symtype(f(0, n)) === Complex{Real}
        @test !SymbolicUtils._iszero(imag(f(0, x)))
    end
end
