using SymbolicUtils: Sym, FnType, Term, Add, Mul, symtype, operation, arguments, issym, isterm, BasicSymbolic, term, basicsymbolic_to_polyvar, get_mul_coefficient, ACDict, Const, shape, ShapeVecT, ArgsT, isarrayop, query
using SymbolicUtils.Code: toexpr
using SymbolicUtils
using ConstructionBase: setproperties
import MultivariatePolynomials as MP
using Accessors: @reset
import SymbolicIndexingInterface as SII
using Test, ReferenceTests
import LinearAlgebra
using StaticArrays
using SparseArrays

include("utils.jl")

@testset "@syms" begin
    let
        @syms a b::Float64 f(::Real) g(p, h(q::Real))::Int

        @test issym(a) && symtype(a) == Number
        @test a.name === :a

        @test issym(b) && symtype(b) == Float64
        @test nameof(b) === :b

        @test issym(f)
        @test f.name === :f
        @test symtype(f) == FnType{Tuple{Real}, Number, Nothing}

        @test issym(g)
        @test g.name === :g
        @test symtype(g) == FnType{Tuple{Number, FnType{Tuple{Real}, Number, Nothing}}, Int, Nothing}

        @test isterm(f(b))
        @test symtype(f(b)) === Number
        @test_throws ErrorException f(a)

        @test isterm(g(b, f))
        @test_throws ErrorException g(b, a)

        @test symtype(g(b, f)) === Int

        # issue #91
        @syms h(a, b, c)
        @test isequal(h(1, 2, 3), h(1, 2, 3))

        @syms (f::typeof(max))(::Real, ::AbstractFloat)::Number a::Real
        @test issym(f)
        @test f.name == :f
        @test symtype(f) == FnType{Tuple{Real, AbstractFloat}, Number, typeof(max)}
        @test isterm(f(a, b))
        @test symtype(f(a, b)) == Number

        @syms g(p, (h::typeof(identity))(q::Real)::Number)::Number
        @test issym(g)
        @test g.name == :g
        @test symtype(g) == FnType{Tuple{Number, FnType{Tuple{Real}, Number, typeof(identity)}}, Number, Nothing}
        @test_throws "not a subtype of" g(a, f)
        @syms (f::typeof(identity))(::Real)::Number
        @test symtype(g(a, f)) == Number

        @syms a[1:2] b[1:2]::String c[1:2, 3:4] e::Vector{Int} g::Matrix{Int} i::Array{Int, 3} k(..)[1:2]::Int
        @test shape(a) == ShapeVecT([1:2])
        @test a.type == Vector{Number}
        @test shape(b) == ShapeVecT([1:2])
        @test b.type == Vector{String}
        @test shape(c) == ShapeVecT([1:2, 3:4])
        @test c.type == Matrix{Number}
        @test shape(e) == SymbolicUtils.Unknown(1)
        @test e.type == Vector{Int}
        @test shape(g) == SymbolicUtils.Unknown(2)
        @test g.type == Matrix{Int}
        @test shape(i) == SymbolicUtils.Unknown(3)
        @test i.type == Array{Int, 3}
        @test shape(k) == ShapeVecT([1:2])
        @test k.type == FnType{Tuple, Vector{Int}, Nothing}
    end
end

@testset "hashing" begin
    @syms a b f(x, y)
    @test hash(a) == hash(a)
    @test hash(a) != hash(b)
    @test hash(a + 1) == hash(a + 1)
    @test hash(sin(a + 1)) == hash(sin(a + 1))
    @test hash(f(1, a)) == hash(f(1, a))

    c = a
    g = f
    @syms a f(x, y)
    @test hash(a) == hash(c)
    @test hash(g(a, b)) == hash(f(a, b))
    @test hash(f(a, b)) == hash(f(c, b))
    @test hash(sin(a + 1)) == hash(sin(c + 1))

    ex = sin(a + 1)
    h = hash(ex, UInt(0))
    @test ex.hash[] == h
    ex1 = sin(a + 1)
    hash(asin(ex1), UInt(0))
    @test ex1.hash[] == h

    @testset "hash is same with and without hashconsing" begin
        @syms a b
        t1 = Term{SymReal}(+, [a, b])
        t2 = Term{SymReal}(+, [a, b]; unsafe = true)
        @test hash(t1) == hash(t2)
    end
end

struct Ctx1 end
struct Ctx2 end
struct Ctx3 end
struct Ctx4 end

# needs to be written like this to avoid a segfault on Julia 1.10
@info "Metadata test"
@syms a b c
for a in [a, sin(a), a + b, a * b, a^3]

    a′ = setmetadata(a, Ctx1, "meta_1")

    @test hasmetadata(a′, Ctx1)
    @test !hasmetadata(a′, Ctx2)

    a′ = setmetadata(a′, Ctx2, "meta_2")

    @test hasmetadata(a′, Ctx1)
    @test hasmetadata(a′, Ctx2)

    @test getmetadata(a′, Ctx1) == "meta_1"
    @test getmetadata(a′, Ctx2) == "meta_2"

    a′ = setmetadata(a′, Ctx3, "meta_3")
    a′ = setmetadata(a′, Ctx4, "meta_4")
    a′ = setmetadata(a′, Ctx3, "updated_3")
    @test getmetadata.(Ref(a′), (Ctx1, Ctx2, Ctx3, Ctx4)) ==
        ("meta_1", "meta_2", "updated_3", "meta_4")

    a′ = setmetadata(a′, Ctx2, "updated_2")
    @test getmetadata.(Ref(a′), (Ctx1, Ctx2, Ctx3, Ctx4)) ==
        ("meta_1", "updated_2", "updated_3", "meta_4")
end

# In substitute #283
#
@syms f(t) t
f = setmetadata(f(t), Ctx1, "yes")
hasmetadata(f, Ctx1) # true
newf = substitute(f, Dict(a => b)) # unrelated substitution
@test hasmetadata(newf, Ctx1)
@test getmetadata(newf, Ctx1) == "yes"


@test isequal(
    substitute(1 + sqrt(a), Dict(a => 2), fold = Val(false)),
    1 + term(sqrt, 2, type = Real)
)
@test unwrap_const(substitute(1 + sqrt(a), Dict(a => 2), fold = Val(true))) isa Float64
@info "Metadata test ends"

@testset "Base methods" begin
    @syms w::Complex{Real} z::Complex{Real} a::Real b::Real x
    @test isequal(w + z, Add{SymReal}(0, ACDict{SymReal}(w => 1, z => 1); type = Complex{Real}))
    @test isequal(z + a, Add{SymReal}(0, ACDict{SymReal}(z => 1, a => 1); type = Complex{Real}))
    @test isequal(a + b, Add{SymReal}(0, ACDict{SymReal}(a => 1, b => 1); type = Real))
    @test isequal(a + x, Add{SymReal}(0, ACDict{SymReal}(a => 1, x => 1); type = Number))
    @test isequal(a + z, Add{SymReal}(0, ACDict{SymReal}(a => 1, z => 1); type = Complex{Real}))

    foo(w, z, a, b) = 1.0
    SymbolicUtils.promote_symtype(::typeof(foo), args...) = Real
    @test SymbolicUtils._promote_symtype(foo, (w, z, a, b)) === Real

    # promote_symtype of identity
    @test isequal(Term{SymReal}(identity, [w]), Term{SymReal}(identity, [w]; type = Complex{Real}))
    @test isequal(+(w), w)
    @test isequal(+(a), a)

    @test isequal(rem2pi(a, RoundNearest), Term{SymReal}(rem2pi, [a, RoundNearest]; type = Real))

    # bool
    for f in [(==), (!=), (<=), (>=), (<)]
        @test isequal(f(a, 0), Term{SymReal}(f, [a, 0]; type = Bool))
        @test isequal(f(0, a), Term{SymReal}(f, [0, a]; type = Bool))
        @test isequal(f(a, a), Term{SymReal}(f, [a, a]; type = Bool))
    end

    @test symtype(ifelse(true, 4, 5)) == Int
    @test symtype(ifelse(a < 0, b, w)) == Complex{Real}
    @test SymbolicUtils.promote_symtype(ifelse, Bool, Int, Bool) == Int
    @test_throws MethodError w < 0
    @test isequal(w == 0, Term{SymReal}(==, [w, 0]; type = Bool))

    @syms x::Integer a::Integer
    @eqtest x // 5 == SymbolicUtils.Div{SymReal}(x, 5, false; type = Real)
    @eqtest (1 // 2 * x) / 5 == (1 // 10) * x
    @eqtest 5 // x == 5 / x
    @eqtest x // a == x / a

    # rename
    @reset x.name = :oof
    @test nameof(x) === :oof
end

@testset "array arithmetic" begin
    @syms a[1:2] a2[1:2] a3[2:3] b[1:3] c[1:2, 1:2] d::Vector{Number} d2::Vector{Number} e::Matrix{Number} f[1:2, 1:2, 1:2] g[1:3, 1:3] h q[1:2, 1:3] x y z

    @test_throws ErrorException BS[1, 2]
    # getindex
    @test BS{SymReal}[1, 2] isa Vector{BasicSymbolic{SymReal}}
    @test BS[1, a] isa Vector{BasicSymbolic{SymReal}}
    # typed_vcat
    @test BS{SymReal}[1; 2] isa Vector{BasicSymbolic{SymReal}}
    @test BS[1; a] isa Vector{BasicSymbolic{SymReal}}
    @test BS[1; 2; a] isa Vector{BasicSymbolic{SymReal}}
    @test BS[a; missing] isa Vector{BasicSymbolic{SymReal}}
    # typed_hcat
    @test BS{SymReal}[1 2] isa Matrix{BasicSymbolic{SymReal}}
    @test BS[1 a] isa Matrix{BasicSymbolic{SymReal}}
    @test BS[1 2 a] isa Matrix{BasicSymbolic{SymReal}}
    @test BS[a missing] isa Matrix{BasicSymbolic{SymReal}}
    # typed_hvcat
    @test BS{SymReal}[1 2; 3 4] isa Matrix{BasicSymbolic{SymReal}}
    @test BS[1 a; 3 4] isa Matrix{BasicSymbolic{SymReal}}
    @test BS[a missing; nothing :x] isa Matrix{BasicSymbolic{SymReal}}
    # typed_hvncat, ::Int
    @test BS{SymReal}[1;; 2] isa Matrix{BasicSymbolic{SymReal}}
    @test BS[1;; a] isa Matrix{BasicSymbolic{SymReal}}
    # typed_hvncat, ::Dims ::Bool
    @test BS{SymReal}[1; 2;; 3; 4] isa Matrix{BasicSymbolic{SymReal}}
    @test BS[1; a;; 3; 4] isa Matrix{BasicSymbolic{SymReal}}
    symvec = BS[h, x]
    symmat = BS[h x; y z]
    @test symvec isa Vector{BasicSymbolic{SymReal}}
    @test symmat isa Matrix{BasicSymbolic{SymReal}}
    var = Const{SymReal}(symvec)
    @test var isa BasicSymbolic{SymReal}
    @test isterm(var)
    @test isequal(arguments(var), Const{SymReal}.([(2,), h, x]))
    @test symtype(var) == Vector{Number}
    @test shape(var) == ShapeVecT((1:2,))
    var = Const{SymReal}(symmat)
    @test var isa BasicSymbolic{SymReal}
    @test isterm(var)
    @test isequal(arguments(var), Const{SymReal}.([(2, 2), h, y, x, z]))
    @test symtype(var) == Matrix{Number}
    @test shape(var) == ShapeVecT((1:2, 1:2))
    csymvec = Const{SymReal}(symvec)
    csymmat = Const{SymReal}(symmat)

    var = a + a2
    @test var.dict == ACDict{SymReal}(a => 1, a2 => 1)
    @test shape(var) == ShapeVecT([1:2])
    @test symtype(var) == Vector{Number}
    var = a + symvec
    @test var.dict == ACDict{SymReal}(a => 1, csymvec => 1)
    @test shape(var) == ShapeVecT([1:2])
    @test symtype(var) == Vector{Number}
    var = a + a3
    @test var.dict == ACDict{SymReal}(a => 1, a3 => 1)
    # result is always 1-indexed
    @test shape(var) == ShapeVecT([1:2])
    @test symtype(var) == Vector{Number}
    var = a + d
    @test var.dict == ACDict{SymReal}(a => 1, d => 1)
    # result retains known shape
    @test shape(var) == ShapeVecT([1:2])
    @test symtype(var) == Vector{Number}
    var = d + d2
    @test var.dict == ACDict{SymReal}(d => 1, d2 => 1)
    @test shape(var) == SymbolicUtils.Unknown(1)
    @test symtype(var) == Vector{Number}

    @test_throws ArgumentError a + b
    @test_throws ArgumentError a3 + b
    @test_throws ArgumentError symvec + b
    @test_throws ArgumentError a + c
    @test_throws ArgumentError a3 + c
    @test_throws ArgumentError symvec + c
    @test_throws ArgumentError a + e
    @test_throws ArgumentError a3 + e
    @test_throws ArgumentError symvec + e

    var = a + a
    @test isequal(arguments(var), ArgsT{SymReal}([Const{SymReal}(2), a]))
    @test var.f === *
    @test shape(var) == ShapeVecT([1:2])
    @test symtype(var) == Vector{Number}

    var = c * a
    @test isequal(arguments(var), ArgsT{SymReal}([c, a]))
    @test var.f === *
    @test shape(var) == ShapeVecT([1:2])
    @test symtype(var) == Vector{Number}

    var = c * symvec
    @test isequal(arguments(var), ArgsT{SymReal}([c, csymvec]))
    @test var.f === *
    @test shape(var) == ShapeVecT([1:2])
    @test symtype(var) == Vector{Number}

    var = symmat * a
    @test isequal(arguments(var), ArgsT{SymReal}([csymmat, a]))
    @test var.f === *
    @test shape(var) == ShapeVecT([1:2])
    @test symtype(var) == Vector{Number}

    var = 2 * c * h * c * im
    @test var.f === *
    @test isequal(arguments(var), ArgsT{SymReal}((2 * h * im, c^2)))
    @test shape(var) == ShapeVecT([1:2, 1:2])
    @test symtype(var) == Matrix{Number}
    var = var * a
    @test var.f === *
    @test isequal(arguments(var), ArgsT{SymReal}((2 * h * im, c^2, a)))
    @test shape(var) == ShapeVecT([1:2])
    @test symtype(var) == Vector{Number}

    var = c * e * c
    @test var.f === *
    @test isequal(arguments(var), ArgsT{SymReal}((c, e, c)))
    @test shape(var) == ShapeVecT([1:2, 1:2])
    @test symtype(var) == Matrix{Number}
    var = c * e
    @test var.f === *
    @test isequal(arguments(var), ArgsT{SymReal}((c, e)))
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Number}
    var = var * c
    @test var.f === *
    @test isequal(arguments(var), ArgsT{SymReal}((c, e, c)))
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Number}
    var = var * a
    @test var.f === *
    @test isequal(arguments(var), ArgsT{SymReal}((c, e, c, a)))
    @test shape(var) == SymbolicUtils.Unknown(1)
    @test symtype(var) == Vector{Number}

    var = c * e
    var = var * d
    @test var.f === *
    @test isequal(arguments(var), ArgsT{SymReal}((c, e, d)))
    @test shape(var) == SymbolicUtils.Unknown(1)
    @test symtype(var) == Vector{Number}

    var = e * a
    @test var.f === *
    @test isequal(arguments(var), ArgsT{SymReal}((e, a)))
    @test shape(var) == SymbolicUtils.Unknown(1)
    @test symtype(var) == Vector{Number}

    var = e * d
    @test var.f === *
    @test isequal(arguments(var), ArgsT{SymReal}((e, d)))
    @test shape(var) == SymbolicUtils.Unknown(1)
    @test symtype(var) == Vector{Number}

    var = c * c
    var = var * var
    @test var.f === ^
    @test isequal(var.args, ArgsT{SymReal}((c, Const{SymReal}(4))))
    @test shape(var) == ShapeVecT([1:2, 1:2])
    @test symtype(var) == Matrix{Number}

    @test unwrap_const(1^c) == LinearAlgebra.I(2)
    @test unwrap_const(1^e) == LinearAlgebra.I

    var = 2^c
    @test var.f === ^
    @test isequal(var.args, ArgsT{SymReal}((Const{SymReal}(2), c)))
    @test shape(var) == ShapeVecT([1:2, 1:2])
    @test symtype(var) == Matrix{Number}

    # we can't support this without committing type piracy
    @test_throws MethodError 2^symmat

    var = 2^e
    @test var.f === ^
    @test isequal(var.args, ArgsT{SymReal}((Const{SymReal}(2), e)))
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Number}

    var = c^2
    @test var.f === ^
    @test isequal(var.args, ArgsT{SymReal}((c, Const{SymReal}(2))))
    @test shape(var) == ShapeVecT([1:2, 1:2])
    @test symtype(var) == Matrix{Number}

    var = symmat^2
    @test var isa Matrix{BasicSymbolic{SymReal}}
    @test size(var) == size(symmat)

    var = e^2
    @test var.f === ^
    @test isequal(var.args, ArgsT{SymReal}((e, Const{SymReal}(2))))
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Number}

    var = h^c
    @test var.f === ^
    @test isequal(var.args, ArgsT{SymReal}((h, c)))
    @test shape(var) == ShapeVecT([1:2, 1:2])
    @test symtype(var) == Matrix{Number}

    var = h^symmat
    @test var.f === ^
    @test isequal(var.args, ArgsT{SymReal}((h, csymmat)))
    @test shape(var) == ShapeVecT([1:2, 1:2])
    @test symtype(var) == Matrix{Number}

    var = h^e
    @test var.f === ^
    @test isequal(var.args, ArgsT{SymReal}((h, e)))
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Number}

    var = c^h
    @test var.f === ^
    @test isequal(var.args, ArgsT{SymReal}((c, h)))
    @test shape(var) == ShapeVecT([1:2, 1:2])
    @test symtype(var) == Matrix{Number}

    var = symmat^h
    @test var.f === ^
    @test isequal(var.args, ArgsT{SymReal}((csymmat, h)))
    @test shape(var) == ShapeVecT([1:2, 1:2])
    @test symtype(var) == Matrix{Number}

    var = e^h
    @test var.f === ^
    @test isequal(var.args, ArgsT{SymReal}((e, h)))
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Number}

    @test_throws ArgumentError c * b
    @test_throws ArgumentError b * c
    @test_throws ArgumentError symmat * b
    @test_throws ArgumentError b * symmat
    @test_throws ArgumentError f * g
    @test_throws ArgumentError f * a
    @test_throws ArgumentError c * a * c
    @test_throws ArgumentError c * a * a
    @test_throws ArgumentError 2^a
    @test_throws ArgumentError 2^f
    @test_throws ArgumentError a^2
    @test_throws ArgumentError f^2
    @test_throws ArgumentError 2^d
    @test_throws ArgumentError d^2
    @test_throws ArgumentError q^2
    @test_throws ArgumentError 2^q

    @syms r[1:2, 1:2]::Real r2::Matrix{Real} i::Int j::Real

    var = r^2
    @test shape(var) == ShapeVecT((1:2, 1:2))
    @test symtype(var) == Matrix{Real}
    var = r^i
    @test shape(var) == ShapeVecT((1:2, 1:2))
    @test symtype(var) == Matrix{Real}
    var = r^2.4
    @test shape(var) == ShapeVecT((1:2, 1:2))
    @test symtype(var) == Matrix{Complex{Real}}
    var = r^h
    @test shape(var) == ShapeVecT((1:2, 1:2))
    @test symtype(var) == Matrix{Number}
    var = r^j
    @test shape(var) == ShapeVecT((1:2, 1:2))
    @test symtype(var) == Matrix{Complex{Real}}

    var = r2^2
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Real}
    var = r2^i
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Real}
    var = r2^2.4
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Complex{Real}}
    var = r2^h
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Number}
    var = r2^j
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Complex{Real}}

    # FSLASH
    # * / Scalar
    var = a / h
    @test shape(var) == shape(a)
    @test symtype(var) == symtype(a)
    var = symvec / h
    @test shape(var) == shape(symvec)
    @test symtype(var) == symtype(csymvec)
    var = a3 / h
    @test shape(var) == shape(a3)
    @test symtype(var) == symtype(a3)
    var = c / h
    @test shape(var) == shape(c)
    @test symtype(var) == symtype(c)
    var = symmat / h
    @test shape(var) == shape(symmat)
    @test symtype(var) == symtype(csymmat)
    var = d / h
    @test shape(var) == shape(d)
    @test symtype(var) == symtype(d)
    var = f / h
    @test shape(var) == shape(f)
    @test symtype(var) == symtype(f)

    # Scalar / Vector
    var = h / a
    @test shape(var) == ShapeVecT((1:1, 1:2))
    @test symtype(var) == Matrix{Number}
    var = h / symvec
    @test shape(var) == ShapeVecT((1:1, 1:2))
    @test symtype(var) == Matrix{Number}
    var = h / a3
    @test shape(var) == ShapeVecT((1:1, 2:3))
    @test symtype(var) == Matrix{Number}
    var = h / d
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Number}
    # Scalar / Array
    @test_throws ArgumentError h / c
    @test_throws ArgumentError h / symmat
    @test_throws ArgumentError h / e
    @test_throws ArgumentError h / f

    # Vector / Vector
    var = a / a
    @test shape(var) == ShapeVecT((1:2, 1:2))
    @test symtype(var) == Matrix{Number}
    var = a / symvec
    @test shape(var) == ShapeVecT((1:2, 1:2))
    @test symtype(var) == Matrix{Number}
    var = a / a3
    @test shape(var) == ShapeVecT((1:2, 2:3))
    @test symtype(var) == Matrix{Number}
    var = a3 / a
    @test shape(var) == ShapeVecT((2:3, 1:2))
    @test symtype(var) == Matrix{Number}
    var = a3 / symvec
    @test shape(var) == ShapeVecT((2:3, 1:2))
    @test symtype(var) == Matrix{Number}
    var = a3 / b
    @test shape(var) == ShapeVecT((2:3, 1:3))
    @test symtype(var) == Matrix{Number}
    var = a / d
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Number}
    var = d / a
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Number}

    @syms cmat[1:3, 1:1] cmat2::Matrix{Number}
    # Vector / Matrix
    var = a / cmat
    @test shape(var) == ShapeVecT((1:2, 1:3))
    @test symtype(var) == Matrix{Number}
    var = symvec / cmat
    @test shape(var) == ShapeVecT((1:2, 1:3))
    @test symtype(var) == Matrix{Number}
    var = a3 / cmat
    @test shape(var) == ShapeVecT((2:3, 1:3))
    @test symtype(var) == Matrix{Number}
    var = d / cmat
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Number}
    var = a / cmat2
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Number}
    var = symvec / cmat2
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Number}
    var = a3 / cmat2
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Number}
    var = d / cmat2
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Number}
    @test_throws ArgumentError a / c
    @test_throws ArgumentError a3 / c
    @test_throws ArgumentError symvec / c
    @test_throws ArgumentError a / symmat

    # Matrix / Vector
    @test_throws ArgumentError c / a
    @test_throws ArgumentError c / a3
    @test_throws ArgumentError e / a
    @test_throws ArgumentError e / a3
    @test_throws ArgumentError c / d
    @test_throws ArgumentError e / d
    @test_throws ArgumentError symmat / a
    @test_throws ArgumentError c / symvec

    # Matrix / Matrix
    var = c / c
    @test shape(var) == ShapeVecT((1:2, 1:2))
    @test symtype(var) == Matrix{Number}
    var = c / symmat
    @test shape(var) == ShapeVecT((1:2, 1:2))
    @test symtype(var) == Matrix{Number}
    var = symmat / c
    @test shape(var) == ShapeVecT((1:2, 1:2))
    @test symtype(var) == Matrix{Number}
    var = g / q
    @test shape(var) == ShapeVecT((1:3, 1:2))
    @test symtype(var) == Matrix{Number}
    var = q / g
    @test shape(var) == ShapeVecT((1:2, 1:3))
    @test symtype(var) == Matrix{Number}
    var = c / e
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Number}
    var = e / c
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Number}
    @test_throws ArgumentError c / g
    @test_throws ArgumentError g / c
    @test_throws ArgumentError symmat / g
    @test_throws ArgumentError g / symmat

    # BSLASH
    # Scalar \ *
    var = h \ a
    @test shape(var) == ShapeVecT((1:2,))
    @test symtype(var) == Vector{Number}
    var = h \ symvec
    @test shape(var) == ShapeVecT((1:2,))
    @test symtype(var) == Vector{Number}
    var = h \ a3
    @test shape(var) == ShapeVecT((2:3,))
    @test symtype(var) == Vector{Number}
    var = h \ c
    @test shape(var) == ShapeVecT((1:2, 1:2))
    @test symtype(var) == Matrix{Number}
    var = h \ symmat
    @test shape(var) == ShapeVecT((1:2, 1:2))
    @test symtype(var) == Matrix{Number}
    var = h \ q
    @test shape(var) == ShapeVecT((1:2, 1:3))
    @test symtype(var) == Matrix{Number}
    var = h \ f
    @test shape(var) == ShapeVecT((1:2, 1:2, 1:2))
    @test symtype(var) == Array{Number, 3}
    var = h \ d
    @test shape(var) == SymbolicUtils.Unknown(1)
    @test symtype(var) == Vector{Number}
    var = h \ e
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Number}

    # Vector \ Scalar
    @test_throws ArgumentError a \ h
    @test_throws ArgumentError symvec \ h
    @test_throws ArgumentError a3 \ h
    @test_throws ArgumentError d \ h

    # Vector \ Vector
    var = a \ a
    @test shape(var) == ShapeVecT()
    @test symtype(var) == Number
    var = a \ symvec
    @test shape(var) == ShapeVecT()
    @test symtype(var) == Number
    var = a \ a3
    @test shape(var) == ShapeVecT()
    @test symtype(var) == Number
    var = a3 \ a
    @test shape(var) == ShapeVecT()
    @test symtype(var) == Number
    var = symvec \ a
    @test shape(var) == ShapeVecT()
    @test symtype(var) == Number
    var = a \ d
    @test shape(var) == ShapeVecT()
    @test symtype(var) == Number
    var = d \ a
    @test shape(var) == ShapeVecT()
    @test symtype(var) == Number
    var = d \ d
    @test shape(var) == ShapeVecT()
    @test symtype(var) == Number
    @test_throws ArgumentError b \ a
    @test_throws ArgumentError a \ b
    @test_throws ArgumentError b \ symvec
    @test_throws ArgumentError symvec \ b

    # Vector \ Matrix
    var = a \ c
    @test shape(var) == ShapeVecT((1:1, 1:2))
    @test symtype(var) == Matrix{Number}
    var = symvec \ c
    @test shape(var) == ShapeVecT((1:1, 1:2))
    @test symtype(var) == Matrix{Number}
    var = a \ symmat
    @test shape(var) == ShapeVecT((1:1, 1:2))
    @test symtype(var) == Matrix{Number}
    var = a3 \ c
    @test shape(var) == ShapeVecT((1:1, 1:2))
    @test symtype(var) == Matrix{Number}
    var = d \ c
    @test shape(var) == ShapeVecT((1:1, 1:2))
    @test symtype(var) == Matrix{Number}
    var = a \ e
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Number}
    var = d \ e
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Number}
    @test_throws ArgumentError a \ g
    @test_throws ArgumentError a3 \ g
    @test_throws ArgumentError symvec \ g

    # Matrix \ Scalar
    @test_throws ArgumentError c \ h
    @test_throws ArgumentError e \ h
    @test_throws ArgumentError symmat \ h

    # Matrix \ Vector
    var = c \ a
    @test shape(var) == ShapeVecT((1:2,))
    @test symtype(var) == Vector{Number}
    var = c \ symvec
    @test shape(var) == ShapeVecT((1:2,))
    @test symtype(var) == Vector{Number}
    var = symmat \ a
    @test shape(var) == ShapeVecT((1:2,))
    @test symtype(var) == Vector{Number}
    var = c \ a3
    @test shape(var) == ShapeVecT((1:2,))
    @test symtype(var) == Vector{Number}
    var = c \ d
    @test shape(var) == ShapeVecT((1:2,))
    @test symtype(var) == Vector{Number}
    var = e \ a
    @test shape(var) == SymbolicUtils.Unknown(1)
    @test symtype(var) == Vector{Number}
    var = e \ d
    @test shape(var) == SymbolicUtils.Unknown(1)
    @test symtype(var) == Vector{Number}
    @test_throws ArgumentError c \ b

    # Matrix \ Matrix
    var = c \ c
    @test shape(var) == ShapeVecT((1:2, 1:2))
    @test symtype(var) == Matrix{Number}
    var = c \ symmat
    @test shape(var) == ShapeVecT((1:2, 1:2))
    @test symtype(var) == Matrix{Number}
    var = symmat \ c
    @test shape(var) == ShapeVecT((1:2, 1:2))
    @test symtype(var) == Matrix{Number}
    var = c \ e
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Number}
    var = e \ c
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Number}
    var = e \ e
    @test shape(var) == SymbolicUtils.Unknown(2)
    @test symtype(var) == Matrix{Number}
    var = c \ q
    @test shape(var) == ShapeVecT((1:2, 1:3))
    @test symtype(var) == Matrix{Number}
    var = q \ c
    @test shape(var) == ShapeVecT((1:3, 1:2))
    @test symtype(var) == Matrix{Number}
    @test_throws ArgumentError c \ g
    @test_throws ArgumentError g \ c
end

@testset "Symbolic getindex" begin
    @syms a b[1:4] c[1:4, 1:4] e::Vector{Number} f::Matrix{Number}
    @syms ii::Integer i[1:2]::Int32 j[2:3]::Int k::Vector{Int} l[1:2, 1:2]::Int m

    csymvec = Const{SymReal}([a, m, a, m])
    csymmat = Const{SymReal}([a m a m; m a m a; a m a m; m a m a])
    @testset "$x - $(shape(x))" for x in [b, e, csymvec]
        @testset "idx = $idx" for idx in [2, ii]
            var = x[idx]
            @test symtype(var) == Number
            @test shape(var) == ShapeVecT()
        end

        @testset "idx = $idx" for idx in [1:2, 3:4, i, j]
            var = x[idx]
            @test symtype(var) == Vector{Number}
            @test shape(var) == ShapeVecT((1:2,))
        end

        if shape(x) isa SymbolicUtils.Unknown
            @test_throws ArgumentError x[:]
        else
            var = x[:]
            @test symtype(var) == Vector{Number}
            @test shape(var) == ShapeVecT((1:4,))
        end

        if isequal(x, csymvec)
            @test_throws BoundsError x[]
            @test_throws BoundsError x[1, 2]
        else
            @test_throws ArgumentError x[]
            @test_throws ArgumentError x[1, 2]
            @test_throws MethodError x[[1 2; 3 4]]
        end
        @test_throws ArgumentError x[k]
        @test_throws ArgumentError x[l]
        @test_throws ArgumentError x[m]
    end
    @testset "$x - $(shape(x))" for x in [c, f, csymmat]
        scalidxs = [ii, 3]
        @testset "idx = $idx" for idx in Iterators.product(scalidxs, scalidxs)
            var = x[idx...]
            @test symtype(var) == Number
            @test shape(var) == ShapeVecT()
        end
        arridxs = [1:2, 3:4, i, j]
        @testset "idx = $idx" for idx in Iterators.product(arridxs, arridxs)
            var = x[idx...]
            @test symtype(var) == Matrix{Number}
            @test shape(var) == ShapeVecT((1:2, 1:2))
        end

        @testset "idx = $idx" for idx in Iterators.product(scalidxs, arridxs)
            var = x[idx...]
            @test symtype(var) == Vector{Number}
            @test shape(var) == ShapeVecT((1:2,))
        end
        @testset "idx = $idx" for idx in Iterators.product(arridxs, scalidxs)
            var = x[idx...]
            @test symtype(var) == Vector{Number}
            @test shape(var) == ShapeVecT((1:2,))
        end

        if shape(x) isa SymbolicUtils.Unknown
            @test_throws ArgumentError x[:, :]
            @test_throws ArgumentError x[1, :]
            @test_throws ArgumentError x[:, 1]
        else
            var = x[:, :]
            @test symtype(var) == Matrix{Number}
            @test shape(var) == ShapeVecT((1:4, 1:4))
            @testset "idx = ($idx, :)" for idx in scalidxs
                var = x[idx, :]
                @test symtype(var) == Vector{Number}
                @test shape(var) == ShapeVecT((1:4,))
                var = x[:, idx]
                @test symtype(var) == Vector{Number}
                @test shape(var) == ShapeVecT((1:4,))
            end
            @testset "idx = ($idx, :)" for idx in arridxs
                var = x[idx, :]
                @test symtype(var) == Matrix{Number}
                @test shape(var) == ShapeVecT((1:2, 1:4))
                var = x[:, idx]
                @test symtype(var) == Matrix{Number}
                @test shape(var) == ShapeVecT((1:4, 1:2))
            end
        end
        if isequal(x, csymmat)
            @test_throws BoundsError x[]
        else
            @test_throws ArgumentError x[]
            @test_throws MethodError x[[1 2; 3 4], 1]
            @test_throws ArgumentError x[1]
        end
        @test_throws ArgumentError x[k, 1]
        @test_throws ArgumentError x[l, 1]
        @test_throws ArgumentError x[m, 1]
    end
end

@testset "sum(transpose(broadcast(exp, x))) with symbolic indices (#1149)" begin
    @syms nv[1:3]
    # sum/mapreduce indexes transpose(broadcast(...)) with a symbolic first index;
    # __stable_getindex must not treat `idxs[1] == 1` as a boolean when idxs[1] is symbolic.
    result = sum(transpose(broadcast(exp, nv)))
    @test result isa BasicSymbolic
end

@testset "err test" begin
    @syms t()
    @test_throws ErrorException t(2)
end

@testset "substitute" begin
    @syms a b
    @test unwrap_const(substitute(a, Dict(a => 1))) == 1
    @test isequal(substitute(sin(a + b), Dict(a => 1)), sin(b + 1))
    @test unwrap_const(substitute(a + b, Dict(a => 1, b => 3))) == 4
    @test unwrap_const(substitute(exp(a), Dict(a => 2); fold = Val(true))) ≈ exp(2)
end

struct ArrayFoldLabel
    text::String
end

Base.promote_rule(::Type{ArrayFoldLabel}, ::Type{String}) = ArrayFoldLabel
Base.promote_rule(::Type{ArrayFoldLabel}, ::Type{Symbol}) = ArrayFoldLabel
Base.convert(::Type{ArrayFoldLabel}, s::String) = ArrayFoldLabel(s)
Base.convert(::Type{ArrayFoldLabel}, s::Symbol) = ArrayFoldLabel(String(s))
Base.isequal(a::ArrayFoldLabel, b::ArrayFoldLabel) = isequal(a.text, b.text)
Base.hash(a::ArrayFoldLabel, h::UInt) = hash(a.text, h)

@testset "Folding arrays preserves native promotion order" begin
    @syms x::Any
    label = ArrayFoldLabel("first")
    short = Any["name", :last, x]
    large = reshape(Any[i == 1 ? x : iseven(i) ? "name" : :last for i in 1:1100], 22, 50)
    for inputs in (reshape(Any[], 0, 2), fill(x), short, reverse(short), large, reverse(large))
        values = Any[value === x ? label : value for value in inputs]
        expected = reshape([values...], size(inputs))
        expr = Const{SymReal}(inputs)
        result = unwrap_const(@inferred substitute(expr, x => label; fold = Val(true)))
        @test size(result) == size(expected)
        @test eltype(result) === eltype(expected)
        @test isequal(result, expected)
    end
end

# Count rule lookups without replacing the default substitution filter.
struct CountingSubstitutionDict{K, V} <: AbstractDict{K, V}
    dict::Dict{K, V}
    lookups::Base.RefValue{Int}
end
Base.length(d::CountingSubstitutionDict) = length(d.dict)
Base.iterate(d::CountingSubstitutionDict, state...) = iterate(d.dict, state...)
Base.haskey(::CountingSubstitutionDict, key) = error("Use get to look up a substitution rule")
function Base.get(d::CountingSubstitutionDict, key, default)
    d.lookups[] += 1
    return get(d.dict, key, default)
end

@testset "`substitute` with untyped rules caches shared subexpressions" begin
    for T in (SymReal, SafeReal, TreeReal)
        a, b, c = Sym{T}(:a; type = Number), Sym{T}(:b; type = Number), Sym{T}(:c; type = Number)
        for fold in (Val(false), Val(true)), filterer in (
                    SymbolicUtils.default_substitute_filter,
                    ex -> SymbolicUtils.default_substitute_filter(ex),
                )
            counts = Int[]
            for depth in (4, 8)
                ex, expected = a, b
                for _ in 1:depth
                    ex = Term{T}(sin, [ex]) * Term{T}(cos, [ex]) + c
                    expected = Term{T}(sin, [expected]) * Term{T}(cos, [expected]) + c
                end
                rules = CountingSubstitutionDict(Dict{Any, Any}(a => b), Ref(0))
                @test isequal(substitute(ex, rules; fold, filterer), expected)
                @test isequal(substitute(ex, Dict(a => b); fold, filterer), expected)
                push!(counts, rules.lookups[])
            end
            # Doubling the depth must grow with the distinct nodes, not the expanded tree.
            @test 0 < counts[1] < counts[2] <= 2 * counts[1]
        end
    end
end

@testset "Grouped roots use the substitution rules" begin
    @syms x y
    root = sqrt(x * y)
    at(ex, rules...) = unwrap_const(substitute(ex, Dict{Any, Any}(x => 4, y => 9, rules...); fold = Val(true)))
    @test at(root, sqrt => identity) == 36
    @test at(root, (*) => (+)) == sqrt(13)
    @test at(sqrt(x^2 * y), Const{SymReal}(2) => 3) == 24
    @test at(sqrt(x^2 * y), (^) => (+)) == sqrt(54)
    @test at(sqrt(2x * y), Const{SymReal}(2) => 3) == sqrt(108)
    @test at(sqrt(x^2 * y), x^2 => 25) == 15
    @test at(root, x * y => 25) == 5
    @test unwrap_const(substitute(root, Dict{Any, Any}(x => missing, y => 1); fold = Val(true))) === missing
    @test isequal(substitute(root, Dict(x => 4, y => 9)), term(sqrt, 36))
    rules = CountingSubstitutionDict(Dict{Any, Any}(x => 4, y => 9), Ref(0))
    result = substitute((x * y)^(1 // 2), rules)
    @test iscall(result)
    @test unwrap_const(SymbolicUtils.evaluate(result)) == 6
end

@testset "Uncached substitution visits nested exponents once" begin
    @syms x y u
    expr = y
    depth = 16
    for _ in 1:depth
        expr = x^expr
    end
    rules = CountingSubstitutionDict(Dict{Any, Any}(u => 1), Ref(0))
    @test isequal(only(substitute([expr], rules)), expr)
    @test rules.lookups[] == 3depth + 1
    @test isequal(only(substitute([expr], Dict(u => 1))), expr)
    @test isequal(substitute(expr, rules), expr)
end

@testset "query" begin
    @syms a b c
    @test query(isequal(a), a + b)
    @test !query(isequal(sin(a)), a + b + c)
    @test query(isequal(sin(a)), a * b + c + sin(a^2 * sin(a)))
    @test query(isequal(Const{SymReal}(0.01)), 0.01^a)
    @test !query(isequal(Const{SymReal}(0.01)), a * b * c)
end

@testset "printing" begin
    @syms a b c
    @test repr(a + b) == "a + b"
    @test repr(-a) == "-a"
    @test repr(term(-, a; type = Real)) == "-a"
    @test repr(-a + 3) == "3 - a"
    @test repr(-(a + b)) == "-a - b"
    @test repr((2a)^(-2a)) == "(2a)^(-2a)"
    @test repr(1 / 2a) == "1 / (2a)"
    @test repr(2 / (2 * a)) == "1 / a"
    @test repr(Term{SymReal}(*, [1, 1])) == "1"
    @test repr(Term{SymReal}(*, [2, 1])) == "2*1"
    @test repr((a + b) - (b + c)) == "a - c"
    @test repr(a + -1 * (b + c)) == "a - b - c"
    @test repr(a + -1 * b) == "a - b"
    @test repr(-1^a) == "-(1^a)"
    @test repr((-1)^a) == "(-1)^a"

    struct PrintCtx end
    function SymbolicUtils.show_metadata(io::IO, x::SymbolicUtils.BasicSymbolic, ::Type{PrintCtx}, val)
        print(io, "CTX(", val, "):")
        SymbolicUtils.show_plain(io, x)
        return true
    end
    expr = SymbolicUtils.setmetadata(a + b, PrintCtx, "sum")
    @test repr(expr) == "CTX(sum):a + b"
end

@testset "polynomial printing" begin
    @syms a b c x[1:3]
    @test repr(b + a) == "a + b"
    @test repr(b - a) == "-a + b"
    @test repr(2a + 1 + 3a^2) == "1 + 2a + 3(a^2)"
    @test repr(2a + 1 + 3a^2 + 2b + 3b^2 + 4a * b) == "1 + 2a + 2b + 3(a^2) + 4a*b + 3(b^2)"

    @syms a b[1:3] c d[1:3]
    _get(x, i) = term(getindex, x, i, type = Number)
    b1, b3, d1, d2 = _get(b, 1), _get(b, 3), _get(d, 1), _get(d, 2)
    @test repr(a + b3 + b1 + d2 + c) == "a + b[1] + b[3] + c + d[2]"
    @test repr(expand((c + b3 - d1)^3)) == "b[3]^3 + 3(b[3]^2)*c - 3(b[3]^2)*d[1] + 3b[3]*(c^2) - 6b[3]*c*d[1] + 3b[3]*(d[1]^2) + c^3 - 3(c^2)*d[1] + 3c*(d[1]^2) - (d[1]^3)"
    # test negative powers sorting
    @test repr((b3^2)^(-2) + a^(-3) + (c * d1)^(-2)) == "1 / (a^3) + 1 / (b[3]^4) + 1 / ((c^2)*(d[1]^2))"

    # test that the "x^2 + y^-1 + sin(a)^3.5 + 2t + 1//1" expression from Symbolics.jl/build_targets.jl is properly sorted
    @syms x1 y1 a1 t1
    @test repr(x1^2 + y1^-1 + sin(a1)^3.5 + 2t1 + 1 // 1) == "(1//1) + 2t1 + 1 / y1 + x1^2 + sin(a1)^3.5"
end

@testset "inspect" begin
    @syms x y z
    y = SymbolicUtils.setmetadata(y, Integer, 42) # Set some metadata
    ex = z * (2x + 3y + 1)^2 / (z + 2x)
    @test_reference "inspect_output/ex.txt" sprint(io -> SymbolicUtils.inspect(io, ex))
    @test_reference "inspect_output/ex-md.txt" sprint(io -> SymbolicUtils.inspect(io, ex, metadata = true))
    @test_reference "inspect_output/ex-nohint.txt" sprint(io -> SymbolicUtils.inspect(io, ex, hint = false))
    @test unwrap_const(SymbolicUtils.pluck(ex, 12)) == 2
    @test_reference "inspect_output/sub10.txt" sprint(io -> SymbolicUtils.inspect(io, SymbolicUtils.pluck(ex, 9)))
    @test_reference "inspect_output/sub14.txt" sprint(io -> SymbolicUtils.inspect(io, SymbolicUtils.pluck(ex, 14)))
end

@testset "maketerm" begin
    @syms a b c
    t = SymbolicUtils.maketerm(typeof(b + c), +, [a, (b + c)], nothing)
    @test isequal(t.dict, ACDict{SymReal}(a => 1, b => 1, c => 1))
    @test isequal(SymbolicUtils.maketerm(typeof(b^2), ^, [b^2, 3], nothing), b^6)

    # test that maketerm doesn't hard-code BasicSymbolic subtype
    # and is consistent with BasicSymbolic arithmetic operations
    @test isequal(SymbolicUtils.maketerm(typeof(a / b), *, [a / b, c], nothing), (a / b) * c)
    @test isequal(SymbolicUtils.maketerm(typeof(a * b), *, [0, c], nothing), Const{SymReal}(0))
    @test isequal(SymbolicUtils.maketerm(typeof(a^b), ^, [a * b, 3], nothing), (a * b)^3)

    # test that maketerm sets metadata correctly
    metadata = Base.ImmutableDict{DataType, Any}(Ctx1, "meta_1")
    metadata2 = Base.ImmutableDict{DataType, Any}(Ctx2, "meta_2")

    d = b * c
    @reset d.metadata = metadata2

    s = SymbolicUtils.maketerm(typeof(a + d), +, [a, d], metadata)
    args = arguments(s)
    idx = findfirst(isequal(d), args)
    @test getmetadata(args[idx], Ctx2) == "meta_2"
    @test hasmetadata(s, Ctx1)
    @test getmetadata(s, Ctx1) == "meta_1"

    s = SymbolicUtils.maketerm(typeof(a * d), *, [a, d], metadata)
    @test hasmetadata(s, Ctx1)
    @test getmetadata(s, Ctx1) == "meta_1"

    s = SymbolicUtils.maketerm(typeof(a^b), ^, [a * b, 3], metadata)
    @test !hasmetadata(s, Ctx1)

    s = SymbolicUtils.maketerm(typeof(a^b), *, [a * b, 3], metadata)
    @test hasmetadata(s, Ctx1)
    @test getmetadata(s, Ctx1) == "meta_1"

    # Correct symtype propagation
    ref_expr = a * b
    @test symtype(ref_expr) == Number
    new_expr = SymbolicUtils.maketerm(typeof(ref_expr), (==), [a, b], nothing)
    @test symtype(new_expr) == Bool

    # Doesn't know return type, promoted symtype is Any
    foo(x, y) = x^2 + x
    new_expr = SymbolicUtils.maketerm(typeof(ref_expr), foo, [a, b], nothing)
    @test symtype(new_expr) == Any
    new_expr = SymbolicUtils.maketerm(typeof(ref_expr), foo, [a, b], nothing; type = Number)
    @test symtype(new_expr) == Number

    # Promoted symtype is a subtype of referred
    @syms x::Int y::Int
    new_expr = SymbolicUtils.maketerm(typeof(ref_expr), (+), [x, y], nothing)
    @test symtype(new_expr) == Int

    # Check that the Array type does not get changed to AbstractArray
    new_expr = SymbolicUtils.maketerm(
        SymbolicUtils.BasicSymbolic{SymReal}, sin, [1.0, 2.0], nothing; type = Vector{Float64}
    )
    @test symtype(new_expr) == Vector{Float64}
end

toterm(t) = Term{vartype(t)}(operation(t), sorted_arguments(t); type = symtype(t))

@testset "diffs" begin
    @syms a b c
    @test isequal(toterm(-1c), Term{SymReal}(*, [-1, c]; type = Number))
    @test isequal(toterm(-1(a + b)), Term{SymReal}(+, [-a, -b]; type = Number))
    @test isequal(toterm((a + b) - (b + c)), Term{SymReal}(+, [a, -c]; type = Number))
end

@testset "hash" begin
    @syms a b
    # Cache is keyed on hash(x, UInt(0)). Julia 1.13+ `hash(x)` mixes a
    # process-wide seed, so it is intentionally not identical to hash(x, UInt(0)).
    h0 = hash(a + b, UInt(0))
    @test h0 === hash(a + b, UInt(0))
    @test hash(a + b, UInt(2)) !== h0
end

@testset "methoderror" begin
    @syms a::Any b::Any

    @test_throws MethodError a * b
    @test_throws MethodError a + b
end

@testset "canonical form" begin
    @syms a b c
    for x in [a, a * b, a^2, sin(a)]
        @test isequal(x * 1, x)
        @test x * 0 === Const{SymReal}(0)
        @test isequal(x + 0, x)
        @test isequal(x + x, 2x)
        @test isequal(x + 2x, 3x)
        @test unwrap_const(x - x) === 0
        @test isequal(-x, -1x)
        @test isequal(x^1, x)
        @test isequal(unwrap_const((x^-1) * inv(x^-1)), 1)
    end
end

# Helpers for the Issue#1079 regression test below.
has_float64(x) = begin
    x isa AbstractFloat && return true
    x isa SymbolicUtils.BasicSymbolic || return false
    if SymbolicUtils.iscall(x)
        return any(has_float64, SymbolicUtils.arguments(x))
    end
    return SymbolicUtils.unwrap_const(x) isa AbstractFloat
end

eval_num(x) = begin
    x isa SymbolicUtils.BasicSymbolic || return Float64(x)
    if !SymbolicUtils.iscall(x)
        return Float64(SymbolicUtils.unwrap_const(x))
    end
    op = SymbolicUtils.operation(x)
    args = SymbolicUtils.arguments(x)
    op === (+) && return sum(eval_num, args)
    op === (*) && return prod(eval_num, args)
    op === (^) && return eval_num(args[1])^eval_num(args[2])
    op === (sqrt) && return sqrt(eval_num(args[1]))
    return Float64(SymbolicUtils.unwrap_const(x))
end

@testset "Issue#1079: simplify preserves exact sqrt terms" begin
    @syms x y
    s = term(sqrt, 2)
    # `simplify` must not fold exact `sqrt` terms into `Float64`.
    @test unwrap_const(simplify(s^2)) === 2
    @test unwrap_const(simplify(s^4)) === 4
    @test unwrap_const(simplify(s * s)) === 2
    @test isequal(simplify(2s), 2s)
    @test !has_float64(simplify((s * term(sqrt, 3))^2))
    # Odd powers already stayed symbolic; keep them exact.
    @test isequal(simplify(s^3), s^3)
    # Cases that already worked must remain exact.
    @test iszero(unwrap_const(simplify(s - s)))
    @test isone(unwrap_const(simplify(s / s)))
    # Fractional powers of symbolic radicands preserve their exact identities.
    @test isequal(sqrt(x)^(2 // 3), x^(1 // 3))
    @test unwrap_const(simplify(cbrt(x)^(3 // 2) - sqrt(x))) === 0
    @test unwrap_const(simplify(sqrt(x)^(2 // 3) - x^(1 // 3))) === 0
    @test unwrap_const(simplify(sqrt(x)^(4 // 3) - x^(2 // 3))) === 0
    @test unwrap_const(simplify(sqrt(x + y)^(2 // 3) - (x + y)^(1 // 3))) === 0
    # The results are mathematically equal to the inputs (checked numerically).
    for e in (2s, s^2, s^4, s * s, (s * term(sqrt, 3))^2)
        @test isapprox(eval_num(simplify(e)), eval_num(e))
    end
end

@testset "isequal" begin
    @syms a b c
    @test isequal(a + b, a + b + 0.01 - 0.01)
    @test isequal(a + NaN, a + NaN)

    @test !isequal(a, missing)
    @test !isequal(missing, b)

    a1 = setmetadata(a, Ctx1, "meta_1")
    a2 = setmetadata(a, Ctx1, "meta_1")
    a3 = setmetadata(a, Ctx2, "meta_2")
    SymbolicUtils.@manually_scope SymbolicUtils.COMPARE_FULL => true begin
        @test !isequal(a, a1)
        @test isequal(a1, a2)
        @test !isequal(a1, a3)
    end
end

@testset "subtyping" begin
    T = FnType{Tuple{T, S, Int} where {T, S}, Real, Nothing}
    s = Sym{SymReal}(:t; type = T)
    @syms a b c::Int
    @test isequal(arguments(s(a, b, c)), [a, b, c])
end

@testset "div" begin
    @syms x y::Real vartype = SafeReal
    @test issym((2x / 2y).num)
    @test get_mul_coefficient((2x / 3y).num) == 2
    @test get_mul_coefficient((2x / 3y).den) == 3
    @test get_mul_coefficient((2x / -3x).num) == -2
    @test get_mul_coefficient((2x / -3x).den) == 3
    @test get_mul_coefficient((2.5x / 3x).num) == 2.5
    @test get_mul_coefficient((2.5x / 3x).den) == 3
    @test get_mul_coefficient((x / 3x).den) == 3

    @syms x y
    @test issym((2x / 2y).num)
    @test get_mul_coefficient((2x / 3y).num) == 2
    @test get_mul_coefficient((2x / 3y).den) == 3
    @test unwrap_const(2x / -3x) == -2 // 3
    @test unwrap_const((2.5x / 3x)) == 2.5 / 3
    @test unwrap_const(x / 3x) == 1 // 3
    @test isequal(x / 1, x)
    @test isequal(x / -1, -x)
end

# https://github.com/JuliaSymbolics/SymbolicUtils.jl/issues/1101
@testset "Exact coefficient powers don't overflow" begin
    @syms x y c
    typed_coeff(ex) = (k = get_mul_coefficient(ex); (typeof(k), k))
    big_rat = (Rational{BigInt}, 1 // big(30555)^7)
    @test typed_coeff(((x * y) / 30555.0)^7) == big_rat
    @test typed_coeff(substitute((x * y / c)^7, Dict(c => 30555.0))) == big_rat
    @test isequal(substitute((x * y / c)^7, Dict(c => 30555.0)), ((x * y) / 30555.0)^7)
    @test typed_coeff(((x * y) / 30555)^7) == big_rat
    @test isequal(((x * y) / 30555)^7, (1 // big(30555)^7) * x^7 * y^7)
    @test typed_coeff((30555 * x * y)^7) == (BigInt, big(30555)^7)
    @test typed_coeff((-30555 * x * y)^7) == (BigInt, -big(30555)^7)
    @test typed_coeff((3x * y)^40) == (BigInt, big(3)^40)
    @test typed_coeff(((2 + 3im) * x * y)^40) == (Complex{BigInt}, big(2 + 3im)^40)
    @test typed_coeff(((1 // 3 + (1 // 5)im) * x * y)^20) ==
        (Complex{Rational{BigInt}}, (big(1) // 3 + (big(1) // 5)im)^20)

    @syms p q vartype = SafeReal
    @test typed_coeff(((p * q) / 30555.0)^7) == big_rat
end

@testset "Exact coefficient powers that fit keep their type" begin
    @syms x y
    typed_coeff(ex) = (k = get_mul_coefficient(ex); (typeof(k), k))
    @test get_mul_coefficient((x * y) / 30555.0) === 1 // 30555
    @test get_mul_coefficient(((x * y) / 30555)^2) === 1 // 30555^2
    @test get_mul_coefficient((3x * y)^5) === 243
    # the largest power of 3 that fits `Int`, past the fast-path bound
    k = Sys.WORD_SIZE == 64 ? 39 : 19
    @test get_mul_coefficient((3x * y)^k) === 3^k
    @test get_mul_coefficient(((1 // 3) * x * y)^k) === 1 // 3^k
    @test get_mul_coefficient(((2 // 3) * x * y)^3) === 8 // 27
    @test get_mul_coefficient(((2 + 1im) * x * y)^2) === 3 + 4im
    @test get_mul_coefficient((im * x * y)^2) === -1 + 0im
    @test get_mul_coefficient((-x * y)^3) === -1
    @test get_mul_coefficient((2.0 * x * y)^7) === 128.0
    @test typed_coeff((3x * y)^big(2)) == (BigInt, 9)
    @test typed_coeff((big(3) * x * y)^2) == (BigInt, 9)
    @test typed_coeff(((big(1) // 3) * x * y)^2) == (Rational{BigInt}, 1 // 9)
end

@testset "Exact rational powers of products" begin
    @syms x y
    @test isequal((2x)^(1 // 2), term(^, 2, 1 // 2) * x^(1 // 2))
    @test isequal((2x * y)^(1 // 2), term(^, 2x * y, 1 // 2))
    @test isequal(((1 // 3) * x)^(1 // 4), term(^, 1 // 3, 1 // 4) * x^(1 // 4))
    @test get_mul_coefficient((3x)^(2 // 1)) === 9
    @test get_mul_coefficient((3x)^(40 // 1)) isa BigInt
    @test get_mul_coefficient((3x)^(40 // 1)) == big(3)^40
    @test get_mul_coefficient((2x)^0.5) === sqrt(2)
    @test isequal((x * y)^(1 // 2), term(^, x * y, 1 // 2))
    @test isequal((-2x)^(1 // 2), term(^, -2x, 1 // 2))
    @test isequal(((2 + im) * x)^(1 // 2), term(^, (2 + im) * x, 1 // 2))
end

@testset "Integral rational powers of constants" begin
    for power in ((a, b) -> Const{SymReal}(a)^b, (a, b) -> a^Const{SymReal}(b))
        large = unwrap_const(power(3, 40 // 1))
        @test large isa BigInt && large == big(3)^40
        @test unwrap_const(power(2, -1 // 1)) === 1 // 2
        @test let reciprocal = unwrap_const(power(3 // 2, -40 // 1))
            reciprocal isa Rational{BigInt} && reciprocal == (big(2) // 3)^40
        end
        @test unwrap_const(power(1 + im, -1 // 1)) === (1 // 2) - (1 // 2)im
        @test unwrap_const(power(typemin(Int) // 3, 2 // 1)) == (big(typemin(Int)) // 3)^2
        @test unwrap_const(power(2.0, -1 // 1)) === 0.5
        @test unwrap_const(power(0 // 1, -1 // 1)) === Inf
        @test unwrap_const(power(true, -1 // 1)) === 1 // 1
        for (base, exponent) in ((π, -1 // 1), (0, -1 // 1), (0 + 0im, -1 // 1), (complex(-0.0, 0.0), 3 // 1))
            @test isequal(unwrap_const(power(base, exponent)), base^exponent)
        end
    end
end

@testset "Domain of exact constant radicals" begin
    @test_throws DomainError (Const{SymReal}(-2)^(1 // 2))^2
    @test unwrap_const((Const{SymReal}(-2 + 0im)^(1 // 2))^2) === -2 + 0im
end

@testset "Negative fractional powers of constant zero" begin
    for exponent in (-1 // 2, -2 // 3)
        for p in (Const{SymReal}(0)^exponent, 0^Const{SymReal}(exponent))
            @test isequal(unwrap_const.((p, p - p, p * 0)), (Inf, NaN, NaN))
        end
        p = 1 / (Const{SymReal}(0)^(-exponent))
        @test unwrap_const(p) === 1 // 0
        @test_throws DivideError unwrap_const(p * 0)
    end
end

@testset "mul worker buffer is reentrancy-safe" begin
    @syms x y w
    p = Mul{SymReal}(2, Dict((x / y) => -1); type = Real)
    @test isequal(p * (1 // 2) * (1 / w), y / (x * w))

    t = Term{SymReal}(^, ArgsT{SymReal}((x / y, Const{SymReal}(-1))); type = Real, shape = ShapeVecT())
    @test isequal(t * (1 / w), y / (x * w))
end

@testset "Issue#717: Power with complex exponent" begin
    @syms x
    t = x^im
    @test iscall(t)
    @test operation(t) == (^)
    @test isequal(unwrap_const.(arguments(t)), [x, im])
end

@testset "LiteralReal" begin
    @syms x y z vartype = TreeReal
    @test repr(x + x) == "x + x"
    @test repr(x * x) == "x * x"
    @test repr(x * x + x * x) == "(x * x) + (x * x)"
    for ex in [sin(x), x + x, x * x, x \ x, x / x]
        @test typeof(sin(x)) === BasicSymbolic{TreeReal}
    end
    @test repr(sin(x) + sin(x)) == "sin(x) + sin(x)"

    # add_worker / mul_worker for TreeReal
    @test (@inferred SymbolicUtils.add_worker(TreeReal, ())) === SymbolicUtils.zero_of_vartype(TreeReal)
    @test (@inferred SymbolicUtils.add_worker(TreeReal, (0, x))) === x
    @test isequal(@inferred(SymbolicUtils.add_worker(TreeReal, (x, y))), x + y)
    aw_neg0 = SymbolicUtils.add_worker(
        TreeReal, (SymbolicUtils.Const{TreeReal}(-0.0), SymbolicUtils.Const{TreeReal}(-0.0))
    )
    @test iscall(aw_neg0) && operation(aw_neg0) === (+) && length(arguments(aw_neg0)) == 2
    @test all(a -> isequal(unwrap_const(a), -0.0), arguments(aw_neg0))

    @test (@inferred SymbolicUtils.mul_worker(TreeReal, ())) === SymbolicUtils.one_of_vartype(TreeReal)
    @test (@inferred SymbolicUtils.mul_worker(TreeReal, (1, x))) === x
    @test isequal(@inferred(SymbolicUtils.mul_worker(TreeReal, (x, y))), x * y)
    @syms xr::Real vartype = TreeReal
    mw_cplx = SymbolicUtils.mul_worker(TreeReal, (1 + 0im, xr))
    @test iscall(mw_cplx) && operation(mw_cplx) === (*) && symtype(mw_cplx) <: Complex

    # Singleton identities preserve their value and symtype
    for v in (false, Int32(0), BigInt(0))
        r = @inferred SymbolicUtils.add_worker(TreeReal, (v,))
        @test symtype(r) === typeof(v)
        @test typeof(unwrap_const(r)) === typeof(v) && unwrap_const(r) == v
    end
    for v in (true, Int32(1), BigInt(1))
        r = @inferred SymbolicUtils.mul_worker(TreeReal, (v,))
        @test symtype(r) === typeof(v)
        @test typeof(unwrap_const(r)) === typeof(v) && unwrap_const(r) == v
    end
    zero_tx = term(*, 0, x; vartype = TreeReal)
    r_bool = expand(term(+, true, zero_tx; vartype = TreeReal, type = Bool))
    @test symtype(r_bool) === Bool && unwrap_const(r_bool) === true
    xb = SymbolicUtils.Sym{TreeReal}(:xb; type = Bool)
    @test symtype(term(&, r_bool, xb; vartype = TreeReal)) === Bool
    for v in (Int32(1), BigInt(1))
        rv = expand(term(+, v, zero_tx; vartype = TreeReal, type = typeof(v)))
        @test symtype(rv) === typeof(v)
        @test typeof(unwrap_const(rv)) === typeof(v) && unwrap_const(rv) == v
    end

    # Mixed-vartype identity constants are rejected
    @test_throws ErrorException SymbolicUtils.add_worker(TreeReal, (SymbolicUtils.Const{SymReal}(0),))
    @test_throws ErrorException SymbolicUtils.add_worker(TreeReal, (SymbolicUtils.Const{SymReal}(0), x))
    @test_throws ErrorException SymbolicUtils.mul_worker(TreeReal, (SymbolicUtils.Const{SymReal}(1),))
    @test_throws ErrorException SymbolicUtils.mul_worker(TreeReal, (SymbolicUtils.Const{SymReal}(1), x))

    # Flat n-ary construction matches maketerm
    aw3 = SymbolicUtils.add_worker(TreeReal, (x, y, z))
    @test isequal(aw3, SymbolicUtils.maketerm(BasicSymbolic{TreeReal}, +, [x, y, z], nothing))
    @test length(arguments(aw3)) == 3
    mw3 = SymbolicUtils.mul_worker(TreeReal, (x, y, z))
    @test isequal(mw3, SymbolicUtils.maketerm(BasicSymbolic{TreeReal}, *, [x, y, z], nothing))
    @test length(arguments(mw3)) == 3

    # Array terms and shape checks
    @syms ma[1:2, 1:2]::Real mb[1:2, 1:2]::Real mc[1:2, 1:3]::Real vartype = TreeReal
    aw_mat = SymbolicUtils.add_worker(TreeReal, (ma, mb))
    @test isequal(aw_mat, SymbolicUtils.maketerm(BasicSymbolic{TreeReal}, +, [ma, mb], nothing))
    @test shape(aw_mat) == [1:2, 1:2] && symtype(aw_mat) == Matrix{Real}
    mw_mat = SymbolicUtils.mul_worker(TreeReal, (ma, mb))
    @test isequal(mw_mat, SymbolicUtils.maketerm(BasicSymbolic{TreeReal}, *, [ma, mb], nothing))
    @test shape(mw_mat) == [1:2, 1:2] && symtype(mw_mat) == Matrix{Real}
    mw_rect = SymbolicUtils.mul_worker(TreeReal, (ma, mc))
    @test shape(mw_rect) == [1:2, 1:3] && symtype(mw_rect) == Matrix{Real}
    @test isequal(SymbolicUtils.mul_worker(TreeReal, (1, ma)), ma)
    @test_throws ArgumentError SymbolicUtils.add_worker(TreeReal, (ma, mc))
    @test_throws ArgumentError SymbolicUtils.mul_worker(TreeReal, (mc, ma))
    @test isequal(expand(aw_mat), aw_mat)

    @test isequal(expand(x + y), x + y)
    @test unwrap_const(substitute(expand((x + y) * z), Dict(x => 2, y => 3, z => 4); fold = Val(true))) == 20
end

@testset "Adjoint" begin
    @syms x::Real y
    ax = adjoint(x)
    @test isequal(ax, x)
    @test ax === x
    @test isequal(adjoint(y), conj(y))
end

@testset "`setproperties` clears hash" begin
    @syms a b c
    hash(a)
    hash(b)
    hash(c)
    @test hash(a) != hash(setproperties(a; name = :A))
    function foo end
    function bar end
    var = term(foo, [a, b]; type = Real)
    hash(var)
    @test hash(var) != hash(setproperties(var; f = bar))
    var = a + b
    hash(var)
    @test hash(var) != hash(setproperties(var; dict = ACDict{SymReal}(a => 2, b => 2)))
    @test hash(var) != hash(setproperties(var; coeff = 4))
    var = a * b
    hash(var)
    @test hash(var) != hash(setproperties(var; dict = ACDict{SymReal}(a => 2, b => 2)))
    @test hash(var) != hash(setproperties(var; coeff = 4))
    var = a / b
    hash(var)
    @test hash(var) != hash(setproperties(var; num = c))
end

@testset "`substitute` handles identity of */+" begin
    @syms t x(t) y
    x = setmetadata(x(t), Int, 3)
    ex = x * y
    res = substitute(ex, Dict(y => 1))
    SymbolicUtils.@manually_scope SymbolicUtils.COMPARE_FULL => true begin
        @test isequal(res, x)
    end
    ex = x + y
    res = substitute(ex, Dict(y => 0))
    SymbolicUtils.@manually_scope SymbolicUtils.COMPARE_FULL => true begin
        @test isequal(res, x)
    end
end

@testset "Negative coefficient to fractional power" begin
    @syms a
    @test isequal((-5a)^0.5, sqrt(5) * Term{SymReal}(^, [-a, 0.5]; type = Number, shape = ShapeVecT()))
end

@testset "Equivalent expressions across tasks are equal" begin
    @syms a
    task = Threads.@spawn @syms a
    a2 = only(fetch(task))
    @test isequal(a, a2)
    @test SymbolicUtils.@manually_scope SymbolicUtils.COMPARE_FULL => true begin
        isequal(a, a2)
    end
end

@testset "AddMul coefficients are hashconsed properly" begin
    @syms x
    v1 = 0.5x
    @test isequal(v1.coeff, 0.5)
    v2 = (1 // 2)x
    @test v2.coeff !== 0.5
    @test v2.coeff === 1 // 2
end

@testset "`imag(::Real)`" begin
    @syms x::Real
    @test SymbolicUtils._iszero(imag(x))
end

@testset "`StableIndices`" begin
    @syms x[1:3] y[-2:5, 3:7] z[-10:-4, 0:5, 1:2]
    for v in [x, y, z]
        idxs = SymbolicUtils.stable_eachindex(v)
        els = [v[i] for i in idxs]
        truth = vec(collect(v))
        @test isequal(els, truth)
        # Test that `eachindex(::StableIndices)` works as intended
        # Also tests `isequal(::StableIndex)`
        @test isequal(collect(idxs), [idxs[i] for i in eachindex(idxs)])

        for i in 1:length(v)
            @test Tuple(idxs[i]) == Tuple(CartesianIndices(Tuple(shape(v)))[i])
        end
    end
end

@testset "promote_symtype with sparse operations" begin
    S = sprand(5, 5, 0.1)
    @syms z[1:5, 1:5]::Real
    @test SymbolicUtils.promote_symtype(*, typeof(S), symtype(z)) == Matrix{Real}
    @test SymbolicUtils.promote_symtype(+, typeof(S), symtype(z)) == Matrix{Real}
    @test SymbolicUtils.promote_symtype(\, typeof(S), symtype(z)) == Matrix{Real}
    @test SymbolicUtils.promote_symtype(/, typeof(S), symtype(z)) == Matrix{Real}
end

@testset "Symbolic `StableIndex`" begin
    @syms x[1:3] y[-2:5, 3:7] z[-10:-4, 0:5, 1:2]
    @syms i::Int j::Int
    idxs = [i, i + j, i * j]
    for v in [x, y, z]
        idx = SymbolicUtils.StableIndex(idxs[1:ndims(v)])
        el = v[idx]
        truth = v[idxs[1:ndims(v)]...]
        @test isequal(el, truth)
    end
    # An empty `StableIndex` on a non-0-dim array-typed symbolic returns the
    # symbolic itself; element extraction only applies to 0-dim arrays.
    for (name, T, sh) in (
            (:vec_sym, Vector{Real}, SymbolicUtils.Unknown(1)),
            (:mat_sym, Matrix{Real}, SymbolicUtils.Unknown(2)),
            (:scalar_shaped_vec, Vector{Real}, ShapeVecT()),
        )
        arr = Sym{SymbolicUtils.SymReal}(name; type = T, shape = sh)
        @test isequal(arr[SymbolicUtils.StableIndex(Int[])], arr)
    end
    zerodim_sym = Sym{SymbolicUtils.SymReal}(:zerodim_sym; type = Array{Real, 0}, shape = ShapeVecT())
    @test symtype(zerodim_sym[SymbolicUtils.StableIndex(Int[])]) == Real
end

@testset "`StableIndex{Int}(::BasicSymbolic)`" begin
    @syms x[1:3, 1:3] y j::Int k::Int

    i = SymbolicUtils.StableIndex{Int}(x[1, 3])
    @test i.idxs == [1, 3]
    @test_throws ArgumentError SymbolicUtils.StableIndex{Int}(y)
    @test_throws TypeError SymbolicUtils.StableIndex{Int}(x[j, k])
end

@testset "`StableIndex{Int}` indexing of `Array`" begin
    i = SymbolicUtils.StableIndex([1, 2])
    arr = rand(3, 3)
    @test arr[i] == arr[1, 2]
    arr[i] = 4.5
    @test arr[1, 2] == 4.5
end

@testset "`LinearAlgebra.cross`" begin
    @syms x[1:3] xx[1:3] y::Vector{Real} z[1:4] w::Matrix{Real}

    @test isequal(LinearAlgebra.cross(x, xx), Const{SymReal}(LinearAlgebra.cross(collect(x), collect(xx))))
    @test isequal(LinearAlgebra.cross(x, y), Const{SymReal}(LinearAlgebra.cross(collect(x), [y[1], y[2], y[3]])))
    @test isequal(LinearAlgebra.cross(x, collect(xx)), Const{SymReal}(LinearAlgebra.cross(collect(x), collect(xx))))
    @test isequal(LinearAlgebra.cross(x, [1, 2, 3]), Const{SymReal}(LinearAlgebra.cross(collect(x), [1, 2, 3])))
    @test isequal(LinearAlgebra.cross(xx, x), Const{SymReal}(LinearAlgebra.cross(collect(xx), collect(x))))
    @test isequal(LinearAlgebra.cross(y, x), Const{SymReal}(LinearAlgebra.cross([y[1], y[2], y[3]], collect(x))))
    @test isequal(LinearAlgebra.cross(collect(xx), x), Const{SymReal}(LinearAlgebra.cross(collect(xx), collect(x))))
    @test isequal(LinearAlgebra.cross([1, 2, 3], x), Const{SymReal}(LinearAlgebra.cross([1, 2, 3], collect(x))))
    @test_throws "3-vector" LinearAlgebra.cross(x, z)
    @test_throws "3-vector" LinearAlgebra.cross(y, z)
    @test_throws "expects vectors" LinearAlgebra.cross(x, w)
    @test_throws "expects vectors" LinearAlgebra.cross(y, w)
end

@testset "`transpose`" begin
    @syms x[1:3] y[1:3, 1:3]

    var = transpose(x)
    @test operation(var) === transpose
    @test symtype(var) == LinearAlgebra.Adjoint{Number, Vector{Number}}
    @test shape(var) == [1:1, 1:3]

    var = transpose(y)
    @test operation(var) === transpose
    @test symtype(var) == LinearAlgebra.Adjoint{Number, Matrix{Number}}
    @test shape(var) == [1:3, 1:3]
end

@testset "`Const`-ification of `adjoint`/`transpose`" begin
    @syms a b c

    v1 = [a, b, c]
    var = Const{SymReal}(v1')
    @test operation(var) === adjoint
    @test symtype(var) == LinearAlgebra.Adjoint{Number, Vector{Number}}

    @test shape(var) == [1:1, 1:3]
    @test isequal(collect(var), v1')

    v1 = [a b c; b c a; c a b]
    var = Const{SymReal}(v1')
    @test operation(var) === adjoint
    @test symtype(var) == LinearAlgebra.Adjoint{Number, Matrix{Number}}
    @test shape(var) == [1:3, 1:3]
    @test isequal(collect(var), v1')
end

@testset "`^` doesn't distribute into `/`" begin
    @syms a b c
    ex = (a / b)^c
    @test operation(ex) === (^)
    @test isequal(arguments(ex), [a / b, c])
end

@testset "Vector * transpose(Vector) works" begin
    @syms b[1:3] c[2:6] d[3:3, -1:4]
    ex = b * c'
    @test symtype(ex) === Matrix{Number}
    @test shape(ex) == [1:3, 2:6]

    ex = b * d
    @test symtype(ex) === Matrix{Number}
    @test shape(ex) == [1:3, -1:4]
end

@testset "Issue#838: Handle `x'x` dot product" begin
    @syms x[1:3] y[1:3, 1:4]
    @test symtype(x') === LinearAlgebra.Adjoint{Number, Vector{Number}}
    @test symtype(x'x) === Number
    @test symtype(x'y) === LinearAlgebra.Adjoint{Number, Matrix{Number}}
end

@testset "`exp(::Matrix)`" begin
    @syms x y[1:3] z[1:3, 1:4] w[1:3, 1:3]

    ex = exp(x)
    @test symtype(ex) === Number
    @test shape(ex) == UnitRange{Int}[]

    @test_throws ErrorException exp(y)
    @test_throws ArgumentError exp(z)

    ex = exp(w)
    @test symtype(ex) === Matrix{Number}
    @test shape(ex) == shape(w)

    ex = exp(w')
    @test symtype(ex) === LinearAlgebra.Adjoint{Number, Matrix{Number}}
    @test shape(ex) == shape(w)

    @test SymbolicUtils.promote_symtype(exp, Real) === Real
    @test SymbolicUtils.promote_symtype(exp, Number) === Number
    @test SymbolicUtils.promote_symtype(exp, Int) === Real
    @test SymbolicUtils.promote_symtype(exp, Rational{Int}) === Real
    @test SymbolicUtils.promote_symtype(exp, ComplexF64) === ComplexF64
    @test SymbolicUtils.promote_symtype(exp, Complex{Int}) === Complex{Real}
    @test SymbolicUtils.promote_symtype(exp, Matrix{Int}) === Matrix{Real}
    @test SymbolicUtils.promote_symtype(exp, LinearAlgebra.Adjoint{Int, Matrix{Int}}) === LinearAlgebra.Adjoint{Real, Matrix{Real}}
end

@testset "`hasname` properly handles indexed variables" begin
    @syms x[1:3]
    @test !SII.hasname((2x)[1])
end

struct NamedProjection end
SymbolicUtils.promote_symtype(::NamedProjection, ::Type) = Real
SymbolicUtils.operation_hasname(::NamedProjection, args) = SII.hasname(args[1])
SymbolicUtils.operation_getname(::NamedProjection, args) = SII.getname(args[1])

struct AnonProjection end
SymbolicUtils.promote_symtype(::AnonProjection, ::Type) = Real

@testset "`operation_hasname`/`operation_getname` are extensible" begin
    @syms x
    # An operation that projects out of a named parent opts in and is named through it.
    named = SymbolicUtils.term(NamedProjection(), x)
    @test SII.hasname(named)
    @test SII.getname(named) === :x
    # Operations that do not opt in stay anonymous, and so does a projection whose
    # parent is unnamed.
    @test !SII.hasname(SymbolicUtils.term(AnonProjection(), x))
    @test !SII.hasname(SymbolicUtils.term(NamedProjection(), 2x))
end

@testset "Div * Array" begin
    @syms x y z
    ex = (x / y) * BS[z, 1]
    @test operation(ex) === (*)
    @test issetequal(arguments(ex), [x / y, SymbolicUtils.Const{SymReal}(BS[z, 1])])
end

@testset "Addition of `Const` arrays" begin
    arr1 = Const{SymReal}(ones(3, 3))
    arr2 = Const{SymReal}(ones(3, 3))
    @test isequal(arr1 + arr2, Const{SymReal}(2ones(3, 3)))
end

@testset "ComposedFunction promote_symtype" begin
    # Test basic two-function compositions
    @test SymbolicUtils.promote_symtype(sin ∘ sqrt, Real) == Real
    @test SymbolicUtils.promote_symtype(cos ∘ sin, Real) == Real
    @test SymbolicUtils.promote_symtype(abs ∘ sin, Real) == Real
    @test SymbolicUtils.promote_symtype(exp ∘ log, Real) == Real

    # Test three-function compositions
    @test SymbolicUtils.promote_symtype(sin ∘ abs ∘ sqrt, Real) == Real
    @test SymbolicUtils.promote_symtype(cos ∘ sin ∘ abs, Real) == Real
    @test SymbolicUtils.promote_symtype(exp ∘ sin ∘ sqrt, Real) == Real

    # Test four-function compositions
    @test SymbolicUtils.promote_symtype(exp ∘ sin ∘ abs ∘ sqrt, Real) == Real

    # Test type propagation with different input types
    @test SymbolicUtils.promote_symtype(sin ∘ sqrt, Number) == Number
    @test SymbolicUtils.promote_symtype(sin ∘ abs ∘ sqrt, Number) == Real
    @test SymbolicUtils.promote_symtype(sin ∘ sqrt, Complex) == Complex{Real}

    # Test edge cases
    @test SymbolicUtils.promote_symtype(abs ∘ abs, Real) == Real
    @test SymbolicUtils.promote_symtype(sin ∘ sin, Real) == Real
end

# https://github.com/JuliaSymbolics/Symbolics.jl/issues/1747
@testset "Composite splatted indices in array indexing" begin
    indices = repeat([1:2], 2)
    final_indices = 1:3

    @syms y[indices..., final_indices]
    @test SymbolicUtils.symtype(y) == Array{Number, 3}
    @test y[1, 1, 1] isa SymbolicUtils.BasicSymbolic
end

@testset "`adjoint(::Matrix) * ::Vector` promotes to `::Vector`" begin
    @syms R[1:3, 1:3] n[1:3]
    @test symtype(R') === LinearAlgebra.Adjoint{Number, Matrix{Number}}
    @test symtype(R' * n) === Vector{Number}
end

@testset "symbolic array + literal array" begin
    @syms x[1:3]::Real
    ex = x + [1, 2, 3]
    @test isequal(ex.coeff, [1, 2, 3])
    @test isequal(ex.dict, Dict(x => 1))
    ex = ex + [3, 4, 5]
    @test isequal(ex.coeff, [4, 6, 8])
    @test isequal(ex.dict, Dict(x => 1))
end

@testset "`StaticArray` as operation" begin
    @syms x y z
    t = term(SVector{3}, x, y, z)
    @test symtype(t) === Vector{Number}
    @test shape(t) == [1:3]
    @test isequal(t[1], x)
    @test isequal(t[2], y)
    @test isequal(t[3], z)
end

@testset "Non-`Sym` expression as operation" begin
    @syms x y z o(..)::FnType{Tuple{Number}, Number, Nothing}
    @test_nowarn repr(o(x)(y + z))
end

@testset "`maketerm` on `map`/`mapreduce` works correctly" begin
    @syms x[1:3]
    ex = map(identity, x)
    ex2 = SymbolicUtils.maketerm(typeof(ex), operation(ex), arguments(ex), nothing)
    @test isequal(ex2, ex)

    ex = sum(x)
    ex2 = SymbolicUtils.maketerm(typeof(ex), operation(ex), arguments(ex), nothing)
    @test isequal(ex2, ex)
end
