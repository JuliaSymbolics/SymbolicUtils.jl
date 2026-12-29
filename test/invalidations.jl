using SymbolicUtils, SymbolicUtils.Code, Test

module ForeignMethods
    struct ForeignInteger <: Integer end
    struct ForeignReal <: Real end
    struct ForeignVector <: AbstractVector{Any} end
    # Methods like those of FixedPointNumbers, GeometryBasics, Unitful and SentinelArrays.
    define() = @eval begin
        Base.convert(::Type{T}, ::ForeignInteger) where {T <: Integer} = one(T)
        (::Type{T})(::ForeignInteger) where {T <: Union{Signed, Unsigned}} = one(T)
        # Julia 1.10 splits `convert(Number, ::Number)` over the methods, so this one
        # discards every store into a `Vector{Number}` there, whatever the caller does.
        if VERSION >= v"1.11"
            Base.convert(::Type{Number}, x::ForeignReal) = x
        end
        Base.ceil(::Type{T}, ::ForeignReal) where {T <: Integer} = one(T)
        Base.reduce_first(::typeof(Base.mul_prod), x::ForeignReal) = x
        Base.eltype(::ForeignVector) = Any
        Base.:(==)(::ForeignVector, ::ForeignVector) = true
        Base.isequal(::ForeignVector, ::AbstractArray) = false
        Base.:(>)(::ForeignInteger, ::ForeignInteger) = true
    end
end

function run_workload()
    @syms a b x[1:3]
    simplify_fractions((a^2 - b^2) / (a * b - b^2) + a / 2)
    hash(SymbolicUtils.Const{SymReal}([a, b]))
    SymbolicUtils.scalarize(x)
    string((a * b)^2 + a^2)
    return Code.toexpr(Code.SetArray(false, a, [a + b, a * b]))
end
run_workload()

invalidated = ccall(:jl_debug_method_invalidation, Any, (Cint,), 1)
ForeignMethods.define()
ccall(:jl_debug_method_invalidation, Any, (Cint,), 0)

method_instance(x::Core.MethodInstance) = x
method_instance(x::Core.CodeInstance) = Base.get_ci_mi(x)
method_instance(_) = nothing

discarded = Set{Symbol}()
for mi in Iterators.filter(!isnothing, Iterators.map(method_instance, invalidated))
    mi.def isa Method && parentmodule(mi.def.module) in (SymbolicUtils, Code) || continue
    push!(discarded, mi.def.name)
end

@testset "$name survives methods other packages add" for name in (
        :+, :*, :/, :^, :arguments, :maketerm, :show, :scalarize, :simplify_div,
        :_to_poly!, :split_index_regions, :VecDict, :destructured_elem_exprs,
    )
    @test !(name in discarded)
end
