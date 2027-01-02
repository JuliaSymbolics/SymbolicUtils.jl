using GPUCompiler
using SymbolicUtils
using SymbolicUtils.Code
using Test

struct GroupedRootCompilerParams <: AbstractCompilerParams end

module GroupedRootRuntime
    report_exception(_) = nothing
    signal_exception() = nothing
end

function GPUCompiler.device_libraries(::CompilerJob{PTXCompilerTarget, GroupedRootCompilerParams})
    return (GPUCompiler.runtime_library(GroupedRootRuntime),)
end

function compile_grouped_root(f)
    source = methodinstance(typeof(f), Tuple{Float32, Float32})
    target = PTXCompilerTarget(; cap = v"7.0")
    config = CompilerConfig(target, GroupedRootCompilerParams(); kernel = false, validate = true)
    job = CompilerJob(source, config)
    return compile(:llvm, job) do ir, _
        occursin("nvptx64", string(ir))
    end
end

function grouped_root_allocations(f, xs, ys)
    result = similar(xs, Float64)
    function run!(result, f::F, xs, ys) where {F}
        for i in eachindex(result, xs, ys)
            result[i] = f(xs[i], ys[i])
        end
        return result
    end
    run!(result, f, xs, ys)
    return @allocated run!(result, f, xs, ys)
end

@testset "Generated grouped roots" begin
    @testset "Generated grouped root allocations" begin
        @syms x y
        ex = Func([x, y], [], sqrt(x * y))
        direct = eval(toexpr(ex))
        ir = eval(Code.fast_toexpr(ex, SymbolicUtils.IRStructure{SymReal}(), Dict()))
        for f in (direct, ir), T in (Float64, Int)
            @test Base.invokelatest(grouped_root_allocations, f, fill(T(2), 1024), fill(T(3), 1024)) == 0
        end
    end

    @testset "Generated grouped roots validate for NVPTX" begin
        @syms x y
        for p in (sqrt(x * y), (x * y)^0.5f0)
            ex = Func([x, y], [], p)
            state = Code.NameState()
            state.rewrites[:nanmath] = true
            direct = eval(toexpr(ex, state))
            ir = eval(Code.fast_toexpr(ex, SymbolicUtils.IRStructure{SymReal}(), Dict{Any, Any}(:nanmath => true)))
            @test Base.invokelatest(compile_grouped_root, direct)
            @test Base.invokelatest(compile_grouped_root, ir)
        end
    end
end
