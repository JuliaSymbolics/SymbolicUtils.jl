using Pkg, Test, SafeTestsets

const GROUP = get(ENV, "GROUP", "Core")

function activate_qa_env()
    Pkg.activate("qa")
    Pkg.develop(PackageSpec(path = dirname(@__DIR__)))
    return Pkg.instantiate()
end

runs_core_test(groups...) = GROUP == "Core" || GROUP in groups

if GROUP in ("Core", "Core1", "Core2", "Core3", "Compat", "Inference", "X86")
    @testset "$GROUP" begin
        if GROUP == "Core" && haskey(ENV, "SU_BENCHMARK_ONLY")
            @safetestset "Benchmark" begin
                include("benchmark.jl")
            end
        else
            if v"1.11" <= VERSION < v"1.12"
                # as of this comment, `@snoop_inference` on 1.12 has a tendency to never
                # end. I have kept a REPL going for 24 hours.
                #
                # The test is commented out because it behaves weirdly. It fails in CI,
                # fails differently in Pkg.test locally, and is fine when run as a script.
                # @safetestset "Precompilation" begin include("precompilation.jl") end
            end
            if runs_core_test("Core3")
                @safetestset "Invalidations" begin
                    include("invalidations.jl")
                end
            end
            if runs_core_test("Core2", "Compat", "X86")
                @safetestset "Basics" begin
                    include("basics.jl")
                end
            end
            if runs_core_test("Core3")
                @safetestset "Atomic complex domains" begin
                    include("atomic_complex_domains.jl")
                end
            end
            if runs_core_test("Core3")
                @safetestset "Thread-safe arguments" begin
                    include("threadsafe_arguments.jl")
                end
            end
            if runs_core_test("Core3")
                @safetestset "ArrayOp" begin
                    include("arrayop.jl")
                end
            end
            if runs_core_test("Core1")
                @safetestset "Constant array indices" begin
                    include("constant_array_indices.jl")
                end
            end
            if runs_core_test("Core1")
                @safetestset "Array reduction cache" begin
                    include("array_reduction_cache.jl")
                end
            end
            if runs_core_test("Core3")
                @safetestset "Empty stable indices" begin
                    include("empty_stable_indices.jl")
                end
            end
            if runs_core_test("Core3")
                @safetestset "Empty slice shapes" begin
                    include("empty_slice_shapes.jl")
                end
            end
            if runs_core_test("Core2")
                @safetestset "ArrayMaker" begin
                    include("arraymaker.jl")
                end
            end
            if runs_core_test("Core2", "X86")
                @safetestset "Order" begin
                    include("order.jl")
                end
            end
            if runs_core_test("Core2", "X86")
                @safetestset "PolyForm" begin
                    include("polyform.jl")
                end
            end
            if runs_core_test("Core1")
                @safetestset "Rewrite" begin
                    include("rewrite.jl")
                end
            end
            if runs_core_test("Core1", "Compat")
                @safetestset "Rulesets" begin
                    include("rulesets.jl")
                end
            end
            if runs_core_test("Core2")
                @safetestset "Trig Reduce" begin
                    include("trig_reduce.jl")
                end
            end
            if runs_core_test("Core3", "Inference")
                @safetestset "Inference" begin
                    include("inference.jl")
                end
            end
            if runs_core_test("Core3")
                @safetestset "Code" begin
                    include("code.jl")
                end
            end
            if runs_core_test("Core3")
                @safetestset "New codegen" begin
                    include("new_code.jl")
                end
            end
            if runs_core_test("Core1")
                @safetestset "Scalar write tables" begin
                    include("scalar_write_tables.jl")
                end
            end
            if runs_core_test("Core3")
                @safetestset "SetArray constant runs" begin
                    include("setarray_constant_runs.jl")
                end
            end
            if runs_core_test("Core2")
                @safetestset "Fused broadcast codegen" begin
                    include("fused_broadcast.jl")
                end
            end
            if runs_core_test("Core2")
                @safetestset "Symbolic codegen primitives" begin
                    include("symbolic_codegen_primitives.jl")
                end
            end
            if runs_core_test("Core3")
                @safetestset "CSE" begin
                    include("cse.jl")
                end
            end
            if runs_core_test("Core2")
                @safetestset "Conditionals" begin
                    include("conditionals.jl")
                end
            end
            if runs_core_test("Core3", "Compat")
                @safetestset "Interface" begin
                    include("interface.jl")
                end
            end
            # Disabled until https://github.com/JuliaMath/SpecialFunctions.jl/issues/446 is fixed
            if runs_core_test("Core1")
                @safetestset "Fuzz" begin
                    include("fuzz.jl")
                end
            end
            if runs_core_test("Core2")
                @safetestset "Adjoints" begin
                    include("adjoints.jl")
                end
            end
            if runs_core_test("Core3", "X86")
                @safetestset "Hash Consing" begin
                    include("hash_consing.jl")
                end
            end
            if runs_core_test("Core1")
                @safetestset "VecDict" begin
                    include("vecdict.jl")
                end
            end
            if runs_core_test("Core2")
                @safetestset "Cache macro" begin
                    include("cache_macro.jl")
                end
            end
            if runs_core_test("Core1")
                @safetestset "Recursive utilities" begin
                    include("recursive_utils.jl")
                end
            end
            if runs_core_test("Core1")
                @safetestset "Misc" begin
                    include("misc.jl")
                end
            end
            if runs_core_test("Core1", "X86")
                @safetestset "Method library" begin
                    include("methods.jl")
                end
            end
            if runs_core_test("Core1")
                @safetestset "IRStructure" begin
                    include("irstructure.jl")
                end
            end
            if runs_core_test("Core2")
                @safetestset "OrderedDiGraph" begin
                    include("ordereddigraph.jl")
                end
            end
        end
    end
end

if GROUP == "QA"
    activate_qa_env()
    @safetestset "SciMLTesting QA" begin
        include("qa/qa.jl")
    end
    @safetestset "AdjView JET" begin
        include("qa/adjview_jet.jl")
    end
    @safetestset "Substitute broadcast JET" begin
        include("qa/substitute_broadcast_jet.jl")
    end
    @safetestset "ArrayOp cache JET" begin
        include("qa/arrayop_cache_jet.jl")
    end
    @safetestset "Safe constructors JET" begin
        include("qa/safe_ctors_jet.jl")
    end
end

if GROUP == "Trim"
    Pkg.activate("trim")
    Pkg.develop(PackageSpec(path = dirname(@__DIR__)))
    Pkg.instantiate()
    include("trim/trim.jl")
end
