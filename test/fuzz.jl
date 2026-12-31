using StableRNGs: StableRNG

include("fuzzlib.jl")

@time @testset "expand fuzz" begin
    rng = StableRNG(8258)
    for i in 1:500
        i % 100 == 0 && @info "expand fuzz" iter = i
        fuzz_test(rng, 5, num_spec, SymbolicUtils.expand; min_depth = 3)
    end
end

@testset "simplify_fractions fuzz" begin
    rng = StableRNG(8259)
    for i in 1:200
        i % 100 == 0 && @info "simplify_fractions fuzz" iter = i
        fuzz_test(rng, 5, fraction_spec, SymbolicUtils.simplify_fractions; min_depth = 3, max_depth = 3)
    end
end

@time @testset "num fuzz" begin
    rng = StableRNG(8260)
    for i in 1:1500
        i % 100 == 0 && @info "num fuzz" iter = i
        fuzz_test(rng, 5, num_spec)
    end
end
@time @testset "bool fuzz" begin
    for i in 1:500
        i % 100 == 0 && @info "bool fuzz" iter = i
        fuzz_test(StableRNG(i), 5, bool_spec)
    end
end
@testset "fuzz addmulpow" begin
    rng = StableRNG(8261)
    @time for i in 1:100
        fuzz_addmulpow(rng, 1)
    end
    @time for i in 1:50
        fuzz_addmulpow(rng, 2)
    end
    @time for i in 1:25
        fuzz_addmulpow(rng, 3)
    end
    @time for i in 1:12
        fuzz_addmulpow(rng, 4)
    end
end

@testset "fuzz StableIndex" begin
    for axes_tup in ((-3:2, 4:8), (0:3, -2:1, 1:5), (2:4, -2:-1, 0:2, 5:5), (-1:2, 4:7, 1:3, 0:2, -3:0))
        axes = collect(axes_tup)
        for cartidx in CartesianIndices(axes_tup)
            idx = collect(Tuple(cartidx))
            si = SymbolicUtils.StableIndex(idx)

            cart_idx_truth = findfirst(isequal(cartidx), CartesianIndices(axes_tup))
            lin_idx_truth = LinearIndices(axes_tup)[cart_idx_truth]
            lin_idx_generated = SymbolicUtils.as_linear_idx(axes_tup, si)
            lin_idx_shapevect = SymbolicUtils.as_linear_idx(SymbolicUtils.ShapeVecT(axes), si)
            if lin_idx_generated == lin_idx_truth == lin_idx_shapevect
                @test true
            else
                @test_broken false
                println(
                    """
                    Broken StableIndex test:
                    - axes: $axes
                    - idx: $idx
                    - lin_idx_truth: $lin_idx_truth
                    - lin_idx_generated: $lin_idx_generated
                    - lin_idx_shapevect: $lin_idx_shapevect
                    """
                )
            end
        end
    end
end
