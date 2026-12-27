using SymbolicUtils
using Test
using JET

@testset "JET: position permutations" begin
    itr = SymbolicUtils._position_permutations(1:8, 2)
    @test_opt iterate(itr)
    state = iterate(itr)[2]
    @test_opt iterate(itr, state)
    @test_opt length(itr)

    full = SymbolicUtils._position_permutations(1:4, 4)
    @test_opt iterate(full)
    full_state = iterate(full)[2]
    @test_opt iterate(full, full_state)
end
