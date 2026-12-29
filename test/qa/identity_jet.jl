using JET: @test_opt
using SymbolicUtils
using Test: @inferred, @test, @testset

@testset "Integer identity predicates" begin
    for value in (0, big(1))
        @test (@inferred SymbolicUtils._iszero(value)) === iszero(value)
        @test (@inferred SymbolicUtils._isone(value)) === isone(value)
        @test_opt target_modules = (SymbolicUtils,) SymbolicUtils._iszero(value)
        @test_opt target_modules = (SymbolicUtils,) SymbolicUtils._isone(value)
    end
end
