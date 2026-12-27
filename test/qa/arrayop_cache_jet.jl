using SymbolicUtils
using SymbolicUtils.Code: CodegenState, hide_loop_dependent!
using JET: @test_opt
using Test: @testset

@testset "JET: nested ArrayOp cache dependencies" begin
    @syms x[1:3]
    i = SymbolicUtils.idxs_for_arrayop(SymReal)[1]
    block = Expr(:block)
    cs = CodegenState(block, block, IRStructure{SymReal}())
    cs.loop_start = 0
    cs(sin(x[i]))
    @test_opt target_modules = (SymbolicUtils.Code,) hide_loop_dependent!(cs)
end
