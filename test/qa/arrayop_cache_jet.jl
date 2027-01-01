using SymbolicUtils
using SymbolicUtils.Code: CodegenState, LoopIndexDependencies, cached_binding, enter_scope, exit_scope!
using JET: @test_opt
using Test: @testset

@testset "JET: nested ArrayOp cache dependencies" begin
    @syms x[1:3]
    i = SymbolicUtils.idxs_for_arrayop(SymReal)[1]
    block = Expr(:block)
    cs = CodegenState(block, block, IRStructure{SymReal}())
    cs.loop_start = 0
    cs.loop_dependencies = LoopIndexDependencies(0)
    expr = sin(x[i])
    cs(expr)
    scoped_cs, bm = enter_scope(cs)
    scoped_cs.loop_start = bm
    @test_opt target_modules = (SymbolicUtils.Code,) cached_binding(scoped_cs, cs.ir[expr])
    exit_scope!(scoped_cs, bm)
end
