using SymbolicUtils, SymbolicUtils.Code, LinearAlgebra, Test

@testset "scalar results of small array expressions" begin
    @syms x[1:3] y[1:3] a
    xv, yv, av = [0.1, 0.2, 0.3], [1.5, -2.0, 3.25], 0.7
    allocated = (f, x, y, a) -> @allocated f(x, y, a)
    for (expr, val) in (((a * (x - y))[2], (av * (xv - yv))[2]), (dot(a * x, y), dot(av * xv, yv)))
        f = eval(:((x, y, a) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
        @test Base.invokelatest(f, xv, yv, av) ≈ val
        Base.invokelatest(allocated, f, xv, yv, av)
        @test Base.invokelatest(allocated, f, xv, yv, av) == 0
    end
end
