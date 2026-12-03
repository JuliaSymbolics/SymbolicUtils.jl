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

has_call(ex, f) = ex isa Expr && ((Meta.isexpr(ex, :call) && ex.args[1] === f) || any(x -> has_call(x, f), ex.args))

@testset "static product paths and opt-out" begin
    @syms A[1:3, 1:3] x[1:3] a
    Av, xv, av = [1.0 2 3; 4 5 6; 7 8 10], [0.1, 0.2, 0.3], 0.7
    literal = SymbolicUtils.Const{SymReal}([a, a + 1, a + 2])
    allocated = (f, A, x, a) -> @allocated f(A, x, a)
    literal_index = SymbolicUtils.Term{SymReal}(getindex, [literal, SymbolicUtils.Const{SymReal}(2)]; type = Real)
    for (expr, expected) in (((A * x)[2], (Av * xv)[2]),
            ((x / a)[2], (xv / av)[2]), (literal_index, av + 1))
        for enabled in (true, false)
            ex = Code.fast_toexpr(expr, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => enabled))
            if !enabled
                @test !has_call(ex, Code.element_at)
                @test !has_call(ex, Code.fill_sarr)
                @test !has_call(ex, Code.broadcast_sarray)
            elseif expr === literal_index
                @test has_call(ex, Code.fill_sarr)
            end
            f = eval(:((A, x, a) -> $ex))
            @test Base.invokelatest(f, Av, xv, av) ≈ expected
            Base.invokelatest(allocated, f, Av, xv, av)
            bytes = Base.invokelatest(allocated, f, Av, xv, av)
            if enabled
                @test bytes == 0
            end
        end
    end
end

@testset "dot with an unknown-shape materialized operand" begin
    @syms y[1:3] a
    z = SymbolicUtils.Sym{SymReal}(:z; type = Vector{Real}, shape = SymbolicUtils.Unknown(1))
    zv, yv, av = [1.0, 2.0, 3.0], [0.1, 0.2, 0.3], 0.7
    expr = dot(z, a * y)
    f = eval(:((z, y, a) -> $(Code.fast_toexpr(expr, Dict{Any, Any}()))))
    allocated = (f, z, y, a) -> @allocated f(z, y, a)
    @test Base.invokelatest(f, zv, yv, av) ≈ dot(zv, av * yv)
    Base.invokelatest(allocated, f, zv, yv, av)
    @test Base.invokelatest(allocated, f, zv, yv, av) == 0
end

@testset "small rank-3 literal indexing" begin
    @syms a
    literal = SymbolicUtils.Const{SymReal}(reshape([a + i for i in 0:7], 2, 2, 2))
    expr = SymbolicUtils.Term{SymReal}(getindex,
        [literal, SymbolicUtils.Const{SymReal}(1), SymbolicUtils.Const{SymReal}(2), SymbolicUtils.Const{SymReal}(2)]; type = Real)
    ex = Code.fast_toexpr(expr, Dict{Any, Any}())
    @test has_call(ex, Code.fill_sarr)
    f = eval(:(a -> $ex))
    allocated = (f, a) -> @allocated f(a)
    @test Base.invokelatest(f, 0.7) ≈ 6.7
    Base.invokelatest(allocated, f, 0.7)
    @test Base.invokelatest(allocated, f, 0.7) == 0
end

@testset "dot fallback leaves no static broadcast declaration" begin
    @syms y[1:3] B[1:3, 1:6] w[1:6] a
    ex = Code.fast_toexpr(dot(a * y, B * w), Dict{Any, Any}())
    @test !has_call(ex, Code.broadcast_sarray)
    f = eval(:((y, B, w, a) -> $ex))
    yv, Bv, wv, av = [0.1, 0.2, 0.3], reshape(collect(1.0:18.0), 3, 6), collect(0.1:0.1:0.6), 0.7
    @test Base.invokelatest(f, yv, Bv, wv, av) ≈ dot(av * yv, Bv * wv)
end
