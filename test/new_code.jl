using SymbolicUtils, NaNMath
using SymbolicUtils.Code
using Test
using StaticArrays
using LabelledArrays
using SparseArrays
using ReverseDiff
using LinearAlgebra

using SymbolicUtils: BasicSymbolic, Const
import SymbolicUtils: replace_node!
using Moshi.Match: @match
import SymbolicUtils.BasicSymbolicImpl as BSImpl

test_repr(a, b) = @test repr(Base.remove_linenums!(a)) == repr(Base.remove_linenums!(b))

codegen_chain_step(x) = x + 1

function codegen_scalar_chain(x, depth)
    for _ in 1:depth
        x = SymbolicUtils.term(codegen_chain_step, x; type = Real, shape = SymbolicUtils.ShapeVecT())
    end
    return x
end

@testset "Nested ArrayOp classifies shared cache dependencies once" begin
    @syms x[1:3] w[1:3]
    depth = 128
    idx = SymbolicUtils.idxs_for_arrayop(SymReal)[1]
    chain = codegen_scalar_chain(x[idx], depth)
    ir = IRStructure{SymReal}()
    root = SymbolicUtils.populate_ir!(ir, chain)
    deps = Code.LoopIndexDependencies(0)

    classified = IdDict{BasicSymbolic{SymReal}, Int}()
    function classify(expr)
        classified[expr] = get(classified, expr, 0) + 1
        return SymbolicUtils._is_index_variable(expr)
    end
    @test @inferred Code.loop_index_dependent!(deps, classify, ir, root)
    @test count(values(deps.memo)) == depth + 2
    @test all(isone, values(classified))

    inner = @arrayop (j,) w[j]^2
    outer = @arrayop (i,) atan(codegen_scalar_chain(x[i], depth), sum(inner))
    fn = Func([x, w], [], outer)
    f = eval(Code.fast_toexpr(fn, IRStructure{SymReal}(), Dict{Any, Any}()))
    xs, ws = [2.0, 5.0, 11.0], [3.0, 7.0, 13.0]
    @test Base.invokelatest(f, xs, ws) ≈ atan.(xs .+ depth, sum(abs2, ws))
end

codegen_sibling_total(args...) = sum(args)
codegen_sibling_total(v::AbstractArray) = sum(v)

function codegen_sibling_loops(n)
    @syms x[1:3] w[1:3]
    scalars = map(1:n) do k
        inner = @arrayop (j,) w[j] + k
        SymbolicUtils.term(codegen_sibling_total, inner; type = Real, shape = SymbolicUtils.ShapeVecT())
    end
    subtotal = SymbolicUtils.term(codegen_sibling_total, scalars...; type = Real, shape = SymbolicUtils.ShapeVecT())
    return Func([x, w], [], @arrayop((i,), x[i] + subtotal))
end

@testset "Nested ArrayOp cache work scales across sibling loops" begin
    generate(fn) = Code.fast_toexpr(fn, IRStructure{SymReal}(), Dict{Any, Any}())
    small, large = codegen_sibling_loops(128), codegen_sibling_loops(512)
    generate(small)
    generate(large)
    small_bytes = @allocated generate(small)
    large_bytes = @allocated generate(large)
    @test large_bytes < 6 * small_bytes

    xs, ws = [2.0, 5.0, 11.0], [3.0, 7.0, 13.0]
    n = 32
    f = eval(generate(codegen_sibling_loops(n)))
    @test Base.invokelatest(f, xs, ws) == xs .+ (n * sum(ws) + length(ws) * sum(1:n))
end

@testset "Code" begin
    @syms a b c d e p q t x(t) y(t) z(t)
    ir = IRStructure{SymReal}()
    test_repr(
        Code.fast_toexpr(Let([], Assignment(a, b)), ir, Dict()),
        :(
            let
                a = begin
                    local var"##cse#0" = b
                end
            end
        )
    )
    test_repr(
        Code.fast_toexpr(a + b, ir, Dict()),
        quote
            local var"##cse#0" = a
            local var"##cse#1" = b
            local var"##cse#2" = $(+)(var"##cse#0", var"##cse#1")
        end
    )
    test_repr(
        Code.fast_toexpr(a * b * c * d * e, ir, Dict()),
        quote
            local var"##cse#0" = a
            local var"##cse#1" = b
            local var"##cse#2" = c
            local var"##cse#3" = d
            local var"##cse#4" = e
            local var"##cse#5" = $(*)(var"##cse#0", var"##cse#1", var"##cse#2", var"##cse#3", var"##cse#4")
        end
    )
    newsym = eval(
        quote
            let x = $x, y = $y, t = $t
                $(Code.fast_toexpr(x(t) + y(t), ir, Dict()))
            end
        end
    )
    @test operation(newsym) === (+) && issetequal(arguments(newsym), [x(t), y(t)])
    newsym = eval(
        quote
            let x = $x, y = $y, t = $t
                $(Code.fast_toexpr(x(t) + y(t) + x(t + 1), ir, Dict()))
            end
        end
    )
    @test operation(newsym) === (+) && issetequal(arguments(newsym), [x(t), y(t), x(1 + t)])

    test_repr(
        Code.fast_toexpr(Let([a ← 3, b ← 1 + a], a + b), ir, Dict()),
        :(
            let a = begin
                    __miscₛᵧₘ0 = 3
                end, b = begin
                    local var"##cse#0" = 1
                    local var"##cse#1" = a
                    local var"##cse#2" = $(+)(var"##cse#0", var"##cse#1")
                end
                local var"##cse#0" = a
                local var"##cse#1" = b
                local var"##cse#2" = $(+)(var"##cse#0", var"##cse#1")
            end
        )
    )
    newsym = eval(Code.fast_toexpr(Let([a ← 3, b ← 1 + a], a + b), ir, Dict()))
    @test isequal(newsym, 7)

    test_repr(
        Code.fast_toexpr(Func([], [], a + b), ir, Dict()),
        :(
            function ()
                begin
                    local var"##cse#0" = a
                    local var"##cse#1" = b
                    local var"##cse#2" = $(+)(var"##cse#0", var"##cse#1")
                end
            end
        )
    )

    newf = eval(
        Code.fast_toexpr(
            Func([x(t), x, a, t], [b ← a + 2, y(t) ← b], x(t) + x(t + 1) + b + y(t)), ir, Dict()
        )
    )
    newsym = newf(x(t), x, a, t; var"y(t)" = y(t))
    @test operation(newsym) === (+) && issetequal(arguments(newsym), [x(t), x(1 + t), a, y(t), Const{SymReal}(2)])

    fexpr1 = Code.fast_toexpr(
        Func(
            [
                DestructuredArgs([x, x(t), t], :state),
                DestructuredArgs((a, b), :params),
            ], [],
            x(t + 1) + x(t) + a + b
        ), ir, Dict()
    )
    newf = eval(fexpr1)
    newsym = newf([x, x(t), t], [a, b])
    @test operation(newsym) === (+) && issetequal(arguments(newsym), [x(t + 1), x(t), a, b])

    fexpr2 = Code.fast_toexpr(
        Func(
            [
                DestructuredArgs([x, x(t), t], :state, create_bindings = false),
                DestructuredArgs((a, b), :params, create_bindings = false),
            ], [],
            x(t + 1) + x(t) + a + b
        ), ir, Dict()
    )
    newf = eval(fexpr2)
    newsym = newf([x, x(t), t], [a, b])
    @test operation(newsym) === (+) && issetequal(arguments(newsym), [x(t + 1), x(t), a, b])
    @test fexpr1 != fexpr2

    fexpr = Code.fast_toexpr(Func([], [], :(rand()), [Expr(:meta, :inline)]), ir, Dict())
    @test any(isequal(Expr(:meta, :inline)), fexpr.args[2].args)

    ex = Code.fast_toexpr(Func([DestructuredArgs([x, x(t)], :state, inbounds = true)], [], x(t + 1) + x(t)), ir, Dict())
    ex = Base.remove_linenums!(ex)
    for e in ex.args[2].args[1].args[[1, 2]]
        @test occursin("@inbounds", repr(e.args[2]))
    end

    test_repr(
        Code.fast_toexpr(Let([], SetArray(false, a, [x(t), AtIndex(9, b), AtIndex(10, d), c])), ir, Dict()),
        :(
            let
                local var"##cse#0" = a
                local var"##cse#1" = x
                local var"##cse#2" = t
                local var"##cse#3" = var"##cse#1"(var"##cse#2")
                __miscₛᵧₘ0 = 9
                local var"##cse#4" = b
                __miscₛᵧₘ1 = 10
                local var"##cse#5" = d
                local var"##cse#6" = c
                __miscₛᵧₘ3 = begin
                    var"##cse#0"[1] = var"##cse#3"
                    var"##cse#0"[__miscₛᵧₘ0] = var"##cse#4"
                    var"##cse#0"[__miscₛᵧₘ1] = var"##cse#5"
                    var"##cse#0"[4] = var"##cse#6"
                    __miscₛᵧₘ2 = nothing
                end
            end
        )
    )
    @test Code.fast_toexpr(SetArray(true, a, [x(t), AtIndex(9, b), c]), ir, Dict()).head == :macrocall

    for fname in (:sin, :cos, :tan, :asin, :acos, :acosh, :atanh, :log, :log2, :log10, :log1p, :sqrt)
        f = getproperty(Base, fname)
        test_repr(
            Code.fast_toexpr(f(a), ir, Dict()), quote
                local var"##cse#0" = a
                local var"##cse#1" = $(f)(var"##cse#0")
            end
        )
        test_repr(
            Code.fast_toexpr(f(a), ir, Dict{Any, Any}(:nanmath => true)), quote
                local var"##cse#0" = a
                local var"##cse#1" = $(GlobalRef(NaNMath, fname))(var"##cse#0")
            end
        )

        nanmath_f = getproperty(NaNMath, fname)
        test_repr(
            Code.fast_toexpr(nanmath_f(a), ir, Dict()), quote
                local var"##cse#0" = a
                local var"##cse#1" = $nanmath_f(var"##cse#0")
            end
        )
        test_repr(
            Code.fast_toexpr(nanmath_f(a), ir, Dict{Any, Any}(:nanmath => true)), quote
                local var"##cse#0" = a
                local var"##cse#1" = $nanmath_f(var"##cse#0")
            end
        )
    end

    test_repr(
        Code.fast_toexpr(a^b, ir, Dict()), quote
            local var"##cse#0" = a
            local var"##cse#1" = b
            local var"##cse#2" = $(^)(var"##cse#0", var"##cse#1")
        end
    )
    test_repr(
        Code.fast_toexpr(a^b, ir, Dict{Any, Any}(:nanmath => true)), quote
            local var"##cse#0" = a
            local var"##cse#1" = b
            local var"##cse#2" = $(NaNMath.pow)(var"##cse#0", var"##cse#1")
        end
    )
    test_repr(
        Code.fast_toexpr(NaNMath.pow(a, b), ir, Dict()), quote
            local var"##cse#0" = a
            local var"##cse#1" = b
            local var"##cse#2" = $(NaNMath.pow)(var"##cse#0", var"##cse#1")
        end
    )
    test_repr(
        Code.fast_toexpr(NaNMath.pow(a, b), ir, Dict{Any, Any}(:nanmath => true)), quote
            local var"##cse#0" = a
            local var"##cse#1" = b
            local var"##cse#2" = $(NaNMath.pow)(var"##cse#0", var"##cse#1")
        end
    )

    test_repr(
        Code.fast_toexpr(a^2, ir, Dict()), quote
            local var"##cse#0" = a
            local var"##cse#1" = $(Base.literal_pow)($(^), var"##cse#0", $(Val)(2))
        end
    )
    test_repr(
        Code.fast_toexpr(a^2, ir, Dict{Any, Any}(:nanmath => true)), quote
            local var"##cse#0" = a
            local var"##cse#1" = $(Base.literal_pow)($(^), var"##cse#0", $(Val)(2))
        end
    )
    test_repr(
        Code.fast_toexpr(NaNMath.pow(a, 2), ir, Dict()), quote
            local var"##cse#0" = a
            local var"##cse#1" = $(Base.literal_pow)($(^), var"##cse#0", $(Val)(2))
        end
    )
    test_repr(
        Code.fast_toexpr(NaNMath.pow(a, 2), ir, Dict{Any, Any}(:nanmath => true)), quote
            local var"##cse#0" = a
            local var"##cse#1" = $(Base.literal_pow)($(^), var"##cse#0", $(Val)(2))
        end
    )

    test_repr(
        Code.fast_toexpr(a^-1, ir, Dict()),
        quote
            local var"##cse#0" = 1
            local var"##cse#1" = a
            local var"##cse#2" = $(/)(var"##cse#0", var"##cse#1")
        end
    )
    test_repr(
        Code.fast_toexpr(a^-1, ir, Dict{Any, Any}(:nanmath => true)), quote
            local var"##cse#0" = 1
            local var"##cse#1" = a
            local var"##cse#2" = $(/)(var"##cse#0", var"##cse#1")
        end
    )
    test_repr(
        Code.fast_toexpr(NaNMath.pow(a, -1), ir, Dict()), quote
            local var"##cse#0" = 1
            local var"##cse#1" = a
            local var"##cse#2" = $(/)(var"##cse#0", var"##cse#1")
        end
    )
    test_repr(
        Code.fast_toexpr(NaNMath.pow(a, -1), ir, Dict{Any, Any}(:nanmath => true)),
        quote
            local var"##cse#0" = 1
            local var"##cse#1" = a
            local var"##cse#2" = $(/)(var"##cse#0", var"##cse#1")
        end
    )

    test_repr(
        Code.fast_toexpr(a^-2, ir, Dict()),
        quote
            local var"##cse#0" = 1
            local var"##cse#1" = a
            local var"##cse#2" = $(Base.literal_pow)($(^), var"##cse#1", $(Val)(2))
            local var"##cse#3" = $(/)(var"##cse#0", var"##cse#2")
        end
    )
    test_repr(
        Code.fast_toexpr(a^-2, ir, Dict{Any, Any}(:nanmath => true)),
        quote
            local var"##cse#0" = 1
            local var"##cse#1" = a
            local var"##cse#2" = $(Base.literal_pow)($(^), var"##cse#1", $(Val)(2))
            local var"##cse#3" = $(/)(var"##cse#0", var"##cse#2")
        end
    )
    test_repr(
        Code.fast_toexpr(NaNMath.pow(a, -2), ir, Dict()),
        quote
            local var"##cse#0" = 1
            local var"##cse#1" = a
            local var"##cse#2" = $(Base.literal_pow)($(^), var"##cse#1", $(Val)(2))
            local var"##cse#3" = $(/)(var"##cse#0", var"##cse#2")
        end
    )
    test_repr(
        Code.fast_toexpr(NaNMath.pow(a, -2), ir, Dict{Any, Any}(:nanmath => true)),
        quote
            local var"##cse#0" = 1
            local var"##cse#1" = a
            local var"##cse#2" = $(Base.literal_pow)($(^), var"##cse#1", $(Val)(2))
            local var"##cse#3" = $(/)(var"##cse#0", var"##cse#2")
        end
    )

    @test eval(
        quote
            let a = 1, b = 2, arr = [1, 2]
                $(Code.fast_toexpr(Let([], MakeArray([a, b, a + b], :arr)), ir, Dict()))
            end
        end
    ) == [1, 2, 3]

    @test eval(
        Code.fast_toexpr(
            Let([a ← 1, b ← 2, :arr ← [1, 2]], MakeArray([a, b, a + b, a / b], :arr)), ir, Dict()
        )
    ) == [1, 2, 3, 1 / 2]

    test_repr(
        Code.fast_toexpr(
            Let(
                [DestructuredArgs([x(t), b, c], :foo) ← [3, 3, [1, 4]], DestructuredArgs([p, q], c)],
                x(t) + a + b + c
            ), ir, Dict{Any, Any}(:readable_variables => true)
        ),
        :(
            let foo = begin
                    __miscₛᵧₘ0 = Vector{Any}
                    __miscₛᵧₘ1 = 3
                    __miscₛᵧₘ2 = 3
                    __miscₛᵧₘ3 = Vector{$(Int)}
                    __miscₛᵧₘ4 = 1
                    __miscₛᵧₘ5 = 4
                    __miscₛᵧₘ6 = $(SymbolicUtils.Code.create_array)(__miscₛᵧₘ3, nothing, $(Val){1}(), $(Val){(2,)}(), __miscₛᵧₘ4, __miscₛᵧₘ5)
                    __miscₛᵧₘ7 = $(SymbolicUtils.Code.create_array)(__miscₛᵧₘ0, nothing, $(Val){1}(), $(Val){(3,)}(), __miscₛᵧₘ1, __miscₛᵧₘ2, __miscₛᵧₘ6)
                end, var"x(t)" = begin
                    __miscₛᵧₘ0 = foo[1]
                end, b = begin
                    __miscₛᵧₘ0 = foo[2]
                end, c = begin
                    __miscₛᵧₘ0 = foo[3]
                end, p = begin
                    __miscₛᵧₘ0 = c[1]
                end, q = begin
                    __miscₛᵧₘ0 = c[2]
                end
                local var"##cse#0" = a
                local var"##cse#1" = b
                local var"##cse#2" = c
                local var"##cse#3" = var"x(t)"
                local var"##cse#4" = $(+)(var"##cse#0", var"##cse#1", var"##cse#2", var"##cse#3")
            end
        )
    )

    test_repr(
        Code.fast_toexpr(Func([DestructuredArgs([a, b], c, inds = [:a, :b])], [], a + b), ir, Dict()),
        Expr(
            :function,
            Expr(:tuple, c),
            quote
                begin
                    a = begin
                        __miscₛᵧₘ0 = c.a
                    end
                    b = begin
                        __miscₛᵧₘ0 = c.b
                    end
                    local var"##cse#0" = a
                    local var"##cse#1" = b
                    local var"##cse#2" = $(+)(var"##cse#0", var"##cse#1")
                end
            end
        )
    )

    @syms arr

    @test eval(
        Code.fast_toexpr(
            Let([a ← 1, b ← 2, arr ← [1, 2]], MakeArray([a, b, a + b, a / b], arr)), ir, Dict()
        )
    ) == [1, 2, 3, 1 / 2]

    @test eval(
        Code.fast_toexpr(
            Let([a ← 1, b ← 2, arr ← [1, 2]], MakeArray(view([a, b, a + b, a / b], :), arr)), ir, Dict()
        )
    ) == [1, 2, 3, 1 / 2]

    @test eval(
        Code.fast_toexpr(
            Let(
                [a ← 1, b ← 2, arr ← [1, 2]],
                MakeArray(PermutedDimsArray([a b; a + b a / b], (1, 2)), arr)
            ), ir, Dict()
        )
    ) == [1 2; 3 1 / 2]

    @test eval(
        Code.fast_toexpr(
            Let([a ← 1, b ← 2, arr ← [1, 2]], MakeArray(transpose([a b; a + b a / b]), arr)), ir, Dict()
        )
    ) == [1 3; 2 1 / 2]

    @test eval(
        Code.fast_toexpr(
            Let([a ← 1, b ← 2, arr ← [1, 2]], MakeArray(UpperTriangular([a b; a + b a / b]), arr)), ir, Dict()
        )
    ) == [1 2; 0 1 / 2]

    @test eval(
        Code.fast_toexpr(
            Let([a ← 1, b ← 2, arr ← [1, 2]], MakeArray([a b; a + b a / b], arr)), ir, Dict()
        )
    ) == [1 2; 3 1 / 2]

    @test eval(
        Code.fast_toexpr(
            Let([a ← 1, b ← 2, arr ← @SVector([1, 2])], MakeArray([a, b, a + b, a / b], arr)), ir, Dict()
        )
    ) === @SVector [1, 2, 3, 1 / 2]

    @test eval(
        Code.fast_toexpr(
            Let([a ← 1, b ← 2, arr ← @SVector([1, 2])], MakeArray([a b; a + b a / b], arr)), ir, Dict()
        )
    ) === @SMatrix [1 2; 3 1 / 2]

    @test eval(
        Code.fast_toexpr(
            Let(
                [a ← 1, b ← 2, arr ← @SLVector((:a, :b))(@SVector[1, 2])],
                MakeArray([a + b, a / b], arr)
            ), ir, Dict()
        )
    ) === @SLVector((:a, :b))(@SVector [3, 1 / 2])

    trackedarr = eval(
        Code.fast_toexpr(
            Let(
                [a ← ReverseDiff.track(1.0), b ← 2, arr ← ReverseDiff.track(ones(2))],
                MakeArray([a + b, a / b], arr)
            ), ir, Dict()
        )
    )
    @test trackedarr isa ReverseDiff.TrackedArray
    @test trackedarr == [3, 1 / 2]

    trackedarr = eval(
        Code.fast_toexpr(
            Let(
                [a ← ReverseDiff.track(1.0), b ← 2, arr ← ReverseDiff.track(ones(2))],
                MakeArray([a b; a + b a / b], arr)
            ), ir, Dict()
        )
    )
    @test trackedarr isa ReverseDiff.TrackedArray
    @test trackedarr == [1 2; 3 1 / 2]

    R1 = eval(
        Code.fast_toexpr(
            Let([a ← 1, b ← 2, arr ← @MVector([1, 2])], MakeArray([a, b, a + b, a / b], arr)), ir, Dict()
        )
    )
    @test R1 == (@MVector [1, 2, 3, 1 / 2]) && R1 isa MVector

    R2 = eval(
        Code.fast_toexpr(
            Let([a ← 1, b ← 2, arr ← @MVector([1, 2])], MakeArray([a b; a + b a / b], arr)), ir, Dict()
        )
    )
    @test R2 == (@MArray [1 2; 3 1 / 2]) && R2 isa MMatrix

    mksp = MakeSparseArray(
        sparse(
            [1, 2, 31, 32, 2],
            [1, 2, 31, 32, 2],
            [a, b, a + b, a / b, a - b + e]
        )
    )
    reference = sparse(
        [1, 2, 31, 32],
        [1, 2, 31, 32],
        [a, a + e, a + b, a / b]
    )

    test_repr(mksp.array, reference)

    test_repr(
        Code.fast_toexpr(Let([], mksp), ir, Dict()),
        :(
            let
                local var"##cse#0" = (4,)
                local var"##cse#1" = a
                local var"##cse#2" = e
                local var"##cse#3" = $(+)(var"##cse#1", var"##cse#2")
                local var"##cse#4" = b
                local var"##cse#5" = $(+)(var"##cse#1", var"##cse#4")
                local var"##cse#6" = $(/)(var"##cse#1", var"##cse#4")
                local var"##cse#7" = $(SymbolicUtils.array_literal)(var"##cse#0", var"##cse#1", var"##cse#3", var"##cse#5", var"##cse#6")
                __miscₛᵧₘ0 = $(sparse)([1, 2, 31, 32], [1, 2, 31, 32], var"##cse#7", 32, 32)
            end
        )
    )

    spvec = sparsevec([5], [a], 10)

    test_repr(
        Code.fast_toexpr(Let([], MakeSparseArray(spvec)), ir, Dict()),
        :(
            let
                local var"##cse#0" = (1,)
                local var"##cse#1" = a
                local var"##cse#2" = $(SymbolicUtils.array_literal)(var"##cse#0", var"##cse#1")
                __miscₛᵧₘ0 = $(SparseVector)(10, [5], var"##cse#2")
            end
        )
    )

    test_repr(
        Code.fast_toexpr(Let([], MakeTuple((a, b, a + b))), ir, Dict()),
        :(
            let
                local var"##cse#0" = a
                local var"##cse#1" = b
                local var"##cse#2" = $(+)(var"##cse#0", var"##cse#1")
                __miscₛᵧₘ0 = (var"##cse#0", var"##cse#1", var"##cse#2")
            end
        )
    )

    let
        @syms a b
        f = eval(Code.fast_toexpr(Func([a + b], [], a + b), ir, Dict()))
        @test @invokelatest(f(1)) == 1
        @test @invokelatest(f(2)) == 2

        f = eval(Code.fast_toexpr(Func([a, b], [], sqrt(a - b)), ir, Dict{Any, Any}(:nanmath => true)))
        @test isnan(@invokelatest f(0, 10))
        @test @invokelatest(f(10, 2)) ≈ sqrt(8)
    end

    let
        io = IOBuffer()
        twoπ = Base.Irrational{:twoπ}()
        for q in Base.Irrational[Base.MathConstants.catalan, Base.MathConstants.γ, π, Base.MathConstants.φ, ℯ, twoπ]
            Base.show(io, q)
            s1 = String(take!(io))
            SymbolicUtils.show_term(io, SymbolicUtils.Term{SymReal}(identity, [q]))
            s2 = String(take!(io))
            @test s1 == s2
        end
    end

    let
        @syms a b
        t = term(sum, [a, b, a + b, 3a + 2b, sqrt(b)]; type = Number)
        f = eval(Code.fast_toexpr(Func([a, b], [], t), ir, Dict()))
        @test @invokelatest(f(1.0, 2.0)) ≈ 13.0 + sqrt(2)
    end
end

@testset "constant integer powers use `literal_pow`" begin
    @syms a::Real x[1:3]::Real
    ir = IRStructure{SymReal}()
    test_repr(
        Code.fast_toexpr(a^Int32(3), ir, Dict()), quote
            local var"##cse#0" = a
            local var"##cse#1" = $(Base.literal_pow)($(^), var"##cse#0", $(Val)(3))
        end
    )
    test_repr(
        Code.fast_toexpr(x .^ 2, ir, Dict()), quote
            local var"##cse#0" = x
            local var"##cse#1" = $(Code.fused_materialize)($(Base.Broadcast.broadcasted)($(Base.literal_pow), $(^), var"##cse#0", $(Val)(2)))
        end
    )

    for n in 2:5
        f = eval(Code.fast_toexpr(Func([a], [], a^n), ir, Dict()))
        for v in (0.1, 1.3, -2.7, 1.3f0, 5)
            @test @invokelatest(f(v)) ≈ v^n
            n == 2 && @test @invokelatest(f(v)) === v^n
        end
    end
    g = eval(Code.fast_toexpr(Func([x], [], x .^ 2), ir, Dict()))
    @test @invokelatest(g([1.0, 2.0, 3.0])) == [1.0, 4.0, 9.0]
    v = [1.0, 2.0, 3.0]
    allocated(f) = (f(v); @allocated f(v))
    @test @invokelatest(allocated(g)) < 2 * allocated(w -> w .^ 2)
    g = eval(Code.fast_toexpr(Func([x], [], x .^ 2.5), ir, Dict()))
    @test @invokelatest(g([1.0, 4.0, 9.0])) ≈ [1.0, 32.0, 243.0]
end

@testset "constant integer powers opt out of `literal_pow`" begin
    @syms a::Real x[1:3]::Real
    ir = IRStructure{SymReal}()
    no_lit = Dict{Any, Any}(Code.USE_LITERAL_POW_KEY => false)
    test_repr(
        Code.fast_toexpr(a^3, ir, no_lit), quote
            local var"##cse#0" = a
            local var"##cse#1" = $(^)(var"##cse#0", 3)
        end
    )
    test_repr(
        Code.fast_toexpr(x .^ 2, ir, no_lit), quote
            local var"##cse#0" = $(^)
            local var"##cse#1" = x
            local var"##cse#2" = 2
            local var"##cse#3" = $(broadcast)(var"##cse#0", var"##cse#1", var"##cse#2")
        end
    )

    f = eval(Code.fast_toexpr(Func([a], [], a^3), ir, no_lit))
    @test @invokelatest(f(1.3)) === 1.3^3
    g = eval(Code.fast_toexpr(Func([x], [], x .^ 2), ir, no_lit))
    @test @invokelatest(g([1.0, 2.0, 3.0])) == [1.0, 4.0, 9.0]
end

@testset "Sparse array CSE" begin
    @syms x y z
    ir = IRStructure{SymReal}()
    arr = BS[x^2 + y^2 0 0; 0 sin(y^2 + z^2) 0; 0 0 z^2 + x^2]
    sarr = sparse(arr)
    fn = eval(Code.fast_toexpr(Func([x, y, z], [], sarr), ir, Dict()))

    expected = eval(toexpr(Let([x ← 1, y ← 2, z ← 3], sarr)))
    @test fn(1, 2, 3) ≈ expected
end

@testset "CSE does not alias constants with function arguments" begin
    # When build_function is given argument arrays containing constants (e.g., zeros
    # from erased cache variables), CSE should not replace identical constants in the
    # expression body with references to those argument positions. This is a regression
    # test for https://github.com/JuliaSymbolics/Symbolics.jl/issues/1811.
    @syms x1 x2 x3 x4 x5 x6
    x_vars = [x1, x2, x3, x4, x5, x6]
    ir = IRStructure{SymReal}()
    # A sparse diagonal jacobian-like expression
    ZERO = SymbolicUtils.Const{SymReal}(0)
    expr = fill(ZERO, 12, 6)
    for i in 1:6
        expr[i, i] = cos(x_vars[i])
        expr[i + 6, i] = -sin(x_vars[i])
    end
    # Second argument is all-zeros (simulating erased cache variables passed to build_function)
    zero_args = [SymbolicUtils.Const{SymReal}(0) for _ in 1:12]
    f_cse = eval(
        Code.fast_toexpr(
            Func(
                [
                    DestructuredArgs(x_vars, :arg1, inbounds = true, create_bindings = false),
                    DestructuredArgs(zero_args, :arg2, inbounds = true, create_bindings = false),
                ],
                [], MakeArray(expr, Array)
            ), ir, Dict()
        )
    )
    # Call with non-zero values for arg2 to expose incorrect aliasing
    result = @invokelatest f_cse(collect(1.0:6.0), ones(12) * 99.0)
    @test result[1, 2] == 0.0  # off-diagonal should be 0, NOT 99.0
    @test result[2, 1] == 0.0
    @test result[1, 1] ≈ cos(1.0)
    @test result[2, 2] ≈ cos(2.0)
end

@testset "`AtIndex` with symbolic index" begin
    @syms a b c::Matrix{Int}
    ir = IRStructure{SymReal}()
    ex = Let([], SetArray(false, c, [AtIndex(MakeArray([a, b], Array), [a + b, a - b])]))
    expr = quote
        let a = 1, b = 2, c = zeros(Int, 3, 3)
            $(Code.fast_toexpr(ex, ir, Dict()))
            c
        end
    end
    arr = eval(expr)
    @test arr[1] == 3
    @test arr[2] == -1
    for i in 3:length(arr)
        @test arr[i] == 0
    end
end

@testset "`ForLoop`" begin
    @syms a b c::Vector{Int}
    ir = IRStructure{SymReal}()
    ex = ForLoop(a, term(range, b^2, b^2 + 3), SetArray(false, c, [AtIndex(a, a + 1)]))
    expr = quote
        let b = 2, c = zeros(Int, 10)
            $(Code.fast_toexpr(ex, ir, Dict()))
            c
        end
    end
    arr = eval(expr)
    @test arr[4] == 5
    @test arr[5] == 6
    @test arr[6] == 7
    @test arr[7] == 8
    @test all(iszero, arr[1:3])
    @test all(iszero, arr[8:end])
end

@testset "`SetArray` with `return_arr`" begin
    @syms a b c::Vector{Int}
    ir = IRStructure{SymReal}()
    ex = Let([], SetArray(false, c, [3, 2, 1], false))
    expr = quote
        let b = 2, c = zeros(Int, 3)
            $(Code.fast_toexpr(ex, ir, Dict()))
        end
    end
    @test eval(expr) === nothing
    ex = Let([], SetArray(false, c, [3, 2, 1], true))
    expr = quote
        let b = 2, c = zeros(Int, 3)
            $(Code.fast_toexpr(ex, ir, Dict()))
        end
    end
    @test eval(expr) == [3, 2, 1]
end

@testset "`@arrayop` with `accumulate = false`" begin
    @syms x[1:3] y[1:3] A[1:2, 1:3]
    eval_twice(ex, args...) = map(1:2) do _
        Base.invokelatest(eval(Code.fast_toexpr(Func([x, y, A], [], ex), IRStructure{SymReal}(), Dict{Any, Any}())), args...)
    end
    xv, yv, Av = [1.0, 2.0, 3.0], [4.0, 5.0, 6.0], [-7.0 -4.0 -9.0; -6.0 -8.0 -3.0]
    for alloc in (Returns(fill(NaN, 3)), ones)
        for (ex, expected) in (
                (@arrayop((i,), x[i] * y[i], accumulate = false), xv .* yv),
                (@arrayop((i,), x[i] * y[j], accumulate = false), xv .* sum(yv)),
            )
            @test eval_twice(Code.with_allocator(alloc, ex), xv, yv, Av) == [expected, expected]
        end
    end
    for (reducer, expected) in ((+, [-20.0, -17.0]), (max, [-4.0, -3.0]))
        ex = Code.with_allocator(Returns(fill(NaN, 2)), @arrayop (i,) A[i, j] reduce = reducer accumulate = false)
        @test eval_twice(ex, xv, yv, Av) == [expected, expected]
    end
    # The entries of this buffer can't be read before they are written.
    ex = @arrayop (i,) x[i] * y[j] accumulate = false
    ex = Code.with_allocator(sz -> Vector{BigFloat}(undef, sz), ex)
    @test only(unique(eval_twice(ex, xv, yv, Av))) == big.(xv .* sum(yv))
    # The default adds to the contents of the buffer.
    ex = Code.with_allocator(Returns(ones(3)), @arrayop (i,) x[i] * y[i])
    @test eval_twice(ex, xv, yv, Av)[2] == 1 .+ 2 .* xv .* yv
end

@testset "`with_allocator`" begin
    @testset "`array_literal`" begin
        @syms x y z
        ir = IRStructure{SymReal}()
        arr = SymbolicUtils.Const{SymReal}([x, y + 2x^2 + sin(z), 2z + 1])
        wrapped = Code.with_allocator(ones, arr)
        test_repr(
            Code.fast_toexpr(wrapped, ir, Dict()),
            quote
                local var"##cse#0" = ones
                local var"##cse#1" = var"##cse#0"((3,))
                local var"##cse#2" = x
                local var"##cse#3" = z
                local var"##cse#4" = $(sin)(var"##cse#3")
                local var"##cse#5" = y
                local var"##cse#6" = 2
                local var"##cse#7" = $(Base.literal_pow)($(^), var"##cse#2", $(Val)(2))
                local var"##cse#8" = $(*)(var"##cse#6", var"##cse#7")
                local var"##cse#9" = $(+)(var"##cse#4", var"##cse#5", var"##cse#8")
                local var"##cse#10" = 1
                local var"##cse#11" = $(*)(var"##cse#6", var"##cse#3")
                local var"##cse#12" = $(+)(var"##cse#10", var"##cse#11")
                __miscₛᵧₘ0 = $(Code.fill_arr!)(var"##cse#1", $Val($((3,))), var"##cse#2", var"##cse#9", var"##cse#12")
            end
        )

        reference = eval(
            quote
                let x = 1, y = 2, z = 3
                    $(Code.fast_toexpr(arr, ir, Dict()))
                end
            end
        )
        value = eval(
            quote
                let x = 1, y = 2, z = 3
                    $(Code.fast_toexpr(wrapped, ir, Dict()))
                end
            end
        )
        @test isequal(reference, value)
    end

    @testset "bare `@arrayop` after a wrapped one" begin
        @syms x[1:3] y[1:3]
        wrapped = Code.with_allocator(zeros, @arrayop (i,) x[i] * y[i])
        bare = @arrayop (i,) x[i] + y[i]
        ir = IRStructure{SymReal}()
        expr = Code.fast_toexpr(sum(wrapped) + sum(bare), ir, Dict())
        result = eval(
            quote
                let x = [1.0, 2.0, 3.0], y = [4.0, 5.0, 6.0]
                    $expr
                end
            end
        )
        @test result ≈ 53.0
    end

    @testset "`@arrayop`" begin
        @syms x[1:3] y[1:3]
        ir = IRStructure{SymReal}()
        arr = @arrayop (i,) x[i] * y[i]
        wrapped = Code.with_allocator(ones, arr)
        @test isequal(collect(arr), collect(wrapped))
        test_repr(
            Code.fast_toexpr(wrapped, ir, Dict()),
            quote
                local var"##cse#0" = ones
                local var"##cse#1" = var"##cse#0"((3,))
                _ = begin
                    for _1 in 1:1:3
                        begin
                            local var"##cse#2" = x
                            local var"##cse#3" = var"##cse#2"[_1]
                            local var"##cse#4" = y
                            local var"##cse#5" = var"##cse#4"[_1]
                            local var"##cse#6" = $(*)(var"##cse#3", var"##cse#5")
                            __accum = $(+)(var"##cse#1"[$(CartesianIndex)(_1)], var"##cse#6")
                            _ = (var"##cse#1"[$(CartesianIndex)(_1)] = __accum)
                        end
                    end
                end
                __miscₛᵧₘ0 = var"##cse#1"
            end
        )
    end

    @testset "`@arrayop` computes loop-invariant arrays once" begin
        @syms x[1:3] y[1:3]
        ncalls = Ref(0)
        double = v -> (ncalls[] += 1; 2 .* v)
        dx = SymbolicUtils.term(double, x; type = Vector{Real}, shape = SymbolicUtils.ShapeVecT((1:3,)))
        expr = sum(@arrayop (i,) dx[i] + y[i])
        f = eval(Code.fast_toexpr(Func([x, y], [], expr), IRStructure{SymReal}(), Dict()))
        @test @invokelatest(f([1.0, 2.0, 3.0], [4.0, 5.0, 6.0])) == 27.0
        @test ncalls[] == 1
        @syms c::Real
        sq = v -> (ncalls[] += 1; sqrt.(v))
        sx = SymbolicUtils.term(sq, x; type = Vector{Real}, shape = SymbolicUtils.ShapeVecT((1:3,)))
        g = eval(Code.fast_toexpr(Func([c, x], [], sum(@arrayop (i,) ifelse_branching(c > 0, sx[i], x[i]))), IRStructure{SymReal}(), Dict()))
        ncalls[] = 0
        @test @invokelatest(g(-1.0, [-1.0, -2.0, -3.0])) == -6.0
        @test ncalls[] == 0
        h = eval(Code.fast_toexpr(Func([c, x], [], sum(@arrayop (i,) x[i] + ifelse_branching(c > 0, sx[1], c))), IRStructure{SymReal}(), Dict()))
        @test @invokelatest(h(1.0, [4.0, 9.0, 16.0])) == 35.0
        @test ncalls[] == 1
        ncalls[] = 0
        @test @invokelatest(h(-1.0, [4.0, 9.0, 16.0])) == 26.0
        @test ncalls[] == 0

        rows = @arrayop (i, j) SymbolicUtils.term(
            getindex,
            SymbolicUtils.term(identity, x[i] .+ y; type = Vector{Real}, shape = SymbolicUtils.shape(y)),
            j; type = Real, shape = SymbolicUtils.ShapeVecT()
        ) i in 1:3
        row_fn = eval(Code.fast_toexpr(Func([x, y], [], rows), IRStructure{SymReal}(), Dict()))
        xs, ys = [2.0, 5.0, 11.0], [3.0, 7.0, 13.0]
        @test @invokelatest(row_fn(xs, ys)) == [xi + yj for xi in xs, yj in ys]
    end

    @testset "bare `@arrayop` after `with_allocator` (issue #1151)" begin
        @syms x[1:3] y[1:3]
        wrapped = Code.with_allocator(zeros, @arrayop (i,) x[i] * y[i])
        bare = @arrayop (i,) x[i] + y[i]
        # The order of the two must not matter.
        for expr in (sum(wrapped) + sum(bare), sum(bare) + sum(wrapped))
            result = eval(
                quote
                    let x = [1.0, 2.0, 3.0], y = [4.0, 5.0, 6.0]
                        $(Code.fast_toexpr(expr, IRStructure{SymReal}(), Dict()))
                    end
                end
            )
            @test result ≈ 53.0
        end
        # `reset_allocator!` must restore the absence of an allocator, not store `nothing`.
        rewrites = Dict{Any, Any}()
        Code.fast_toexpr(sum(wrapped), IRStructure{SymReal}(), rewrites)
        @test !haskey(rewrites, Code.ALLOCATOR_REWRITES_KEY)
    end

    @testset "`Func` and `Assignment` return an `@arrayop` result" begin
        @syms x[1:3] y[1:3] z
        arr = @arrayop (i,) x[i] * y[i]
        xv, yv = [1.0, 2.0, 3.0], [4.0, 5.0, 6.0]
        for fn in (
                Func([x, y], [], arr), Func([x, y], [], Let([Assignment(z, arr)], z, true)),
                Func([x, y, Assignment(z, arr)], [], z), Func([x, y], [Assignment(z, arr)], z),
            )
            f = eval(Code.fast_toexpr(fn, IRStructure{SymReal}(), Dict()))
            @test @invokelatest(f(xv, yv)) == xv .* yv
        end
    end

    @testset "`Fill`" begin
        @syms x::Real
        ir = IRStructure{SymReal}()
        f1d = SymbolicUtils.Fill(SymbolicUtils.ShapeVecT((1:3,)))
        expr1d = f1d(x)

        xv = 2.0
        result1d = eval(
            quote
                let x = $xv
                    $(Code.fast_toexpr(expr1d, ir, Dict()))
                end
            end
        )
        @test result1d == fill(xv, 3)

        wrapped1d = Code.with_allocator(ones, expr1d)
        result1d_wa = eval(
            quote
                let x = $xv
                    $(Code.fast_toexpr(wrapped1d, ir, Dict()))
                end
            end
        )
        @test result1d_wa == fill(xv, 3)

        f2d = SymbolicUtils.Fill(SymbolicUtils.ShapeVecT((1:2, 1:4)))
        expr2d = f2d(x)
        result2d = eval(
            quote
                let x = $xv
                    $(Code.fast_toexpr(expr2d, ir, Dict()))
                end
            end
        )
        @test result2d == fill(xv, 2, 4)

        wrapped2d = Code.with_allocator(ones, expr2d)
        result2d_wa = eval(
            quote
                let x = $xv
                    $(Code.fast_toexpr(wrapped2d, ir, Dict()))
                end
            end
        )
        @test result2d_wa == fill(xv, 2, 4)
    end

    @testset "`Returns(buf)` allocator" begin
        @syms x y z buf[1:3]
        ir = IRStructure{SymReal}()
        arr = SymbolicUtils.Const{SymReal}([x, y, z])
        returns_alloc = SymbolicUtils.Term{SymReal}(Returns{SymReal}, (buf,))

        test_repr(
            Code.fast_toexpr(arr, ir, Dict{Any, Any}(Code.ALLOCATOR_REWRITES_KEY => returns_alloc)),
            quote
                local var"##cse#0" = buf
                local var"##cse#1" = var"##cse#0"
                local var"##cse#2" = x
                local var"##cse#3" = y
                local var"##cse#4" = z
                __miscₛᵧₘ0 = $(Code.fill_arr!)(var"##cse#1", $Val($((3,))), var"##cse#2", var"##cse#3", var"##cse#4")
            end
        )

        reference = eval(
            quote
                let x = 1.0, y = 2.0, z = 3.0
                    $(Code.fast_toexpr(arr, ir, Dict{Any, Any}()))
                end
            end
        )
        result = eval(
            quote
                let x = 1.0, y = 2.0, z = 3.0, buf = zeros(3)
                    $(Code.fast_toexpr(arr, ir, Dict{Any, Any}(Code.ALLOCATOR_REWRITES_KEY => SymbolicUtils.Term{SymReal}(Returns{SymReal}, (buf,)))))
                end
            end
        )
        @test isequal(reference, result)
    end
end

@testset "`fill_sarr`" begin
    @test Code.fill_sarr(Val((3,)), 1.0, 2.0, 3.0) === SVector{3}(1.0, 2.0, 3.0)
    @test Code.fill_sarr(Val((2, 3)), 1, 2, 3, 4, 5, 6) === SMatrix{2, 3}(1, 2, 3, 4, 5, 6)
    @test Code.fill_sarr(Val((2, 2, 2)), 1:8...) === SArray{Tuple{2, 2, 2}}(1:8...)
end

@testset "static array codegen for small arrays" begin
    @syms a::Real b::Real
    av = 3.0
    bv = 2.0

    # Any shape with at most `FILL_ARR_LIMIT` elements uses `fill_sarr` with the default
    # allocator, including ranks above 2 and dimensions longer than 4.
    w1 = @makearray w[1:8] begin
        w[1:8] => Const{SymReal}([a, b, a + b, a - b, 2a, 2b, a * b, a / b])
    end
    w2 = @makearray w[1:5, 1:3] begin
        w[1:5, 1:3] => Const{SymReal}([a b a; b a b; a b a; b a b; a b a])
    end
    w3 = @makearray w[1:2, 1:2, 1:2] begin
        w[1:2, 1:2, 1:2] => Const{SymReal}(reshape([a, b, a + b, a - b, 2a, 2b, a * b, a / b], 2, 2, 2))
    end

    for w in (w1, w2, w3)
        expr = Code.fast_toexpr(w, Dict{Any, Any}())
        @test occursin("fill_sarr", string(expr))
        result = eval(
            quote
                let a = $av, b = $bv
                    $expr
                end
            end
        )
        expected = eval(
            quote
                let a = $av, b = $bv
                    $(Code.toexpr(w))
                end
            end
        )
        @test result isa StaticArray
        @test result ≈ expected
    end
end

@testset "fast_toexpr" begin
    @syms x[1:3] y[1:3] z[1:3]
    w = @makearray w[1:3, 1:3] begin
        w[1:1, 1:3] => x'
        w[2:2, 1:3] => @arrayop (1, i) y[i] + z[i]
        w[3:3, 1:1] => [1;;]
        w[3:3, 2:2] => [z[1];;]
        w[3:3, 3:3] => [z'z;;]
    end
    xv = rand(3)
    yv = rand(3)
    zv = rand(3)
    expected = eval(
        quote
            let x = $xv, y = $yv, z = $zv
                $(Code.toexpr(w))
            end
        end
    )
    actual = eval(
        quote
            let x = $xv, y = $yv, z = $zv
                $(Code.fast_toexpr(w, Dict{Any, Any}()))
            end
        end
    )
    @test expected ≈ actual
end

@testset "Fill in region" begin
    @syms a::Real b::Real
    f = SymbolicUtils.Fill(SymbolicUtils.ShapeVecT((1:3,)))
    w = @makearray w[1:6] begin
        w[1:3] => f(a)
        w[4:6] => f(b)
    end
    av = 2.0
    bv = 5.0
    wv = eval(
        quote
            let a = $av, b = $bv
                $(Code.fast_toexpr(w, Dict{Any, Any}()))
            end
        end
    )
    @test wv[1:3] == fill(av, 3)
    @test wv[4:6] == fill(bv, 3)
end

# Helper: build a CodegenState, run codegen for `expr`, and append the result symbol so the
# block evaluates to the generated buffer (needed for ArrayOp / Fill whose codegen writes
# into a buffer rather than returning it as the last block statement).
function _codegen_to_block(ir, expr, rewrites = Dict{Any, Any}())
    block = Expr(:block)
    cs = Code.CodegenState(block, block, ir, rewrites)
    result_sym = cs(expr)
    push!(block.args, result_sym)
    return block
end

@testset "codegen on non-canonical `IRStructure`" begin
    # Extract the `term` field from an ArrayOp (used by Fill / map / mapreduce).
    # That inner Term must be pre-populated before replace_node! so that its
    # outneighbors in the graph already point to the replaced node.
    function _arrayop_term(expr)
        @match expr begin
            BSImpl.ArrayOp(; term) => term
            _ => error("expected ArrayOp")
        end
    end

    @testset "generic op" begin
        # sin(a + b) with a+b → a*b: codegen should produce sin(a*b)
        @syms a::Real b::Real
        ir = IRStructure{SymReal}()
        populate_ir!(ir, sin(a + b))
        replace_node!(ir, a + b, a * b)
        @test !isempty(ir.non_canonical_idxs)
        expr = Code.fast_toexpr(sin(a + b), ir, Dict{Any, Any}(:sort_addmul => false))
        result = eval(
            quote
                let a = 2.0, b = 3.0
                    $expr
                end
            end
        )
        @test result ≈ sin(2.0 * 3.0)
    end

    @testset "nanmath op" begin
        @syms a::Real b::Real
        ir = IRStructure{SymReal}()
        populate_ir!(ir, sin(a + b))
        replace_node!(ir, a + b, a * b)
        @test !isempty(ir.non_canonical_idxs)
        expr = Code.fast_toexpr(
            sin(a + b), ir, Dict{Any, Any}(:nanmath => true, :sort_addmul => false)
        )
        result = eval(
            quote
                let a = 2.0, b = 3.0
                    $expr
                end
            end
        )
        @test result ≈ sin(2.0 * 3.0)
    end

    @testset "`+` and `*`" begin
        @syms a::Real b::Real c::Real d::Real
        let ir = IRStructure{SymReal}()
            populate_ir!(ir, a + b + c)
            replace_node!(ir, a, d)
            @test !isempty(ir.non_canonical_idxs)
            expr = Code.fast_toexpr(a + b + c, ir, Dict{Any, Any}(:sort_addmul => false))
            result = eval(
                quote
                    let a = 1.0, b = 2.0, c = 3.0, d = 10.0
                        $expr
                    end
                end
            )
            @test result ≈ 10.0 + 2.0 + 3.0
        end

        let ir = IRStructure{SymReal}()
            populate_ir!(ir, a * b * c)
            replace_node!(ir, a, d)
            @test !isempty(ir.non_canonical_idxs)
            expr = Code.fast_toexpr(a * b * c, ir, Dict{Any, Any}(:sort_addmul => false))
            result = eval(
                quote
                    let a = 1.0, b = 2.0, c = 3.0, d = 10.0
                        $expr
                    end
                end
            )
            @test result ≈ 10.0 * 2.0 * 3.0
        end
    end

    @testset "`^`" begin
        @syms a::Real b::Real c::Real
        # symbolic exponent: a^b with a → c
        let ir = IRStructure{SymReal}()
            populate_ir!(ir, a^b)
            replace_node!(ir, a, c)
            @test !isempty(ir.non_canonical_idxs)
            expr = Code.fast_toexpr(a^b, ir, Dict{Any, Any}(:sort_addmul => false))
            result = eval(
                quote
                    let a = 2.0, b = 3.0, c = 4.0
                        $expr
                    end
                end
            )
            @test result ≈ 4.0^3.0
        end
        # constant exponent: a^2 with a → c
        let ir = IRStructure{SymReal}()
            populate_ir!(ir, a^2)
            replace_node!(ir, a, c)
            @test !isempty(ir.non_canonical_idxs)
            expr = Code.fast_toexpr(a^2, ir, Dict{Any, Any}(:sort_addmul => false))
            result = eval(
                quote
                    let a = 2.0, c = 3.0
                        $expr
                    end
                end
            )
            @test result ≈ 3.0^2
        end
    end

    @testset "`ifelse`" begin
        @syms a::Real b::Real c::Real d::Real
        cond = a < 0
        ir = IRStructure{SymReal}()
        populate_ir!(ir, ifelse(cond, b, c))
        replace_node!(ir, b, d)
        @test !isempty(ir.non_canonical_idxs)
        expr = Code.fast_toexpr(ifelse(cond, b, c), ir, Dict{Any, Any}(:sort_addmul => false))
        result = eval(
            quote
                let a = -1.0, b = 10.0, c = 20.0, d = 30.0
                    $expr
                end
            end
        )
        @test result ≈ 30.0  # a < 0 is true, so uses d (replaced from b)
    end

    @testset "`getindex`" begin
        @syms x[1:3]::Real idx1::Int idx2::Int
        ir = IRStructure{SymReal}()
        populate_ir!(ir, x[idx1])
        replace_node!(ir, idx1, idx2)
        @test !isempty(ir.non_canonical_idxs)
        expr = Code.fast_toexpr(x[idx1], ir, Dict{Any, Any}())
        result = eval(
            quote
                let x = [10, 20, 30], idx1 = 1, idx2 = 2
                    $expr
                end
            end
        )
        @test result == 20  # x[idx2] = x[2] = 20
    end

    @testset "`ArrayOp`" begin
        @syms xv[1:3]::Real yv[1:3]::Real zv[1:3]::Real
        arr = @arrayop (i,) xv[i] * yv[i]
        ir = IRStructure{SymReal}()
        populate_ir!(ir, arr)
        replace_node!(ir, Const{SymReal}(yv), Const{SymReal}(zv))
        @test !isempty(ir.non_canonical_idxs)
        block = _codegen_to_block(ir, arr, Dict{Any, Any}(:sort_addmul => false))
        xdata = [1.0, 2.0, 3.0]; ydata = [10.0, 10.0, 10.0]; zdata = [4.0, 5.0, 6.0]
        result = eval(
            quote
                let xv = $xdata, yv = $ydata, zv = $zdata
                    $block
                end
            end
        )
        @test result ≈ xdata .* zdata
    end

    @testset "`Fill`" begin
        @syms a::Real b::Real
        f = SymbolicUtils.Fill(SymbolicUtils.ShapeVecT((1:3,)))
        fill_expr = f(a)
        ir = IRStructure{SymReal}()
        populate_ir!(ir, fill_expr)
        # Pre-populate the inner Term so its graph edges already exist before replace_node!
        populate_ir!(ir, _arrayop_term(fill_expr))
        replace_node!(ir, a, b)
        @test !isempty(ir.non_canonical_idxs)
        block = _codegen_to_block(ir, fill_expr)
        result = eval(
            quote
                let a = 2.0, b = 5.0
                    $block
                end
            end
        )
        @test result == fill(5.0, 3)
    end

    @testset "`ArrayMaker`" begin
        @syms a::Real b::Real c::Real
        f = SymbolicUtils.Fill(SymbolicUtils.ShapeVecT((1:3,)))
        w = @makearray w[1:6] begin
            w[1:3] => f(a)
            w[4:6] => f(b)
        end
        ir = IRStructure{SymReal}()
        populate_ir!(ir, w)
        replace_node!(ir, a, c)
        @test !isempty(ir.non_canonical_idxs)
        expr = Code.fast_toexpr(w, ir, Dict{Any, Any}(:sort_addmul => false))
        av = 2.0; bv = 5.0; cv = 7.0
        result = eval(
            quote
                let a = $av, b = $bv, c = $cv
                    $expr
                end
            end
        )
        @test result[1:3] == fill(cv, 3)
        @test result[4:6] == fill(bv, 3)
    end

    @testset "`array_literal`" begin
        @syms a::Real b::Real c::Real d::Real
        # without allocator
        arr_lit = Const{SymReal}([a, b, c])
        let ir = IRStructure{SymReal}()
            populate_ir!(ir, arr_lit)
            replace_node!(ir, a, d)
            @test !isempty(ir.non_canonical_idxs)
            expr = Code.fast_toexpr(arr_lit, ir, Dict{Any, Any}())
            result = eval(
                quote
                    let a = 1.0, b = 2.0, c = 3.0, d = 10.0
                        $expr
                    end
                end
            )
            @test result ≈ [10.0, 2.0, 3.0]
        end
        # with allocator
        let ir = IRStructure{SymReal}()
            populate_ir!(ir, arr_lit)
            replace_node!(ir, a, d)
            @test !isempty(ir.non_canonical_idxs)
            wrapped = Code.with_allocator(ones, arr_lit)
            expr = Code.fast_toexpr(wrapped, ir, Dict{Any, Any}(:sort_addmul => false))
            result = eval(
                quote
                    let a = 1.0, b = 2.0, c = 3.0, d = 10.0
                        $expr
                    end
                end
            )
            @test result ≈ [10.0, 2.0, 3.0]
        end
    end

    @testset "`Mapper`" begin
        @syms av[1:3]::Real bv[1:3]::Real cv[1:3]::Real
        ex_map = map(+, av, bv)
        ir = IRStructure{SymReal}()
        populate_ir!(ir, ex_map)
        populate_ir!(ir, _arrayop_term(ex_map))
        replace_node!(ir, Const{SymReal}(bv), Const{SymReal}(cv))
        @test !isempty(ir.non_canonical_idxs)
        block = _codegen_to_block(ir, ex_map, Dict{Any, Any}(:sort_addmul => false))
        xdata = [1.0, 2.0, 3.0]; ydata = [10.0, 10.0, 10.0]; zdata = [4.0, 5.0, 6.0]
        result = eval(
            quote
                let av = $xdata, bv = $ydata, cv = $zdata
                    $block
                end
            end
        )
        @test result ≈ xdata .+ zdata
    end

    @testset "`Mapreducer`" begin
        @syms av[1:3]::Real bv[1:3]::Real cv[1:3]::Real
        ex_mapred = mapreduce(+, +, av, bv)
        ir = IRStructure{SymReal}()
        populate_ir!(ir, ex_mapred)
        populate_ir!(ir, _arrayop_term(ex_mapred))
        replace_node!(ir, Const{SymReal}(bv), Const{SymReal}(cv))
        @test !isempty(ir.non_canonical_idxs)
        block = _codegen_to_block(ir, ex_mapred, Dict{Any, Any}(:sort_addmul => false))
        xdata = [1.0, 2.0, 3.0]; ydata = [10.0, 10.0, 10.0]; zdata = [4.0, 5.0, 6.0]
        result = eval(
            quote
                let av = $xdata, bv = $ydata, cv = $zdata
                    $block
                end
            end
        )
        @test result ≈ sum(xdata .+ zdata)
    end
end

@testset "batched_setindex!" begin
    # NTuple of CartesianIndex, then the values (1D)
    buf = zeros(Int, 5)
    Code.batched_setindex!(buf, (CartesianIndex(1), CartesianIndex(3), CartesianIndex(5)), 10, 20, 30)
    @test buf == [10, 0, 20, 0, 30]

    # NTuple of CartesianIndex, then the values (2D)
    buf2d = zeros(Int, 3, 3)
    Code.batched_setindex!(buf2d, (CartesianIndex(1, 2), CartesianIndex(3, 2)), 7, 8)
    @test buf2d[1, 2] == 7
    @test buf2d[3, 2] == 8
    @test count(!iszero, buf2d) == 2

    # Broadcast single value, array of CartesianIndex (1D)
    buf = zeros(Int, 5)
    Code.fill_value_at!(buf, 42, [CartesianIndex(1), CartesianIndex(3), CartesianIndex(5)])
    @test buf == [42, 0, 42, 0, 42]

    # Broadcast single value, array of CartesianIndex (2D)
    buf2d = zeros(Int, 3, 3)
    Code.fill_value_at!(buf2d, -1, [CartesianIndex(1, 1), CartesianIndex(2, 2), CartesianIndex(3, 3)])
    @test buf2d == [-1 0 0; 0 -1 0; 0 0 -1]

    # Empty index array is a no-op
    buf = zeros(Int, 3)
    Code.fill_value_at!(buf, 99, CartesianIndex{1}[])
    @test buf == [0, 0, 0]
end

@testset "ArrayMaker batched scalar-write codegen" begin
    @syms a::Real b::Real

    # 20-element array: exercises the batched_setindex! codegen path.
    # FILL_ARR_LIMIT == 16, so arrays of size > 16 use batched_setindex! for scalar writes.
    # Entries 1–3 are 1 (→ idxs_buffer broadcast path for value 1).
    # Entries 4–5 are -1 (→ idxs_buffer broadcast path for value -1).
    # Entries 6–20 are symbolic (→ written in batches of `BATCHED_SETINDEX_BATCH_SIZE`).
    w = @makearray w[1:20] begin
        w[1:1] => [1]
        w[2:2] => [1]
        w[3:3] => [1]
        w[4:4] => [-1]
        w[5:5] => [-1]
        w[6:6] => [a]
        w[7:7] => [b]
        w[8:8] => [a + b]
        w[9:9] => [2a]
        w[10:10] => [2b]
        w[11:11] => [a - b]
        w[12:12] => [3a]
        w[13:13] => [a^2]
        w[14:14] => [b^2]
        w[15:15] => [a + 1]
        w[16:16] => [b + 1]
        w[17:17] => [a * b]
        w[18:18] => [a - 1]
        w[19:19] => [b - 1]
        w[20:20] => Const{SymReal}([a + b + 1])
    end
    av = 3.0
    bv = 2.0
    result = eval(
        quote
            let a = $av, b = $bv
                $(Code.fast_toexpr(w, Dict{Any, Any}()))
            end
        end
    )
    expected = [1.0, 1.0, 1.0, -1.0, -1.0, av, bv, av + bv, 2av, 2bv, av - bv, 3av, av^2, bv^2, av + 1, bv + 1, av * bv, av - 1, bv - 1, av + bv + 1]
    @test result ≈ expected

    @testset "later scalar writes overwrite earlier ones" begin
        # Scalar writes to the same index are stored in a Dict; later entries win.
        w2 = @makearray w2[1:20] begin
            w2[1:1] => [a]
            w2[2:2] => [1]
            w2[3:3] => [1]
            w2[4:4] => [1]
            w2[5:5] => [1]
            w2[6:6] => [1]
            w2[7:7] => [1]
            w2[8:8] => [1]
            w2[9:9] => [1]
            w2[10:10] => [1]
            w2[11:11] => [1]
            w2[12:12] => [1]
            w2[13:13] => [1]
            w2[14:14] => [1]
            w2[15:15] => [1]
            w2[16:16] => [1]
            w2[17:17] => [1]
            w2[18:18] => [1]
            w2[19:19] => [1]
            w2[20:20] => [1]
            w2[1:1] => Const{SymReal}([b])
        end
        result2 = eval(
            quote
                let a = $av, b = $bv
                    $(Code.fast_toexpr(w2, Dict{Any, Any}()))
                end
            end
        )
        @test result2[1] ≈ bv
        @test all(result2[2:end] .≈ 1.0)
    end

    @testset "scalar writes flushed before block write" begin
        @syms xv[1:3]::Real
        # Scalar writes at indices 1–17 followed by a block write at 18–20.
        # The block write must trigger flushing of all preceding scalar writes.
        w3 = @makearray w3[1:20] begin
            w3[1:1] => [1]
            w3[2:2] => [1]
            w3[3:3] => [1]
            w3[4:4] => [1]
            w3[5:5] => [1]
            w3[6:6] => [1]
            w3[7:7] => [1]
            w3[8:8] => [1]
            w3[9:9] => [1]
            w3[10:10] => [1]
            w3[11:11] => [1]
            w3[12:12] => [1]
            w3[13:13] => [1]
            w3[14:14] => [1]
            w3[15:15] => [1]
            w3[16:16] => [1]
            w3[17:17] => [1]
            w3[18:20] => xv
        end
        xdata = [10.0, 20.0, 30.0]
        result3 = eval(
            quote
                let xv = $xdata
                    $(Code.fast_toexpr(w3, Dict{Any, Any}()))
                end
            end
        )
        @test all(result3[1:17] .≈ 1.0)
        @test result3[18:20] ≈ xdata
    end
end

@testset "batched ArrayMaker/array_literal uses convert for eltype" begin
    # Batched writes must use `convert(eltype(buffer), v)` (as `setindex!`/`fill_arr!`
    # do); `T(v)` fails for abstract eltypes and converts one-field wrappers into their
    # field type.
    struct Wrap{T}
        x::T
    end
    abstract type AbstractWrap end
    struct ConcreteWrap <: AbstractWrap
        x::Float64
    end

    function scalar_region_arraymaker(sym, N::Int)
        regions = SymbolicUtils.RegionsT([SymbolicUtils.ShapeVecT((i:i,)) for i in 1:N])
        values = [Const{SymReal}([sym[i]]) for i in 1:N]
        return SymbolicUtils.ArrayMaker{SymReal}(
            regions, values; shape = SymbolicUtils.ShapeVecT((1:N,))
        )
    end

    function codegen_into!(expr, buf)
        returns_alloc = SymbolicUtils.Term{SymReal}(Returns{SymReal}, (buf,))
        return Code.fast_toexpr(
            expr, Dict{Any, Any}(Code.ALLOCATOR_REWRITES_KEY => returns_alloc)
        )
    end

    function expr_calls(ex, target)
        tname = target isa Symbol ? target : nameof(target)
        if ex isa Expr
            if ex.head === :call
                f = ex.args[1]
                f === target && return true
                f isa GlobalRef && f.name === tname && return true
                f isa Symbol && f === tname && return true
            end
            return any(a -> expr_calls(a, target), ex.args)
        end
        return false
    end

    function eval_codegen(code, bindings::NamedTuple)
        assigns = Expr(:block)
        for (k, v) in pairs(bindings)
            push!(assigns.args, Expr(:(=), k, v))
        end
        return eval(Expr(:let, assigns, code))
    end

    @testset "parametric wrapper eltype via ArrayMaker" begin
        @syms (w::Wrap{Float64})[1:17]
        @syms buf[1:17]::Wrap{Float64}
        code = codegen_into!(scalar_region_arraymaker(w, 17), buf)
        @test expr_calls(code, convert)
        ws = [Wrap(Float64(i)) for i in 1:17]
        bufv = Vector{Wrap{Float64}}(undef, 17)
        @test eval_codegen(code, (; w = ws, buf = bufv)) == ws
    end

    @testset "abstract eltype via ArrayMaker" begin
        @syms (a::AbstractWrap)[1:17]
        @syms bufa[1:17]::AbstractWrap
        code = codegen_into!(scalar_region_arraymaker(a, 17), bufa)
        @test expr_calls(code, convert)
        as = AbstractWrap[ConcreteWrap(Float64(i)) for i in 1:17]
        bufav = Vector{AbstractWrap}(undef, 17)
        @test eval_codegen(code, (; a = as, bufa = bufav)) == as
    end

    @testset "Int values still convert into Float64 buffer" begin
        @syms xi[1:17]::Int
        @syms bufi[1:17]::Float64
        code = codegen_into!(scalar_region_arraymaker(xi, 17), bufi)
        @test expr_calls(code, convert)
        xis = collect(1:17)
        bufiv = Vector{Float64}(undef, 17)
        result = eval_codegen(code, (; xi = xis, bufi = bufiv))
        @test result == Float64.(xis)
        @test eltype(result) === Float64
    end

    @testset "array_literal batched path also uses convert" begin
        @syms (w::Wrap{Float64})[1:17]
        @syms buf[1:17]::Wrap{Float64}
        arr = Const{SymReal}([w[i] for i in 1:17])
        code = codegen_into!(arr, buf)
        @test expr_calls(code, convert)
        ws = [Wrap(Float64(i)) for i in 1:17]
        bufv = Vector{Wrap{Float64}}(undef, 17)
        eval_codegen(code, (; w = ws, buf = bufv))
        @test bufv == ws
    end

    @testset "fill_arr! path (N ≤ FILL_ARR_LIMIT) still agrees" begin
        @syms (w::Wrap{Float64})[1:16]
        @syms buf[1:16]::Wrap{Float64}
        code = codegen_into!(scalar_region_arraymaker(w, 16), buf)
        @test expr_calls(code, Code.fill_arr!)
        @test !expr_calls(code, convert)
        ws = [Wrap(Float64(i)) for i in 1:16]
        bufv = Vector{Wrap{Float64}}(undef, 16)
        @test eval_codegen(code, (; w = ws, buf = bufv)) == ws
    end
end

@testset "`replace_node!` on an argument of `ArrayOp` with a `term` codegens correctly" begin
    @syms x[1:3]
    ir = IRStructure{SymReal}()
    inner = x .+ 1
    inner_idx = populate_ir!(ir, inner)
    outer_idx = populate_ir!(ir, sum(inner))
    replace_node!(ir, ir[inner_idx], x .+ 2)
    x_val = [1, 2, 3]
    reference = sum(x_val .+ 2)
    value = eval(
        quote
            let x = $x_val
                $(Code.fast_toexpr(ir[outer_idx], ir, Dict()))
            end
        end
    )
    @test reference == value
end

@testset "`LHS_HOOK_KEY`" begin
    @syms x
    ir = IRStructure{SymReal}()
    rw = Dict()
    rw[Code.LHS_HOOK_KEY] = (_, _, lhs) -> :($lhs::Any)
    expr = Code.fast_toexpr(sin(x), ir, rw)
    test_repr(
        expr, quote
            local var"##cse#0"::Any = x
            local var"##cse#1"::Any = $sin(var"##cse#0")
        end
    )
end

@testset "Matrix multiplication CSEs common prefixes" begin
    @syms x[1:3, 1:3] y[1:3, 1:3] z[1:3, 1:3] w[1:3, 1:3]
    ir = IRStructure{SymReal}()
    rw = Dict()
    expr = Code.fast_toexpr((x * y * z) \ (x * y * w), ir, rw)
    test_repr(
        expr, quote
            local var"##cse#0" = x
            local var"##cse#1" = y
            local var"##cse#2" = $(*)(var"##cse#0", var"##cse#1")
            local var"##cse#3" = z
            local var"##cse#4" = $(*)(var"##cse#2", var"##cse#3")
            local var"##cse#5" = w
            local var"##cse#6" = $(*)(var"##cse#2", var"##cse#5")
            local var"##cse#7" = $(\)(var"##cse#4", var"##cse#6")
        end
    )
end

struct SinMatch <: Code.AbstractMatched
    idx::Int
end

function detect_sin(ir::IRStructure, expr)
    idxs = findall(s -> iscall(s) && operation(s) === sin, ir.symbols)
    return isempty(idxs) ? nothing : map(SinMatch, idxs)
end
detect_sin(ir::IRStructure, expr, options) = detect_sin(ir, expr)

replace_sin(ir::IRStructure, expr, matches) = replace_sin(ir, expr, matches, (; f = cos))
function replace_sin(ir::IRStructure, expr, matches, options)
    new_ir = copy(ir)
    for m in matches
        node = new_ir[m.idx]
        replace_node!(new_ir, node, term(options.f, only(arguments(node))))
    end
    return new_ir, expr
end

@testset "`OptimizationRule` options" begin
    @syms a::Real

    function evaluate(rule)
        ir = IRStructure{SymReal}()
        root = populate_ir!(ir, sin(a))
        new_ir, _ = Code.apply_optimization_rule(ir, sin(a), rule)
        expr = Code.fast_toexpr(new_ir[root], new_ir, Dict())
        eval(
            quote
                let a = 0.5
                    $expr
                end
            end
        )
    end

    rule = OptimizationRule("ReplaceSin", detect_sin, replace_sin, 1)
    @test rule.options === nothing
    @test evaluate(rule) ≈ cos(0.5)

    configured = Code.with_options(rule, (; f = tan))
    @test configured.options == (; f = tan)
    @test evaluate(configured) ≈ tan(0.5)
    @test evaluate(OptimizationRule("ReplaceSin", detect_sin, replace_sin, 1, (; f = exp))) ≈ exp(0.5)
end

detect_let(expr::Code.Let, state) = map(SinMatch, eachindex(expr.pairs))
detect_let(expr::Code.Let, state, options) = detect_let(expr, state)

rewrite_let(expr::Code.Let, matches, state) = rewrite_let(expr, matches, state, (; f = cos))
function rewrite_let(expr::Code.Let, matches, state, options)
    pairs = map(expr.pairs) do p
        Code.Assignment(Code.lhs(p), term(options.f, only(arguments(Code.rhs(p)))))
    end
    return Code.Let(pairs, expr.body, expr.let_block)
end

@testset "`OptimizationRule` options on the `Code.Let` path" begin
    @syms a::Real b::Real

    function rewritten(rule)
        expr = Code.Let([Code.Assignment(b, sin(a))], b, false)
        operation(Code.rhs(only(Code.apply_optimization_rule(expr, Code.LazyState(), rule).pairs)))
    end

    rule = OptimizationRule("ReplaceSinInLet", detect_let, rewrite_let, 1)
    @test rewritten(rule) === cos
    @test rewritten(Code.with_options(rule, (; f = tan))) === tan
end

@testset "`ifelse` widens a float branch to the other branch's type" begin
    @syms x::Real y::Real
    build(e, args = [x]) = (ir = IRStructure{SymReal}(); populate_ir!(ir, e); eval(Code.fast_toexpr(Func(args, [], e), ir, Dict{Any, Any}())))
    f = build(ifelse(x > 0, 1.0, 2x))
    @test only(Base.return_types(f, (BigFloat,))) == BigFloat
    @test @invokelatest(f(big(1.0))) isa BigFloat
    @test @invokelatest(f(1.0f0)) === 1.0
    @test @invokelatest(f(-1.0f0)) === -2.0f0
    @test @invokelatest(f(-1)) === -2
    eager = build(ifelse_eager(x > 0, 1.0, 2x))
    @test only(Base.return_types(eager, (BigFloat,))) == BigFloat
    @test @invokelatest(eager(-1.0f0)) === -2.0f0
    @test operation(@invokelatest(eager(y))) === ifelse_eager
    zero_lit = build(ifelse(x > 0, 0, 2x))
    @test only(Base.return_types(zero_lit, (BigFloat,))) == BigFloat
    @test @invokelatest(zero_lit(1.0f0)) === 0.0f0
    @test @invokelatest(zero_lit(3)) === 0
    @test @invokelatest(build(ifelse(x > 0, x, 100000))(Float16(-1))) === 100000
    @test @invokelatest(build(ifelse(x > 0, x, Int64(2)^53 + 1))(-1.0)) === Int64(2)^53 + 1
    @test @invokelatest(build(ifelse(x > 0, x, typemin(Int)))(Float16(-1))) === typemin(Int)
    g = build(ifelse(x > 0, 2y, 3x), [x, y])
    @test only(Base.return_types(g, (Float64, BigFloat))) == BigFloat
    @test @invokelatest(build(ifelse(x > 0, y, -1), [x, y])(1.0, UInt(3))) === UInt(3)
    @test @invokelatest(build(ifelse(x > 0, y, 0.5), [x, y])(1.0, 2)) === 2
    @test @invokelatest(build(ifelse(x > 0, 1.0, y), [x, y])(-1.0, Int64(2)^53 + 1)) === Int64(2)^53 + 1
    ncalls = Ref(0)
    heavy = z -> (ncalls[] += 1; 3z)
    h = SymbolicUtils.term(heavy, x; type = Real, shape = SymbolicUtils.ShapeVecT())
    calls(g, v) = (ncalls[] = 0; Base.invokelatest(g, v); ncalls[])
    lit, ref = build(ifelse(x > 0, 1.0, h)), build(ifelse(x > 0, x, h))
    @test calls(lit, 1.0) == calls(ref, 1.0)
    @test calls(lit, -1.0) == calls(ref, -1.0)
end

@testset "Fast codegen preserves CSE locals" begin
    @syms X[1:2, 1:1]::Float64 W[1:1, 1:1]::Float64
    entries = SymbolicUtils.scalarize((X * ones(1, 3))[:, 2:3])
    body = cse(MakeTuple((entries[1, 1], W[1, 1], entries[2, 2])))
    f = Func([X, W], [], body)
    input = view([1.0; 2.0;;], :, :)
    for expr in (toexpr(f), Code.fast_toexpr(f, IRStructure{SymReal}(), Dict{Any, Any}()))
        @test Base.invokelatest(eval(expr), input, [7.0;;]) === (1.0, 7.0, 2.0)
    end

    @syms x var"##cse_binding#1"
    arg = var"##cse_binding#1"
    f = Func([x, arg], [], cse(MakeTuple((sin(x), arg))))
    for expr in (toexpr(f), Code.fast_toexpr(f, IRStructure{SymReal}(), Dict{Any, Any}()))
        @test Base.invokelatest(eval(expr), 0.5, 7.0) === (sin(0.5), 7.0)
    end
end
