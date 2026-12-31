# Run in the package test environment; this is an optional broad validation battery.
# Set SYMBOLICUTILS_DIFFERENTIAL_CASES=20000 for the shorter review battery.
using SymbolicUtils, SymbolicUtils.Code, LinearAlgebra, Random, Test
@syms A[1:3, 1:3] x[1:3] y[1:3] a
expressions = ((A * x)[2], dot(A * x, y), dot(y, A * x), (a * x)[2], dot(a * x, y), dot(y, a * x), (x + y)[2], dot(x .^ 2, y))
pairs = [(eval(:((A, x, y, a) -> $(Code.fast_toexpr(e, Dict{Any, Any}())))), eval(:((A, x, y, a) -> $(Code.fast_toexpr(e, Dict{Any, Any}(Code.INDEX_ELEMENTS_KEY => false)))))) for e in expressions]
function outcome(f, args)
    return try
        v = Base.invokelatest(f, args...)
        (:value, typeof(v), v)
    catch e
        (:error, typeof(e))
    end
end
function same(a, b)
    a[1:2] == b[1:2] || return false
    a[1] == :error && return true
    v, w = a[3], b[3]
    isequal(v, w) && return true
    if v isa Complex
        return same((:value, typeof(real(v)), real(v)), (:value, typeof(real(w)), real(w))) && same((:value, typeof(imag(v)), imag(v)), (:value, typeof(imag(w)), imag(w)))
    end
    return isfinite(v) && isfinite(w) && isapprox(v, w; atol = 1.0e-4, rtol = 1.0e-4)
end
rng = MersenneTwister(1217)
types = (Bool, Int, UInt, Float16, Float32, Float64, ComplexF32, ComplexF64)
function values(T, sz)
    pool = T <: Bool ? [false, true] : T <: Integer ? T[0, 1, 2] : T[0, 1, -2, Inf, NaN, floatmax(real(T)) / 2]
    if T <: Complex
        append!(pool, T[1 + 2im, -2 + im, complex(1, Inf), complex(NaN, 1)])
    end
    return rand(rng, pool, sz...)
end
cases = parse(Int, get(ENV, "SYMBOLICUTILS_DIFFERENTIAL_CASES", "160000"))
@assert cases > 0 && cases % length(pairs) == 0
count = 0
@testset "randomized fast/eager differential" begin
    for i in 1:div(cases, length(pairs))
        TA, TX, TY = rand(rng, types, 3)
        Av, xv, yv = values(TA, (3, 3)), values(TX, (3,)), values(TY, (3,))
        if i % 3 == 0
            Av = view(repeat(Av; outer = (2, 2)), 1:2:6, 1:2:6)
            xv = view(repeat(xv; outer = 2), 1:2:6)
        elseif i % 11 == 0
            Av = view(repeat(Av; outer = (2, 1)), Base.IdentityUnitRange(2:4), :)
        end
        args = (Av, xv, yv, 2.0)
        for (j, (f, g)) in enumerate(pairs)
            actual, expected = outcome(f, args), outcome(g, args)
            valid = same(actual, expected)
            if !valid
                @show i j Av xv yv actual expected

            end
            @test valid
            global count += 1
        end
    end
end
println("DIFFERENTIAL_CASES=", count)
