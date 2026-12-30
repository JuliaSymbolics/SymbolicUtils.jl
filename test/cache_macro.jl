using SymbolicUtils
using SymbolicUtils: BasicSymbolic, @cache, associated_cache, set_limit!, get_limit,
    clear_cache!, SymbolicKey, metadata, maketerm, get_cache_key,
    unwrap_const
using OhMyThreads: tmap
using Random

@cache function f1(x::BasicSymbolic)::BasicSymbolic
    return 2x + 1
end

@testset "::BasicSymbolic" begin
    @syms x
    val = f1(x)
    @test isequal(val, 2x + 1)
    cachestruct = associated_cache(f1)
    cache, stats = cachestruct.tlv[]
    @test cache isa Dict{SymbolicKey, BasicSymbolic}
    @test length(cache) == 1
    @test cache[get_cache_key(x)] === val
    @test stats.hits == 0
    @test stats.misses == 1
    f1(x)
    @test stats.hits == 1
    @test stats.misses == 1

    xx = setmetadata(x, Int, 0)
    val = f1(xx)
    @test length(cache) == 2
    @test stats.misses == 2

    set_limit!(f1, 10)
    @test get_limit(f1) == 10
    SymbolicUtils.set_retain_fraction!(f1, 0.1)
    @test SymbolicUtils.get_retain_fraction(f1) == 0.1
    for i in 1:8
        xx = setmetadata(xx, Int, i)
        f1(xx)
        @test length(cache) == i + 2
    end
    xx = setmetadata(xx, Int, 9)
    f1(xx)
    @test length(cache) < 10
    @test stats.clears == 1

    hits = stats.hits
    misses = stats.misses
    len = length(cache)

    @syms x::Float64 # different symtype
    val = f1(x)
    @test length(cache) == len + 1
    @test stats.hits == hits
    @test stats.misses == misses + 1
    @test f1(x) === val
    @test stats.hits == hits + 1

    clear_cache!(f1)
    @test length(cache) == 0
    stats = SymbolicUtils.get_stats(f1)
    @test stats.hits == stats.misses == stats.clears == 0
    @test SymbolicUtils.is_caching_enabled(f1)
    SymbolicUtils.toggle_caching!(f1, false)
    @test !SymbolicUtils.is_caching_enabled(f1)
    f1(x)
    @test isempty(cache)
    @test stats.hits == stats.misses == stats.clears == 0
end

@cache function f2(x::Union{BasicSymbolic, UInt})::Union{BasicSymbolic, UInt}
    return 2x + 1
end

# @testset "::Union (with `UInt`)" begin
#     @syms x
#     val = f2(x)
#     @test isequal(val, 2x + 1)
#     cachestruct = associated_cache(f2)
#     cache, stats = cachestruct.tlv[]
#     @test cache isa Dict{Tuple{Union{SymbolicKey, UInt}}, Union{BasicSymbolic, UInt}}
#     @test length(cache) == 1
#     @test cache[(get_cache_key(x),)] === val
#     @test stats.hits == 0
#     @test stats.misses == 1
#     f2(x)
#     @test stats.hits == 1
#     @test stats.misses == 1

#     y = get_cache_key(x).id
#     val = f2(y)
#     @test val == 2y + 1
#     @test length(cache) == 2
#     @test cache[(y,)] == val
#     @test stats.misses == 2

#     clear_cache!(f2)
#     @test length(cache) == 0
#     @test stats.hits == stats.misses == stats.clears == 0
# end

@cache function f3(x)::Union{BasicSymbolic, Int}
    return 2x + 1
end

@cache function f3_2(x::Any)::Union{BasicSymbolic, Int}
    return 2x + 1
end

@testset "$name" for (name, fn) in [("implicit ::Any", f3), ("explicit ::Any", f3_2)]
    @syms x
    val = fn(x)
    @test isequal(val, 2x + 1)
    cachestruct = associated_cache(fn)
    cache, stats = cachestruct.tlv[]
    @test cache isa Dict{Any, Union{BasicSymbolic, Int}}
    @test length(cache) == 1
    @test cache[get_cache_key(x)] === val
    @test stats.hits == 0
    @test stats.misses == 1
    fn(x)
    @test stats.hits == 1
    @test stats.misses == 1

    val = fn(3)
    @test val == 7
    @test length(cache) == 2
    @test stats.misses == 2

    clear_cache!(fn)
    @test length(cache) == 0
    @test stats.hits == stats.misses == stats.clears == 0
end

@cache function f4(x::Union{BasicSymbolic, Number})::Union{BasicSymbolic, Number}
    unwrap_const(x) isa Number && return x
    if iscall(x)
        return maketerm(typeof(x), operation(x), map(f4, arguments(x)), metadata(x))
    end
    return f3(x)
end

@testset "Threading" begin
    @syms x y z
    @test isequal(f4(2x + 1), 2(2x + 1) + 1)
    rng = Xoshiro(3)
    function build_rand_expr(vars, depth, maxdepth)
        if depth < maxdepth
            v = build_rand_expr(vars, depth + 1, maxdepth)
        else
            v = rand(rng, vars)
        end
        if isodd(depth)
            return v + rand(rng, [1:3; vars])
        else
            return v * rand(rng, [1:3; vars])
        end
    end

    exprs = [build_rand_expr([x, y, z], 0, 100) for _ in 1:1000]
    result = tmap(f4, exprs)
    truevals = map(f4, exprs)
    @test isequal(result, truevals)
end

@cache limit = 10 retain_fraction = 0.1 function f6(x::BasicSymbolic, y::Union{BasicSymbolic, Int}, z)::BasicSymbolic
    return x + y + z
end

@testset "Keyword argument syntax works" begin
    @test SymbolicUtils.get_limit(f6) == 10
    @test SymbolicUtils.get_retain_fraction(f6) ≈ 0.1
end

@cache key_filter = iscall function f7(x::BasicSymbolic)::BasicSymbolic
    return 2x + 1
end

@testset "key_filter" begin
    @syms x
    cache, stats = associated_cache(f7).tlv[]

    # arguments failing the filter bypass the cache entirely: the result is still
    # computed, but nothing is looked up, stored, or counted
    val = f7(x)
    @test isequal(val, 2x + 1)
    @test isempty(cache)
    @test stats.hits == stats.misses == stats.clears == 0
    f7(x)
    @test isempty(cache)
    @test stats.hits == stats.misses == stats.clears == 0

    # arguments passing the filter are cached as usual
    ex = 2x
    val = f7(ex)
    @test isequal(val, 2ex + 1)
    @test length(cache) == 1
    @test stats.misses == 1
    f7(ex)
    @test stats.hits == 1
end

@cache key_filter = ((x, y) -> y isa Int && y > 0) function f8(x::BasicSymbolic, y::Union{BasicSymbolic, Int})::BasicSymbolic
    return x + y
end

@testset "key_filter with multiple arguments" begin
    @syms x
    cache, stats = associated_cache(f8).tlv[]

    val = f8(x, -1)
    @test isequal(val, x + -1)
    @test isempty(cache)
    @test stats.hits == stats.misses == 0

    val = f8(x, 2)
    @test isequal(val, x + 2)
    @test length(cache) == 1
    @test stats.misses == 1
    f8(x, 2)
    @test stats.hits == 1

    # filtered-out calls never consult the cache
    val = f8(x, 0)
    @test isequal(val, x)
    @test length(cache) == 1
end

@cache key_filter = (x -> x > 0) function f9(x::Int; shift = 4)::Int
    return x + shift
end

@testset "keyword arguments" begin
    cache, stats = associated_cache(f9).tlv[]

    # keyword arguments are forwarded to the workhorse function on both the
    # filtered-out branch and the cached branch, not replaced by their defaults
    @test f9(-2; shift = 11) == 9
    @test f9(-2; shift = 12) == 10
    @test isempty(cache)
    @test stats.hits == stats.misses == 0

    @test f9(2; shift = 11) == 13
    @test f9(2; shift = 11) == 13
    @test stats.misses == 1
    @test stats.hits == 1

    # keyword arguments participate in the cache key
    @test f9(2) == 6
    @test f9(2; shift = 5) == 7
    @test f9(2) == 6
    @test stats.misses == 3
    @test stats.hits == 2
end

@cache function f10(x::Int; shift::Int = 4)::Int
    return x + shift
end

@cache function f11(x::Int; kws...)::Int
    return x + sum(values(kws))
end

@testset "keyword argument forms" begin
    # annotated keyword argument
    @test f10(2; shift = 11) == 13
    @test f10(2) == 6

    # slurped keyword arguments
    cache, stats = associated_cache(f11).tlv[]
    @test f11(1; a = 1, b = 2) == 4
    @test f11(1; b = 2, a = 1) == 4
    @test f11(1; a = 1) == 2
    @test stats.misses == 2
    @test stats.hits == 1
end

struct WrappedIdentityValue{T}
    value::T
end
SymbolicUtils.unwrap(x::WrappedIdentityValue) = x.value

@testset "Only symbolic identity predicates use the cache" begin
    for (pred, cached, expected) in (
            (SymbolicUtils._iszero, SymbolicUtils.cached_iszero, iszero),
            (SymbolicUtils._isone, SymbolicUtils.cached_isone, isone),
        )
        clear_cache!(cached)
        stats = SymbolicUtils.get_stats(cached)
        big_values = [big(-1), big(0), big(1), big(2)^75 + 1]
        for value in (Int(-1), Int(0), Int(1), typemax(Int), big_values..., 1 // 3, -0.0, NaN, [0 0; 0 0])
            @test pred(value) === expected(value)
        end
        @test pred(WrappedIdentityValue(1)) === expected(1)
        @test (stats.hits, stats.misses) == (0, 0)

        for T in (SymbolicUtils.SymReal, SymbolicUtils.SafeReal, SymbolicUtils.TreeReal)
            clear_cache!(cached)
            value = SymbolicUtils.Const{T}(big(1))
            @test pred(value) === expected(1)
            @test pred(WrappedIdentityValue(value)) === expected(1)
            x = SymbolicUtils.Sym{T}(:x; type = Real)
            @test !pred(x)
            @test !pred(x)
            @test (stats.hits, stats.misses) == (2, 2)

            uncached = SymbolicUtils.Const{T}(big(0); unsafe = true)
            @test pred(uncached) === expected(0)
            @test (stats.hits, stats.misses) == (2, 2)
        end
    end
end
