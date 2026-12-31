using SymbolicUtils, Test
using SymbolicUtils: VecDict, ACDict, SymReal, merge_vecdicts, VecDict_combine,
    _vecdict_pairs_isequal, _mul_cancel_scan, add_worker, mul_worker, Sym, BSImpl

abstract type Stored end
struct Owned <: Stored end
struct Borrowed <: Stored end
Base.convert(::Type{Stored}, ::Borrowed) = Owned()
Base.convert(::Type{Stored}, ::Int) = Owned()

@testset "VecDict unit tests" begin
    @testset "values are converted exactly when `Dict` converts them" begin
        function stored_types(D, v)
            inserted = D{Int, Stored}()
            inserted[1] = v
            overwritten = D{Int, Stored}([1 => Owned()])
            overwritten[1] = v
            dicts = (D{Int, Stored}([1 => v, 2 => v]), D{Int, Stored}(1 => v), inserted, overwritten)
            return map(d -> typeof(d[1]), dicts)
        end
        # On Julia 1.10 `push!` on a `Vector` converts every value, whatever `VecDict` does.
        if VERSION >= v"1.11"
            @test stored_types(VecDict, Borrowed()) == stored_types(Dict, Borrowed())
        end
        @test stored_types(VecDict, 1) == stored_types(Dict, 1)
        @test all(==(Owned), stored_types(VecDict, 1))
    end

    @testset "basic AbstractDict behavior" begin
        d = VecDict{Symbol, Int}()
        d[:b] = 2
        d[:a] = 1
        @test length(d) == 2
        @test d[:a] == 1
        @test get(d, :c, nothing) === nothing
        @test haskey(d, :a)
        @test !haskey(d, :c)
        @test !haskey(d, 1)  # wrong type: false, not MethodError
        @test get(d, 1, :none) === :none
        @test_throws KeyError d[:c]
        delete!(d, :a)
        @test length(d) == 1
        delete!(d, :nonexistent)  # no-op
        @test length(d) == 1
        # pairs have the declared type, also when the value type is abstract
        @test first(VecDict{Symbol, Number}(:a => 1)) isa Pair{Symbol, Number}
        # iteration is sorted by hash, deterministic
        @test collect(keys(d)) == [:b]
        # copy is independent
        d2 = copy(d)
        d2[:c] = 3
        @test length(d) == 1
        @test length(d2) == 2
        # equality
        @test d2 == copy(d2)
        @test isequal(d2, copy(d2))
        @test d2 != d
    end

    @testset "constructor deduplication" begin
        d = VecDict{Symbol, Int}([:a, :a, :b], [1, 2, 3])
        @test length(d) == 2
        @test d[:a] == 2  # last value wins, `Dict` semantics
        @test d[:b] == 3
        d2 = VecDict{Symbol, Int}([:a => 1, :a => 2, :b => 3])
        @test length(d2) == 2
        @test d2[:a] == 2
        d3 = VecDict{Symbol, Int}([:a => 1])
        @test length(d3) == 1
        # larger inputs: every key's last
        # occurrence must win regardless of how the sort permutes ties
        ks = repeat([:a, :b, :c, :d, :e], 8)
        vs = collect(1:40)
        d4 = VecDict{Symbol, Int}(ks, vs)
        for (i, k) in enumerate([:a, :b, :c, :d, :e])
            @test d4[k] == maximum(vs[j] for j in eachindex(ks) if ks[j] == k)
        end
    end

    @testset "numeric cross-type key equality" begin
        di = VecDict{Int, Int}()
        di[1] = 10
        df = VecDict{Float64, Int}()
        df[1.0] = 10
        @test get(di, 1.0, :none) == 10
        @test haskey(di, 1.0)
        @test di == df
    end

    @testset "merge_vecdicts" begin
        d1 = VecDict{Symbol, Int}([:a => 1, :b => 2])
        d2 = VecDict{Symbol, Int}([:b => 3, :c => 4])
        m = merge_vecdicts(d1, d2)
        @test length(m) == 3
        @test m[:a] == 1
        @test m[:b] == 5
        @test m[:c] == 4
        # dropzeros
        d3 = VecDict{Symbol, Int}([:b => -2])
        m2 = merge_vecdicts(d1, d3; dropzeros = true)
        @test !haskey(m2, :b)
        @test m2[:a] == 1
    end

    @testset "VecDict_combine deduplication and ordering" begin
        ks = [:c, :a, :b, :a, :c]
        vs = [1, 2, 3, 4, 5]
        n = length(ks)
        d = VecDict_combine(copy(ks), copy(vs), Vector{UInt}(undef, n), Vector{Int}(undef, n))
        @test length(d) == 3
        @test d[:a] == 6
        @test d[:c] == 6
        # hashes sorted ascending
        @test issorted(d.keyhashes)
        # dropzeros
        vs2 = [1, 2, 3, -2, -1]
        d2 = VecDict_combine(copy(ks), copy(vs2), Vector{UInt}(undef, n), Vector{Int}(undef, n); dropzeros = true)
        @test !haskey(d2, :a)
        @test !haskey(d2, :c)
        @test d2[:b] == 3
    end

    @testset "forced hash collisions (multi-element tie runs)" begin
        # an object whose hash we control completely
        struct CollideKey
            h::UInt
            id::Int
        end
        Base.hash(k::CollideKey, h::UInt) = xor(k.h, h)
        Base.isequal(a::CollideKey, b::CollideKey) = a.id == b.id && a.h == b.h
        # all three keys share one hash: worst-case tie run
        k1 = CollideKey(UInt(42), 1)
        k2 = CollideKey(UInt(42), 2)
        k3 = CollideKey(UInt(42), 3)
        d = VecDict{CollideKey, Int}()
        d[k1] = 1
        d[k2] = 2
        d[k3] = 3
        @test length(d) == 3
        @test d[k1] == 1
        @test d[k2] == 2
        @test d[k3] == 3
        @test haskey(d, k1)
        delete!(d, k2)
        @test length(d) == 2
        @test !haskey(d, k2)
        @test d[k3] == 3

        # equality across different insertion orders within the tie run
        da = VecDict{CollideKey, Int}()
        da[k1] = 1; da[k2] = 2; da[k3] = 3
        db = VecDict{CollideKey, Int}()
        db[k3] = 3; db[k1] = 1; db[k2] = 2
        @test isequal(da, db)

        # merge with colliding keys in both operands
        dc = VecDict{CollideKey, Int}()
        dc[k2] = 20; dc[k3] = 30
        m = merge_vecdicts(da, dc)
        @test length(m) == 3
        @test m[k1] == 1
        @test m[k2] == 22
        @test m[k3] == 33

        # combine with duplicate colliding keys
        ks = [k1, k2, k3, k1]
        vs = [1, 2, 3, 10]
        dd = VecDict_combine(copy(ks), copy(vs), Vector{UInt}(undef, 4), Vector{Int}(undef, 4))
        @test length(dd) == 3
        @test dd[k1] == 11
    end

    @testset "linear-scan/binary-search boundary" begin
        for n in (7, 8, 9, 20)
            ks = [Symbol("k", i) for i in 1:n]
            vs = collect(1:n)
            d = VecDict{Symbol, Int}(ks, copy(vs))
            @test length(d) == n
            for i in 1:n
                @test d[ks[i]] == i
                @test haskey(d, ks[i])
            end
            @test !haskey(d, Symbol("nope"))
            # insertion into binary-search regime
            d[Symbol("zz")] = 99
            @test length(d) == n + 1
            @test d[Symbol("zz")] == 99
        end
    end
end

@testset "worker boundary behavior (AC_MERGE_SMALL_INPUT_MAX)" begin
    @syms a b c d x y z
    # 3 terms: small path; 4+: flat path. results must agree semantically.
    s3 = a + b + c
    s4 = a + b + c + d
    @test isequal(s3, c + b + a)
    @test isequal(s4, d + c + b + a)
    @test (a + b + c) === (c + b + a)
    @test (a + b + c + d) === (d + c + b + a)
    # cancellation across the boundary
    @test isequal(a + b + c - c, a + b)
    @test isequal(a + b + c + d - d, a + b + c)
    # dedup buffer reuse must not corrupt earlier interned results
    s1 = x + y + z + a + b
    d_before = length(s1.dict)
    for _ in 1:20
        x + y + z + a + b
    end
    @test length(s1.dict) == d_before
    @test isequal(s1, x + y + z + a + b)
    m1 = x * y * z * a * b
    md_before = length(m1.dict)
    for _ in 1:20
        x * y * z * a * b
    end
    @test length(m1.dict) == md_before
    @test isequal(m1, x * y * z * a * b)
end

@testset "array witness in cancellation to zero" begin
    @syms y[1:3] z[1:3]
    # small path: merging ADD children
    @test isequal((y + z) + (-y - z), 0y) || isequal((y + z) + (-y - z), 0z)
    # flat path
    @test isequal(y + z + y - y - z - y, 0y) || isequal(y + z + y - y - z - y, 0z)
    @test isequal(y - y, 0y)
    @test isequal(y + z - y, z)
end

@testset "_mul_cancel_scan with tie runs" begin
    # exercise quick_mulmul cancellation indirectly through division
    @syms a b c x y z
    @test isequal((a * b) / (b * c), a / c)
    @test isequal((x^2 * y) / (x * y^2), x / y)
    @test isequal((x * y * z) / (x * y * z), SymbolicUtils.Const{SymReal}(1))
    @test isequal((x^2 * y^3 * z) / (x * y^2), x * y * z)

    # direct scan over dicts with multi-element tie runs: two keys of d1 and two
    # keys of d2 share one hash, in crossed orders — the multiset matching must
    # still cancel the pairs that are equal
    struct ScanKey
        h::UInt
        id::Int
    end
    Base.hash(k::ScanKey, h::UInt) = xor(k.h, h)
    Base.isequal(a::ScanKey, b::ScanKey) = a.id == b.id && a.h == b.h
    kA = ScanKey(UInt(7), 1)
    kB = ScanKey(UInt(7), 2)
    T = SymReal
    tkA = SymbolicUtils.Term{T}(identity, [kA]; type = Real)
    tkB = SymbolicUtils.Term{T}(identity, [kB]; type = Real)
    d1 = ACDict{T}()
    d1[tkA] = 2
    d1[tkB] = 3
    d2 = ACDict{T}()
    d2[tkB] = 1
    d2[tkA] = 2
    @test d1.keyhashes[1] == d1.keyhashes[2]
    @test d2.keyhashes[1] == d2.keyhashes[2]
    out = _mul_cancel_scan(d1, d2)
    @test out !== nothing
    r1, r2 = out
    # kA cancels exactly (2 vs 2); kB survives in d1 with exponent 2
    @test length(r1) == 1
    @test r1[tkB] == 2
    @test isempty(r2)
end

@testset "zero-exponent cancellation without denominators" begin
    @syms x y z
    using SymbolicUtils: term
    # a true negative-exponent ^ term (x^-2 as surface syntax is 1/x^2, a Div —
    # these construct the raw Term form instead)
    xn = term(^, x, -2; type = Real)
    xp = term(^, x, 2; type = Real)
    function nozeros(r)
        m = SymbolicUtils.@match r begin
            BSImpl.AddMul(; dict) => dict
            _ => nothing
        end
        return m === nothing || !any(iszero, values(m))
    end
    # small path (≤ 3 terms): exponent accumulates to zero within num_dict
    r = mul_worker(SymReal, (xp, xn, y))
    @test isequal(r, y)
    @test nozeros(r)
    # flat path (4+ terms)
    r2 = mul_worker(SymReal, (xp, xn, y, z))
    @test isequal(r2, y * z)
    @test nozeros(r2)
    # exact cancellation to empty
    @test mul_worker(SymReal, (xp, xn)) === SymbolicUtils.Const{SymReal}(1)
end
