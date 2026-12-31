using BenchmarkTools, SymbolicUtils
using SymbolicUtils: is_literal_number, @rule, ArrayMaker, IRStructure, populate_ir!, BasicSymbolic,
    search_variables!

using Random

SUITE = BenchmarkGroup()
SUITE["printing"] = BenchmarkGroup()

@syms a b c d x y[1:3] z[1:2, 1:2]; Random.seed!(123);

_make_bench_ir(expr::BasicSymbolic{T}) where {T} =
    (ir = IRStructure{T}(); populate_ir!(ir, expr); ir)

_symtype_param(::BasicSymbolic{T}) where {T} = T

@syms _poly_x::Real _poly_y::Real _poly_z::Real _poly_w::Real
@syms _wide_xs[1:100]::Real _wide_ys[1:100]::Real
@syms _ma_xs[1:400]::Real _ma_ys[1:400]::Real _ma_zs[1:400]::Real

function make_bench_makearray(n::Int; seed::Int = 42)
    T = _symtype_param(_ma_xs[1])
    rng = Random.MersenneTwister(seed)

    n_regions = clamp(
        n ÷ 5 + round(Int, randn(rng) * sqrt(n / 5)),
        4, n ÷ 2
    )

    split_pts = sort(Random.shuffle!(rng, collect(2:n))[1:(n_regions - 1)])
    starts = [1; split_pts]
    stops = [split_pts .- 1; n]
    regions = [(starts[i]:stops[i],) for i in 1:n_regions]

    values = map(1:n_regions) do i
        start, stop = starts[i], stops[i]
        len = stop - start + 1
        if len == 1
            return [_ma_xs[mod1(start, 10)] + _ma_ys[mod1(start, 10)]]
        end
        choice = rand(rng, 1:3)
        if choice == 1
            return @arrayop (k,) _ma_xs[k] * _ma_ys[k] k in 1:len
        elseif choice == 2
            return [iseven(k) ? _ma_xs[mod1(k, 10)] : _ma_ys[mod1(k, 10)] for k in 1:len]
        else
            sub_v1 = [_ma_zs[1] + _ma_xs[1]]
            sub_v2 = @arrayop (k,) _ma_ys[k] k in 1:(len - 1)
            return ArrayMaker{T}([(1:1,), (2:len,)], (sub_v1, sub_v2))
        end
    end

    return ArrayMaker{T}(regions, values)
end

function _make_chain_expr(atoms, n)
    n == 0 && return atoms[1]
    return hypot(_make_chain_expr(atoms, n - 1), atoms[mod1(n, length(atoms))])
end

function random_term(len; atoms, funs, fallback_atom = 1)
    xs = rand(atoms, len)
    while length(xs) > 1
        xs = map(Iterators.partition(xs, 2)) do xy
            x = xy[1]; y = get(xy, 2, fallback_atom)
            rand(funs)(x, y)
        end
    end
    return xs[]
end

function build_deep_expr(vars, depth)
    expr = vars[1]
    for i in 1:depth
        v = vars[mod1(i, length(vars))]
        expr = sin(expr * v + v^2 - v)
    end
    return expr
end

# Programmatic symbols: needed when an expression wants more atoms than the
# fixed list @syms creates.
_bench_sym(i) = SymbolicUtils.Sym{SymbolicUtils.SymReal}(Symbol("_bx", i); type = Real)

# An n-term canonical sum of distinct symbols.
function bench_bigsum(i0, i1)
    return SymbolicUtils.add_worker(SymbolicUtils.SymReal, [_bench_sym(i) for i in i0:i1])
end

# p <- R(θ_k) p + t_k with a fresh symbolic angle θ_k and fresh translation
# symbols (tx_k, ty_k) every iteration. expand() distributes the trig factors
# over each component's terms, so with fresh symbols per step nothing collects
# and each component ends a ~2^k-term sum of products of trig leaves.
function bench_affine_chain(k)
    x, y = _bench_sym(1), _bench_sym(2)
    for i in 1:k
        θ = SymbolicUtils.Sym{SymbolicUtils.SymReal}(Symbol("_bθ", i); type = Real)
        u = SymbolicUtils.Sym{SymbolicUtils.SymReal}(Symbol("_btx", i); type = Real)
        v = SymbolicUtils.Sym{SymbolicUtils.SymReal}(Symbol("_bty", i); type = Real)
        x, y = SymbolicUtils.expand(cos(θ) * x - sin(θ) * y + u),
            SymbolicUtils.expand(sin(θ) * x + cos(θ) * y + v)
    end
    return x
end

function batch_isequal(xs, ys, reps)
    acc = true
    n = length(xs)
    for i in 1:reps
        acc &= isequal(xs[mod1(i, n)], ys[mod1(i, n)])
    end
    return acc
end

let r = @rule(~x => ~x), rs = RuleSet([r]),
        acr = @rule(~x::is_literal_number + ~y => ~y)

    overhead = SUITE["overhead"] = BenchmarkGroup()

    iseq = overhead["isequal"] = BenchmarkGroup()
    exprs1 = [build_deep_expr([a, b, c, d], 300) for _ in 1:16]
    exprs2 = [build_deep_expr([b, c, d, a], 300) for _ in 1:16]
    iseq["identical"] = @benchmarkable batch_isequal($exprs1, $exprs1, 2000)
    iseq["different"] = @benchmarkable batch_isequal($exprs1, $exprs2, 2000)

    overhead["rule"] = BenchmarkGroup()

    overhead["rule"]["noop:Int"] = @benchmarkable $r(1)
    overhead["rule"]["noop:Sym"] = @benchmarkable $r($a)
    overhead["rule"]["noop:Term"] = @benchmarkable $r($(a + 2))

    overhead["acrule"] = BenchmarkGroup()
    overhead["acrule"]["noop:Int"] = @benchmarkable $acr(1)
    overhead["acrule"]["noop:Sym"] = @benchmarkable $acr($a)
    overhead["acrule"]["a+2"] = @benchmarkable $acr($(a + 2))
    overhead["acrule"]["a+b"] = @benchmarkable $acr($(a + b))
    overhead["acrule"]["a+2+b"] = @benchmarkable $acr($(a + 2 + b))

    overhead["ruleset"] = BenchmarkGroup()
    overhead["ruleset"]["noop:Int"] = @benchmarkable $rs(1)
    overhead["ruleset"]["noop:Sym"] = @benchmarkable $rs($a)
    overhead["ruleset"]["noop:Term"] = @benchmarkable $rs($(a + 2))

    overhead["simplify"] = BenchmarkGroup()
    overhead["simplify"]["noop:Int"] = @benchmarkable simplify(1)
    overhead["simplify"]["noop:Sym"] = @benchmarkable simplify($a)
    overhead["simplify"]["noop:Term"] = @benchmarkable simplify($(a + 2))

    ex1 = random_term(1000, atoms = [a, b, c, d, a^(-1), b^(-1), 1, 2.0], funs = [+, *])
    ex2 = random_term(1000, atoms = [a, b, c, d, a^(-1), b^(-1), 1, 2.0], funs = [/, *])

    overhead["simplify"]["randterm (+, *):serial"] = @benchmarkable simplify($ex1, simplify_fractions = false, threaded = false)
    overhead["simplify"]["randterm (/, *):serial"] = @benchmarkable simplify($ex2, simplify_fractions = false, threaded = false)
    overhead["simplify"]["randterm (+, *):thread"] = @benchmarkable simplify($ex1, simplify_fractions = false, threaded = true)
    overhead["simplify"]["randterm (/, *):thread"] = @benchmarkable simplify($ex2, simplify_fractions = false, threaded = true)

    overhead["substitute"] = BenchmarkGroup()


    # we use `fold = false` since otherwise it dynamic dispatches to `sin`/`cos` whenever
    # both arguments in the contained addition are substituted.

    overhead["substitute"]["a"] = @benchmarkable substitute(subs_expr, $(Dict(a => 1))) setup = begin
        subs_expr = (sin(a + b) + cos(b + c)) * (sin(b + c) + cos(c + a)) * (sin(c + a) + cos(a + b))
    end

    overhead["substitute"]["a,b"] = @benchmarkable substitute(subs_expr, $(Dict(a => 1, b => 2))) setup = begin
        subs_expr = (sin(a + b) + cos(b + c)) * (sin(b + c) + cos(c + a)) * (sin(c + a) + cos(a + b))
    end

    overhead["substitute"]["a,b,c"] = @benchmarkable substitute(subs_expr, $(Dict(a => 1, b => 2, c => 3))) setup = begin
        subs_expr = (sin(a + b) + cos(b + c)) * (sin(b + c) + cos(c + a)) * (sin(c + a) + cos(a + b))
    end

    overhead["get_degrees"] = BenchmarkGroup()

    let y1 = term(getindex, y, 1, type = Number),
            y2 = term(getindex, y, 2, type = Number),
            y3 = term(getindex, y, 3, type = Number),
            z11 = term(getindex, z, 1, 1, type = Number),
            z12 = term(getindex, z, 1, 2, type = Number),
            z23 = term(getindex, z, 2, 3, type = Number)

        # create a relatively large polynomial
        large_poly = SymbolicUtils.expand((x^2 + 2y1 + 3z12 + y2 * z23 + x * y1 * z12 - x^2 * z12 + x * z11 + y3 + y2 + z23 + 1)^8)
        overhead["get_degrees"]["large_poly"] = @benchmarkable SymbolicUtils.get_degrees($large_poly)
        SUITE["printing"]["large_poly"] = @benchmarkable show(devnull, $large_poly)
    end
end

let
    pform = SUITE["polyform"] = BenchmarkGroup()
    @syms a b c d e f g h i
    ex = (
        f + (
            (((g * (c^2) * (e^2)) / d - e * h * (c^2)) / b + (-c * e * f * g) / d + c * e * i) /
                (i + ((c * e * g) / d - c * h) / b + (-f * g) / d) - c * e
        ) / b +
            ((g * (f^2)) / d + ((-c * e * f * g) / d + c * f * h) / b - f * i) /
            (i + ((c * e * g) / d - c * h) / b + (-f * g) / d)
    ) / d

    o = (
        d + (e * ((c * (g + (-d * g) / d)) / (i + (-c * (h + (-e * g) / d)) / b + (-f * g) / d))) / b +
            (-f * (g + (-d * g) / d)) / (i + (-c * (h + (-e * g) / d)) / b + (-f * g) / d)
    ) / d
    pform["simplify_fractions"] = @benchmarkable simplify_fractions($ex)
    pform["iszero"] = @benchmarkable SymbolicUtils.fraction_iszero($ex)
    pform["isone"] = @benchmarkable SymbolicUtils.fraction_isone($ex)
    pform["isone:noop"] = @benchmarkable SymbolicUtils.fraction_isone($o)
    pform["iszero:noop"] = @benchmarkable SymbolicUtils.fraction_iszero($o)
    pform["easy_iszero"] = @benchmarkable SymbolicUtils.fraction_iszero($((b * (h + (-e * g) / d)) / b + (e * g) / d - h))
end

let
    arith = SUITE["arithmetic"] = BenchmarkGroup()
    atoms = [a, b, c, d, a^2, b^2, a^1.5, (b + c), b^c, 1, 2.0]
    funs = [+, *]
    exs = [random_term(5; atoms, funs) for _ in 1:50]
    @static if isdefined(SymbolicUtils, :SymReal)
        arith["addition"] = @benchmarkable SymbolicUtils.add_worker(SymReal, $exs)
    elseif isdefined(SymbolicUtils, :add_worker)
        arith["addition"] = @benchmarkable SymbolicUtils.add_worker($exs)
    else
        exs = Tuple(exs)
        arith["addition"] = @benchmarkable +($(exs)...)
    end

    funs = [*, /]
    exs = [random_term(5; atoms, funs) for _ in 1:50]
    @static if isdefined(SymbolicUtils, :SymReal)
        arith["2-arg mul"] = @benchmarkable SymbolicUtils.mul_worker(SymReal, $((exs[1], exs[2])))
        arith["multiplication"] = @benchmarkable SymbolicUtils.mul_worker(SymReal, $exs)
    elseif isdefined(SymbolicUtils, :mul_worker)
        arith["2-arg mul"] = @benchmarkable SymbolicUtils.mul_worker($((exs[1], exs[2])))
        arith["multiplication"] = @benchmarkable SymbolicUtils.mul_worker($exs)
    else
        exs = Tuple(exs)
        arith["2-arg mul"] = @benchmarkable *($(exs[1]), $(exs[2]))
        arith["multiplication"] = @benchmarkable *($(exs)...)
    end

    ex1 = random_term(50; atoms, funs)
    ex2 = random_term(50; atoms, funs)
    arith["division"] = @benchmarkable $ex1 / $ex2

    # two 100_000-term canonical sums with half their terms in common:
    # exercises the Add dict-merge plus interning of the result, not the
    # small-term fast paths
    s1 = bench_bigsum(1, 100_000)
    s2 = bench_bigsum(50_001, 150_000)
    arith["add_100k_term_sums"] = @benchmarkable $s1 + $s2

    # repeated rotation + translation of a position vector with fresh symbolic
    # angles/translations each step; component ends a ~2^k-term expanded sum
    arith["affine_chain_k10"] = @benchmarkable bench_affine_chain(10)

    # dense degree-8 polynomial in 6 atoms: the expand benchmark where the
    # per-term allocation of the polynomial backend dominates. ~11k output
    # terms.
    @syms _ex_y::Real _ex_z::Real _ex_w::Real
    deg8_expr = (x^2 + 2 * _ex_y + 3 * _ex_z + _ex_y * _ex_z + x * _ex_y * _ex_z - x^2 * _ex_z + x * _ex_w + a + b + 1)^8
    arith["expand_deg8_dense"] = @benchmarkable SymbolicUtils.expand($deg8_expr) evals = 1

    # scalarize caches its result, so each sample starts from an empty cache
    @syms _mv_L[1:512, 1:512]::Real _mv_u[1:512]::Real
    arith["scalarize_matvec_n512"] = @benchmarkable SymbolicUtils.scalarize($(_mv_L * _mv_u)) setup = (SymbolicUtils.clear_cache!(SymbolicUtils.scalarize_cached)) evals = 1
end

@static if length(methods(SymbolicUtils.clear_cache!)) < 4
    SymbolicUtils.clear_cache!(sub::SymbolicUtils.IRSubstituter) = empty!(sub.cache)
end

function bench_sub(subber, ex)
    SymbolicUtils.clear_cache!(subber)
    return subber(ex)
end

let
    atoms = atoms = [a, b, c, d, a^2, b^2, a^1.5, (b + c), b^c, 1, 2.0]
    funs = [+, *, hypot, (x, y) -> abs(x), (x, y) -> exp(x)]
    ex = random_term(100000; atoms, funs)
    rules = Dict(a => 2sin(b))
    SUITE["irstructure"] = BenchmarkGroup()
    SUITE["irstructure"]["substitute"] = BenchmarkGroup()

    subber = SymbolicUtils.Substituter{false}(rules)
    SUITE["irstructure"]["substitute"]["reference"] = @benchmarkable bench_sub($subber, $ex)
    ir = IRStructure{SymReal}()
    subber = SymbolicUtils.IRSubstituter{false}(ir, rules)
    SUITE["irstructure"]["substitute"]["IRSubstituter"] = @benchmarkable bench_sub($subber, $ex)

    # To benchmark a much more sparse substitution
    rules = Dict(abs(b + c) => 2sin(b))
    subber = SymbolicUtils.Substituter{false}(rules)
    SUITE["irstructure"]["substitute"]["sparse reference"] = @benchmarkable bench_sub($subber, $ex)
    ir = IRStructure{SymReal}()
    subber = SymbolicUtils.IRSubstituter{false}(ir, rules)
    SUITE["irstructure"]["substitute"]["sparse IRSubstituter"] = @benchmarkable bench_sub($subber, $ex)
end

let
    sv = SUITE["irstructure"]["search_variables"] = BenchmarkGroup()

    atoms_sv = [a, b, c, d, a^2, b^2, a^1.5, (b + c), b^c, 1, 2.0]
    funs_sv = [+, *, hypot, (x, y) -> abs(x), (x, y) -> exp(x)]

    # Common structure: 10 expressions all containing a large shared subtree.
    # hypot wraps base_expr as a direct child, preventing AC-flattening that would
    # eliminate the shared node.
    base_expr = random_term(5000; atoms = atoms_sv, funs = funs_sv)
    exprs_common = [hypot(base_expr, _poly_x + i) for i in 1:10]
    ir_common = IRStructure{SymReal}()
    for e in exprs_common
        populate_ir!(ir_common, e)
    end

    buf_common = Set{BasicSymbolic{SymReal}}()
    sv["common:reference"] = @benchmarkable search_variables!($buf_common, $exprs_common) setup = (empty!($buf_common))
    sv["common:IRStructure"] = @benchmarkable begin
        for e in $exprs_common
            search_variables!($buf_common, $ir_common, e)
        end
    end setup = (empty!($buf_common))

    # Dissimilar structure: 10 independently-generated expressions with no intentional
    # shared subtrees.
    exprs_dissimilar = [random_term(1000; atoms = atoms_sv, funs = funs_sv) for _ in 1:10]
    ir_dissimilar = IRStructure{SymReal}()
    for e in exprs_dissimilar
        populate_ir!(ir_dissimilar, e)
    end

    buf_dissimilar = Set{BasicSymbolic{SymReal}}()
    sv["dissimilar:reference"] = @benchmarkable search_variables!($buf_dissimilar, $exprs_dissimilar) setup = (empty!($buf_dissimilar))
    sv["dissimilar:IRStructure"] = @benchmarkable begin
        for e in $exprs_dissimilar
            search_variables!($buf_dissimilar, $ir_dissimilar, e)
        end
    end setup = (empty!($buf_dissimilar))
end

let
    si = SUITE["irstructure"]["subset_ir"] = BenchmarkGroup()

    n_chains = 20
    chain_depth = 500

    # Build n_chains disjoint chains of chain_depth hypot nodes each using non-overlapping
    # slices of _wide_xs so that no node is shared across chains.
    # Max recursion depth = chain_depth, which is safe for populate_ir!.
    chains_si = [_make_chain_expr(_wide_xs[(5i - 4):5i], chain_depth) for i in 1:n_chains]

    rules = Dict(a => 2sin(b))
    ir_si = IRStructure{SymReal}()
    for ch in chains_si
        populate_ir!(ir_si, ch)
    end
    subber_si = SymbolicUtils.IRSubstituter{false}(ir_si, rules)

    # Small: 1 chain covers ~5% of the IR (<10%)
    small_exprs_si = Set{BasicSymbolic{SymReal}}([chains_si[1]])
    # Large: first 12 chains cover ~60% of the IR (>50%), leaving 8 chains out
    large_exprs_si = chains_si[1:12]

    si["small"] = @benchmarkable SymbolicUtils.subset_ir($(subber_si.ir), $small_exprs_si)
    si["large"] = @benchmarkable SymbolicUtils.subset_ir($(subber_si.ir), $large_exprs_si)
end

let
    codegen = SUITE["codegen"] = BenchmarkGroup()

    codegen["wide_poly"] = BenchmarkGroup()
    for n_terms in (25, 50, 100)
        expr = sum(_wide_xs[i] * _wide_ys[i] for i in 1:n_terms)
        cse_expr = SymbolicUtils.Code.cse(expr)
        ir = _make_bench_ir(expr)
        codegen["wide_poly"]["n=$n_terms:toexpr"] = @benchmarkable SymbolicUtils.Code.toexpr($cse_expr)
        codegen["wide_poly"]["n=$n_terms:fast_toexpr"] = @benchmarkable SymbolicUtils.Code.fast_toexpr($expr, $ir, Dict{Any, Any}())
    end

    codegen["deep_poly"] = BenchmarkGroup()
    for deg in (6, 10, 14)
        expr = SymbolicUtils.expand((_poly_x + _poly_y + _poly_z)^deg)
        cse_expr = SymbolicUtils.Code.cse(expr)
        ir = _make_bench_ir(expr)
        codegen["deep_poly"]["deg=$deg:toexpr"] = @benchmarkable SymbolicUtils.Code.toexpr($cse_expr)
        codegen["deep_poly"]["deg=$deg:fast_toexpr"] = @benchmarkable SymbolicUtils.Code.fast_toexpr($expr, $ir, Dict{Any, Any}())
    end

    let
        expr = SymbolicUtils.expand((_poly_x + _poly_y + _poly_z + _poly_w)^12)
        cse_expr = SymbolicUtils.Code.cse(expr)
        ir = _make_bench_ir(expr)
        codegen["wide_deep_poly"] = BenchmarkGroup()
        codegen["wide_deep_poly"]["toexpr"] = @benchmarkable SymbolicUtils.Code.toexpr($cse_expr)
        codegen["wide_deep_poly"]["fast_toexpr"] = @benchmarkable SymbolicUtils.Code.fast_toexpr($expr, $ir, Dict{Any, Any}())
    end

    codegen["makearray"] = BenchmarkGroup()
    for n in (100, 200, 400)
        expr = make_bench_makearray(n)
        cse_expr = SymbolicUtils.Code.cse(expr)
        ir = _make_bench_ir(expr)
        codegen["makearray"]["n=$n:toexpr"] = @benchmarkable SymbolicUtils.Code.toexpr($cse_expr)
        codegen["makearray"]["n=$n:fast_toexpr"] = @benchmarkable SymbolicUtils.Code.fast_toexpr($expr, $ir, Dict{Any, Any}())
    end

    let
        @syms _ao_A[1:8, 1:8, 1:8]::Real _ao_B[1:8, 1:8, 1:8]::Real
        expr = @arrayop (i, j) _ao_A[i, k, l] * _ao_B[j, k, l]
        cse_expr = SymbolicUtils.Code.cse(expr)
        ir = _make_bench_ir(expr)
        codegen["arrayop_nested"] = BenchmarkGroup()
        codegen["arrayop_nested"]["toexpr"] = @benchmarkable SymbolicUtils.Code.toexpr($cse_expr)
        codegen["arrayop_nested"]["fast_toexpr"] = @benchmarkable SymbolicUtils.Code.fast_toexpr($expr, $ir, Dict{Any, Any}())
    end
end

# Compare medians for 8000 / 2000 to track binding lookup scaling without a
# wall-clock threshold in the correctness suite.
function binding_codegen_case(n)
    vars = [SymbolicUtils.Sym{SymbolicUtils.SymReal}(Symbol(:binding_, k); type = Real) for k in 1:n]
    @syms y[1:n]
    return SymbolicUtils.Code.Func(
        [SymbolicUtils.Code.DestructuredArgs(vars, :state, create_bindings = false), y], [],
        SymbolicUtils.Code.MakeArray([sin(v) * y[k] for (k, v) in enumerate(vars)], Array)
    )
end
SUITE["binding codegen"] = BenchmarkGroup()
for n in (2000, 8000)
    binding = binding_codegen_case(n)
    SUITE["binding codegen"][n] = @benchmarkable SymbolicUtils.Code.fast_toexpr(
        $binding, IRStructure{SymbolicUtils.SymReal}(), Dict{Any, Any}()
    )
end

function report_binding_codegen_scaling(; seconds = 1)
    trials = run(SUITE["binding codegen"]; seconds)
    ratio = median(trials[8000]).time / median(trials[2000]).time
    @info "binding codegen timing ratio" N8000_over_N2000 = ratio
    return ratio
end
