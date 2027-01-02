using SymbolicUtils
using SymbolicUtils: ACDict, Add, BasicSymbolic, Div, FnType, Mul, Sym, SymReal, Term, shape, symtype
using Test
using JET

@syms a b

call_sym(nm::Symbol, flag::Bool) = Sym{SymReal}(
    nm; type = FnType{Tuple, flag ? Real : Number, Nothing}, shape = UnitRange{Int}[]
)
call_term(x, flag::Bool) = Term{SymReal}(
    sin, [x]; type = flag ? Real : Number, shape = UnitRange{Int}[]
)
call_add(x, y, flag::Bool) = Add{SymReal}(
    0, ACDict{SymReal}(x => 1, y => 1); type = flag ? Real : Number, shape = UnitRange{Int}[]
)
call_mul(x, y, flag::Bool) = Mul{SymReal}(
    1, ACDict{SymReal}(x => 1, y => 1); type = flag ? Real : Number, shape = UnitRange{Int}[]
)
call_div(x, y, flag::Bool) = Div{SymReal}(
    x, y, false; type = flag ? Real : Number, shape = UnitRange{Int}[]
)

@testset "safe constructors with runtime Type keyword" begin
    for flag in (true, false)
        expected = flag ? Real : Number
        s = @inferred call_sym(:_jet_sym, flag)
        @test s isa BasicSymbolic{SymReal}
        @test symtype(s) === FnType{Tuple, expected, Nothing}
        @test isempty(shape(s))

        t = @inferred call_term(a, flag)
        @test t isa BasicSymbolic{SymReal}
        @test symtype(t) === expected
        @test isempty(shape(t))

        ad = @inferred call_add(a, b, flag)
        @test ad isa BasicSymbolic{SymReal}
        @test symtype(ad) === expected
        @test isempty(shape(ad))

        ml = @inferred call_mul(a, b, flag)
        @test ml isa BasicSymbolic{SymReal}
        @test symtype(ml) === expected
        @test isempty(shape(ml))

        dv = @inferred call_div(a, b, flag)
        @test dv isa BasicSymbolic{SymReal}
        @test symtype(dv) === expected
        @test isempty(shape(dv))
    end

    # Explicit non-default shape forwarding with runtime Type keyword.
    explicit_shape = UnitRange{Int}[1:2]
    s_arr = @inferred Sym{SymReal}(:_jet_arr_sym; type = Vector{Real}, shape = explicit_shape)
    @test shape(s_arr) == explicit_shape

    # Julia 1.10 / JET 0.9 reports call-site Core.kwcall dispatch on all five wrappers,
    # and Julia 1.11 still reports it on the unchanged Add and Mul controls.
    if VERSION >= v"1.11"
        for (fn, sig) in (
                (call_sym, (Symbol, Bool)),
                (call_term, (typeof(a), Bool)),
                (call_div, (typeof(a), typeof(b), Bool)),
            )
            res = JET.report_opt(fn, sig; target_modules = (@__MODULE__,))
            @test isempty(JET.get_reports(res))
        end
    end
    if VERSION >= v"1.12"
        for (fn, sig) in (
                (call_add, (typeof(a), typeof(b), Bool)),
                (call_mul, (typeof(a), typeof(b), Bool)),
            )
            res = JET.report_opt(fn, sig; target_modules = (@__MODULE__,))
            @test isempty(JET.get_reports(res))
        end
    end
end

function norm_bounded_loop(types::Vector{Type})
    last_T = Any
    for T in types
        last_T = SymbolicUtils._normalize_complex_type(T)
    end
    return last_T
end

@testset "JET & allocations: _normalize_complex_type" begin
    norm_union(flag::Bool) = SymbolicUtils._normalize_complex_type(flag ? Real : Complex)
    res = JET.report_opt(norm_union, (Bool,); target_modules = (@__MODULE__, SymbolicUtils))
    @test isempty(JET.get_reports(res))

    norm_bounded(flag::Bool) = SymbolicUtils._normalize_complex_type(
        flag ? (Complex{<:AbstractFloat}) : (Complex{<:Integer})
    )
    res_bounded = JET.report_opt(
        norm_bounded, (Bool,); target_modules = (@__MODULE__, SymbolicUtils)
    )
    @test isempty(JET.get_reports(res_bounded))

    @test norm_bounded(true) === Complex{AbstractFloat}
    @test norm_bounded(false) === Complex{Integer}

    types = Type[
        isodd(i) ? (Complex{<:AbstractFloat}) : (Complex{<:Integer}) for i in 1:1000
    ]
    norm_bounded_loop(types)
    @test (@allocated norm_bounded_loop(types)) == 0
end
