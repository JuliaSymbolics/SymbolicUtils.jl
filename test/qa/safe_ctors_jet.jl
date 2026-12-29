using SymbolicUtils
using SymbolicUtils: ACDict, Add, Div, FnType, Mul, Sym, SymReal, Term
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

@testset "JET: safe constructors with runtime Type keyword" begin
    for (fn, sig) in (
            (call_sym, (Symbol, Bool)),
            (call_term, (typeof(a), Bool)),
            (call_add, (typeof(a), typeof(b), Bool)),
            (call_mul, (typeof(a), typeof(b), Bool)),
            (call_div, (typeof(a), typeof(b), Bool)),
        )
        res = JET.report_opt(fn, sig; target_modules = (@__MODULE__,))
        @test isempty(JET.get_reports(res))
    end
end

@testset "JET: _normalize_complex_type has no runtime dispatch" begin
    norm_union(flag::Bool) = SymbolicUtils._normalize_complex_type(flag ? Real : Complex)
    res = JET.report_opt(norm_union, (Bool,); target_modules = (@__MODULE__, SymbolicUtils))
    @test isempty(JET.get_reports(res))
end
