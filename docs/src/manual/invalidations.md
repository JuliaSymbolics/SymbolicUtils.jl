# Avoiding invalidations

Julia discards compiled code when a new method could change what it calls. Most values in
SymbolicUtils have abstract types: a coefficient is a `Number`, a constant can be anything.
If the compiler resolves a call on such a value, the caller depends on every method that a
package may add later. Loading Makie, for instance, adds integer and fixed-point types with
their own `convert`, `promote_rule` and `>` methods. The code that is lost is compiled again
in the first model a user builds.

`test/invalidations.jl` adds methods like those and checks that the main functions survive.

## What to do about a call that invalidates

Use the first of these that works:

1. **Make the call inferable.** Assert a type that is known, as in `length(v)::Int`, or branch
   on the common type first, as in `a isa Int && b isa Int`.
2. **Call a function with many methods.** Inference may stop resolving a call when too many
   methods match, and then nothing depends on it. The limit is a heuristic, three methods by
   default, so measure on the Julia versions you support. `>` has one generic method,
   `x > y = y < x`, and `<` has many: write `b < a` instead of `a > b` when the arguments are
   abstract numbers.
3. **Avoid `any`, `all` and broadcasting on arrays of abstract elements.** On Julia 1.12 they
   infer through generic indexing and iteration, which any new integer type invalidates. Write
   `any(f(x) for x in xs)` or a loop.
4. **Use `invokelatest`.** It hides the call from the compiler, so the caller stays valid
   whatever is added.

## When to use `invokelatest`

Use it only if all of these hold:

- the argument types are abstract by design, so the call is dispatched at run time anyway
- the call is not in an inner loop, or the work behind it is much larger than one dispatch
- a measurement shows that code is lost without it

Assert the type of the result, as in `invokelatest(f, x)::T`, because it is inferred as `Any`.
State next to the call which method is the problem.

## Measuring

This lists what a package discards, each method instance followed by the depth at which it
depends on the new method, and then that method:

```julia
using SymbolicUtils
invalidated = ccall(:jl_debug_method_invalidation, Any, (Cint,), 1)
using GLMakie
ccall(:jl_debug_method_invalidation, Any, (Cint,), 0)
```

Repeat it with ModelingToolkit loaded before the package. It compiles SymbolicUtils functions
for more types, so it can lose code that SymbolicUtils alone does not.
[SnoopCompile.jl](https://github.com/timholy/SnoopCompile.jl) presents the same list as trees.
