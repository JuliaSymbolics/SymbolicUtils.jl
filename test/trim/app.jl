import SymbolicUtils as SU
using SymbolicUtils: BSImpl, SymReal

# `true` and `1` hash alike, so `hashcons` compares them with `isequal` through
# `WeakCacheSets`, which calls it dynamically.
function @main(args::Vector{String})::Cint
    a = SU.hashcons(BSImpl.Const{SymReal}(true, 0, nothing), true)
    b = SU.hashcons(BSImpl.Const{SymReal}(1, 0, nothing), true)
    println(Core.stdout, "hashcons ok ", isequal(a, b))
    return 0
end
