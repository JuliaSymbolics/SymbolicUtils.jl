"""
    StackDict{K, V}

A dictionary with stack-ordered bindings. Inserting a key shadows its previous
binding until that insertion is popped.
"""
struct StackDict{K, V}
    positions::Dict{K, Int}
    entries::Vector{Tuple{K, V, Int}}
end

StackDict{K, V}() where {K, V} = StackDict{K, V}(Dict{K, Int}(), Tuple{K, V, Int}[])

Base.length(sd::StackDict) = length(sd.entries)
Base.isempty(sd::StackDict) = isempty(sd.entries)

function Base.insert!(sd::StackDict, key, value)
    previous = get(sd.positions, key, 0)
    push!(sd.entries, (key, value, previous))
    sd.positions[key] = length(sd.entries)
    return sd
end

function Base.empty!(sd::StackDict)
    empty!(sd.positions)
    empty!(sd.entries)
    return sd
end

function Base.pop!(sd::StackDict)
    key, value, previous = pop!(sd.entries)
    if iszero(previous)
        delete!(sd.positions, key)
    else
        sd.positions[key] = previous
    end
    return value
end
