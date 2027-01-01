"""
    StackDict{K, V}

A dictionary with stack-ordered bindings. Inserting a key shadows its previous
binding until that insertion is popped. The positions of scoped bindings are
available for visibility checks.
"""
struct StackDict{K, V}
    dict::Dict{K, V}
    keys::Vector{K}
    scoped_positions::Dict{K, Int}
    shadows::Vector{Tuple{Int, V, Int}}
end

function StackDict{K, V}() where {K, V}
    return StackDict{K, V}(Dict{K, V}(), K[], Dict{K, Int}(), Tuple{Int, V, Int}[])
end

Base.length(sd::StackDict) = length(sd.keys)
Base.isempty(sd::StackDict) = isempty(sd.keys)
Base.get(sd::StackDict, key, default) = get(sd.dict, key, default)

function Base.insert!(sd::StackDict, key, value, scoped::Bool)
    pos = length(sd) + 1
    if haskey(sd.dict, key)
        push!(sd.shadows, (pos, sd.dict[key], pop!(sd.scoped_positions, key, 0)))
    end
    sd.dict[key] = value
    push!(sd.keys, key)
    scoped && (sd.scoped_positions[key] = pos)
    return sd
end

function Base.empty!(sd::StackDict)
    empty!(sd.dict)
    empty!(sd.keys)
    empty!(sd.scoped_positions)
    empty!(sd.shadows)
    return sd
end

function pop_binding!(sd::StackDict)
    pos = length(sd)
    key = pop!(sd.keys)
    delete!(sd.scoped_positions, key)
    if !isempty(sd.shadows) && first(last(sd.shadows)) == pos
        _, value, previous_pos = pop!(sd.shadows)
        sd.dict[key] = value
        iszero(previous_pos) || (sd.scoped_positions[key] = previous_pos)
    else
        delete!(sd.dict, key)
    end
    return nothing
end
