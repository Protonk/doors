# Grid indices are bounded by the length of an actual string. Geometry
# widens them before products or differences of arbitrary coordinates.
const Grid = NTuple{2,Int}
const Q = Rational{BigInt}
const Point = NTuple{2,Q}
const ENTRANCE = (0,-1)
const ORIGIN = (0,0)

function destinations(a, b)
    x, y = b
    dx, dy = b .- a
    ((x-dy, y+dx), (x+dy, y-dx))
end

"""Entrance, rooms and exit. A blocked word has no path."""
function path(word::AbstractString)
    isempty(word) && throw(ArgumentError("expected L or R"))
    all(c -> c in ('L','R'), word) || throw(ArgumentError("expected L or R"))
    p = Grid[ENTRANCE, ORIGIN]
    seen = Set(p)
    for c in word
        q = destinations(p[end-1], p[end])[c == 'L' ? 1 : 2]
        q in seen && return nothing
        push!(p,q)
        push!(seen,q)
    end
    p
end

function place(word)
    p = path(word)
    isnothing(p) ? nothing : p[2:end-1]
end

"""Encode a translated run. With no specified exit, try left first."""
function door_word(rooms, gate=nothing)
    isempty(rooms) && throw(ArgumentError("empty walk"))
    start = rooms[1]
    previous = ENTRANCE
    seen = Set([previous])
    out = IOBuffer()
    for (i, room) in enumerate(rooms)
        current = Base.Checked.checked_sub.(room, start)
        current in seen && throw(ArgumentError("revisited square"))
        push!(seen,current)
        left, right = destinations(previous,current)
        target = if i < length(rooms)
            Base.Checked.checked_sub.(rooms[i+1], start)
        elseif isnothing(gate)
            left in seen ? right : left
        else
            Base.Checked.checked_sub.(gate, start)
        end
        target in seen && throw(ArgumentError("blocked step"))
        target in (left,right) || throw(ArgumentError("expected a unit right-angle turn"))
        write(out, target == left ? 'L' : 'R')
        previous = current
    end
    String(take!(out))
end

"""Enumerate viable prefixes in lexical order, counting distinct legal exits."""
function valid_runs(n::Integer)
    n >= 1 || throw(ArgumentError("positive length required"))
    Channel{Tuple{String,Vector{Grid}}}() do ch
        seen = Set([ENTRANCE,ORIGIN])
        rooms = Grid[ORIGIN]
        function grow(prev, w)
            for (c, q) in zip("LR", destinations(prev, rooms[end]))
                q in seen && continue
                if length(rooms) == n
                    put!(ch,(w*c,copy(rooms)))
                else
                    push!(seen,q)
                    push!(rooms,q)
                    grow(rooms[end-1],w*c)
                    pop!(rooms)
                    delete!(seen,q)
                end
            end
        end
        grow(ENTRANCE,"")
    end
end
