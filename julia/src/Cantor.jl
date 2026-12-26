# Visits are one-based. Detour and counter labels in the instrument are zero-based.
function bits_of(values)
    b = collect(values)
    !isempty(b) && all(x->x in (0,1),b) || throw(ArgumentError("expected nonempty binary data"))
    Int.(b)
end

function hallway(values)
    rooms = Grid[(0,0),(1,0)]
    bits = bits_of(values)
    for (j,b) in enumerate(bits)
        x,y = 2-2b,2j
        append!(rooms,[(1,y-1),(x,y-1),(x,y),(1,y)])
    end
    y = 2length(bits)+1
    append!(rooms,[(1,y),(2,y)])
    door_word(rooms,(2,y+1))
end

function message(values)
    cap = [(0,0),(1,0),(1,1),(0,1),(0,2),(1,2),(1,3),(2,3),(2,2),(3,2),(3,1),(4,1)]
    rooms = copy(cap)
    bits = bits_of(values)
    for (j,b) in enumerate(bits)
        x,y = 2+2j,2b
        append!(rooms,[(x,y),(x+1,y),(x+1,1),(x+2,1)])
    end
    lastx = 2length(bits)+7
    append!(rooms,((lastx-x,y) for (x,y) in cap[end-2:-1:1]))
    door_word(rooms,(lastx,-1))
end

function staircase(values)
    rooms = Grid[ORIGIN]
    for b in bits_of(values), v in (1,2b-1,1)
        x,y = last(rooms)
        push!(rooms,(x+1,y),(x+1,y+v))
    end
    door_word(rooms,last(rooms) .+ (1,0))
end

function samples(ds, offset=0)
    n = length(ds)-22
    n>0 && n%4==0 && offset in 0:2 || throw(ArgumentError("bad length or phase"))
    [ds[k+offset].center[2] for k in 13:4:12+n]
end
decode(heights) = bits_of(2*(y-1) for y in heights)

function signal(active)
    bits = zeros(Int,64)
    for j in active
        0<=j<64 || throw(ArgumentError("bad cell index"))
        bits[j+1] = 1
    end
    bits
end
function bins(j)
    r,c = divrem(j,8)
    (r+1, c+9, (r+c)%8+17)
end
function counters(bits)
    length(bits)==64 || throw(ArgumentError("64 contributions required"))
    totals = zeros(Int,24)
    for (i,v) in enumerate(bits_of(bits)), k in bins(i-1)
        totals[k] += v
    end
    totals
end
function candidates(totals)
    length(totals)==24 || throw(ArgumentError("24 totals required"))
    [j for j in 0:63 if all(k->totals[k]>0,bins(j))]
end

weights() = (1:64, mod.((1:64).^2,67))
function pooled_walk(active)
    bits = signal(active)
    expanded, visits = Int[], Int[]
    for stage in weights()
        for (k,b) in zip(stage,bits)
            append!(expanded,fill(b,k))
        end
        push!(visits,6length(expanded)+1)
    end
    staircase(expanded), visits
end

function recover_pair(first,total)
    for a in 0:64
        b = first-a
        if a<=b<=64 && (a==0 || a<b) && a^2%67+b^2%67==total-first
            return [Int(i)-1 for i in (a,b) if i>0]
        end
    end
    throw(ArgumentError("no support of size at most two"))
end

function check_instrument()
    cache = Dict{Vector{Grid},Q}()
    checked = 0
    w,v = weights()
    for i in -1:63, j in i:63
        i==j && i!=-1 && continue
        active = [k for k in (i,j) if k>=0]
        bits = signal(active)
        rooms = place(message(bits))
        kept = Grid[]
        start = 2
        heights = Q[]
        for k in 13:4:265
            kept = sort!(extremes([kept; rooms[start:k]]))
            push!(heights,get!(cache,kept) do
                enclosing_disk(kept).center[2]
            end)
            start = k+1
        end
        recovered = decode(heights)
        @assert recovered == bits && candidates(counters(recovered)) == active
        u = sum(w .* bits)
        @assert recover_pair(u,u+sum(v .* bits)) == active
        checked += 1
    end
    totals = counters(signal([1,10,16]))
    cells = candidates(totals)
    matches = [[i,j,k] for i in cells for j in cells for k in cells
               if i<j<k && counters(signal([i,j,k]))==totals]
    (;checked, matches)
end

function forks(k)
    k>=3 || throw(ArgumentError("fix the first step east"))
    prefix = Grid[ORIGIN,(1,0)]
    count = ties = 0
    function visit()
        free = filter(p->!(p in prefix),destinations(prefix[end-1],prefix[end]))
        if length(prefix)==k-1
            if length(free)==2
                centers = [enclosing_disk([prefix; [p]]).center for p in free]
                count += 1
                ties += centers[1]==centers[2]
            end
            return
        end
        for p in free
            push!(prefix,p)
            visit()
            pop!(prefix)
        end
    end
    visit()
    (;count,ties)
end

distinguishing_omissions(a,b) = [k for k in eachindex(a) if appraise(a,[k]) != appraise(b,[k])]

function obstruction()
    words = String[]
    for flip in (-1,0,6)
        p = Grid[ORIGIN]
        for j in 0:8
            x = j==flip ? -1 : 1
            append!(p,[(x,2j),(x,2j+1),(0,2j+1),(0,2j+2)])
        end
        push!(words,door_word(p,(1,18)))
    end
    head = place(interior_tail(1))[1:36]
    for y in (8,10)
        push!(words,door_word([head; [(6,y)]], (5,y)))
    end
    words
end
