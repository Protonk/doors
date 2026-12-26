struct Disk
    center::Point
    r2::Q
end
Base.:(==)(a::Disk,b::Disk) = a.center == b.center && a.r2 == b.r2
Base.hash(d::Disk,h::UInt) = hash((d.center,d.r2),h)

const HALF = big(1)//2
const OFFSETS = [(x,y) for x in (-HALF,HALF) for y in (-HALF,HALF)]
corners(rooms) = unique!(Point[r .+ d for r in rooms for d in OFFSETS])
dist2(a::Point,b::Point) = (a[1]-b[1])^2 + (a[2]-b[2])^2
cross(a,b) = a[1]*b[2]-a[2]*b[1]

function through(a,b,c)
    u,v = b .- a, c .- a
    s = 2cross(u,v)
    h,k = dist2(a,b), dist2(a,c)
    center = a .+ ((h*v[2]-k*u[2])/s, (k*u[1]-h*v[1])/s)
    Disk(center,dist2(a,center))
end

"""Exact smallest disk, with one, two or three boundary points held fixed."""
function enclosing_disk(rooms)
    points = corners(rooms)
    isempty(points) && throw(ArgumentError("empty obligation has no disk"))
    d = Disk(first(points),0)
    for (i,a) in enumerate(points)
        dist2(a,d.center) <= d.r2 && continue
        d = Disk(a,0)
        for j in 1:i-1
            b = points[j]
            dist2(b,d.center) <= d.r2 && continue
            mid = (a .+ b) ./ 2
            d = Disk(mid,dist2(a,mid))
            for k in 1:j-1
                c = points[k]
                dist2(c,d.center) > d.r2 && (d = through(a,b,c))
            end
        end
    end
    d
end

"""All minimal antipodal and triangular certificates, in visit numbering."""
function supports(rooms, d=enclosing_disk(rooms))
    rim = [(i,p) for (i,r) in enumerate(rooms) for p in corners((r,))
           if dist2(p,d.center) == d.r2]
    dirs = [p .- d.center for (_,p) in rim]
    witness(ids) = (rooms=unique([rim[i][1] for i in ids]), corners=[rim[i][2] for i in ids])
    result = NamedTuple[]
    for j in eachindex(rim), i in 1:j-1
        a = cross(dirs[i],dirs[j])
        if iszero(a)
            push!(result, witness((i,j)))
        else
            for k in j+1:length(rim)
                b,c = cross(dirs[j],dirs[k]), cross(dirs[k],dirs[i])
                (min(a,b,c)>0 || max(a,b,c)<0) && push!(result,witness((i,j,k)))
            end
        end
    end
    result
end

# Squares between two retained extremes are in their convex hull.
function rowends(rooms)
    cols = Dict{Int,Grid}()
    for (x,y) in rooms
        l,r = get(cols,y,(x,x))
        cols[y] = (min(l,x),max(r,x))
    end
    unique!(Grid[(y,x) for (y,ends) in cols for x in ends])
end
extremes(rooms) = rowends(rowends(rooms))

"""Omissions and windows count original arrivals. Empty reports are nothing."""
function appraise(rooms, omit=Int[]; window=length(rooms))
    window > 0 || throw(ArgumentError("positive window required"))
    skipped = Set(omit)
    all(i->i isa Integer && 1<=i<=length(rooms), skipped) || throw(ArgumentError("bad visit"))
    result = Union{Disk,Nothing}[]
    retained = Grid[]
    for (k,p) in enumerate(rooms)
        if k > window && !(k-window in skipped)
            popfirst!(retained)
        end
        k in skipped || push!(retained,p)
        push!(result, isempty(retained) ? nothing : enclosing_disk(extremes(retained)))
    end
    result
end
history(rooms) = Disk[d for d in appraise(rooms)]

function travel(ds)
    l1(a,b) = sum(abs, a.center .- b.center)
    distance = l1(first(ds),last(ds))
    total = sum((l1(ds[i],ds[i+1]) for i in 1:length(ds)-1); init=zero(Q))
    (;distance, length=total, excess=total-distance)
end
