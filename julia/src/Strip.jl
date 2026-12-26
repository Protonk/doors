struct Wall
    axis::Int
    offset::Q
end
struct Band
    room::Int
    inner::Wall
    outer::Wall
end
struct Sector
    start::Point
    stop::Point
    bands::Vector{Band}
end
const CENTER = Wall(1,0)
const AXES = ((1,0),(0,1),(-1,0),(0,-1))
const Profile = Vector{Tuple{Point,Point}}
ray(x,y) = (Q(x),Q(y)) ./ (abs(x)+abs(y))
diamond(p) = p[2]>=0 ? 1-p[1] : 3+p[1]

function bands(rooms,center,dir)
    hits = Tuple{Q,Band}[]
    for (i,p) in enumerate(rooms)
        inner = CENTER
        near = zero(Q)
        far,outer = nothing,CENTER
        for k in 1:2
            z = p[k]-center[k]
            h = sign(dir[k])*HALF
            t,u = (z-h)/dir[k],(z+h)/dir[k]
            if t>near
                near,inner = t,Wall(k,z-h)
            end
            if isnothing(far) || u<far
                far,outer = u,Wall(k,z+h)
            end
        end
        near<far && push!(hits,(near,Band(i,inner,outer)))
    end
    last.(sort!(hits,by=first))
end

function area(s,w)
    k = w.axis
    iszero(w.offset) && return zero(Q)
    cross(s.start,s.stop)*w.offset^2/(2s.start[k]*s.stop[k])
end

"""Exact areas up to the last hit, plus each open sector's ordered wall pairs."""
function radial_strip(rooms)
    disk = enclosing_disk(rooms)
    rays = Set{Point}(AXES)
    for p in corners(rooms)
        p==disk.center || push!(rays,ray((p .- disk.center)...))
    end
    cuts = sort!(collect(rays),by=diamond)
    sectors = Sector[]
    occupied = before = between = zero(Q)
    for (a,b) in zip(cuts,circshift(cuts,-1))
        s = Sector(a,b,bands(rooms,disk.center,a .+ b))
        push!(sectors,s)
        prev = zero(Q)
        for band in s.bands
            near,far = area(s,band.inner),area(s,band.outer)
            occupied += far-near
            if iszero(prev)
                before += near
            else
                between += near-prev
            end
            prev = far
        end
    end
    (;disk,sectors,occupied,before,between,added=before+between)
end

function profile(strip)
    changes = Profile()
    for s in strip.sectors
        totals = zeros(Q,2)
        for (;inner,outer) in s.bands
            totals[outer.axis] += outer.offset^2
            totals[inner.axis] -= inner.offset^2
        end
        ab = Tuple(totals) ./ strip.disk.r2
        (isempty(changes) || last(changes)[2]!=ab) && push!(changes,(s.start,ab))
    end
    changes
end

function has_jump(p)
    prev = last(p)[2]
    for ((x,y),ab) in p
        (x==0 && ab[2]!=prev[2] || y==0 && ab[1]!=prev[1]) && return true
        prev = ab
    end
    false
end

"""Exact closed-ray values on both sides of axis 1 (x) or 2 (y)."""
function closed_axis(rooms,disk,k)
    k in (1,2) || throw(ArgumentError("axis is 1 or 2"))
    z = disk.center[3-k]
    lines = (ceil(z-HALF),floor(z+HALF))
    positions = Set(p[k] for p in rooms if p[3-k] in lines)
    mass(t) = max(0,t+HALF)^2-max(0,t-HALF)^2
    map((1,-1)) do s
        sum((mass(s*(u-disk.center[k])) for u in positions);init=zero(Q))/disk.r2
    end
end

"""Sweep only exposed walls. Contributions of shared walls cancel exactly."""
function boundary_profile(rooms,disk)
    changes = Dict{Point,Vector{Q}}((1,0)=>zeros(Q,2))
    total = zeros(Q,2)
    occupied = Set(rooms)
    for (x,y) in occupied, (dx,dy) in AXES
        (x+dx,y+dy) in occupied && continue
        u = x-disk.center[1]+dx*HALF
        v = y-disk.center[2]+dy*HALF
        d = dx*u+dy*v
        iszero(d) && continue
        a = ray(u+dy*HALF,v-dx*HALF)
        b = ray(u-dy*HALF,v+dx*HALF)
        d<0 && ((a,b)=(b,a))
        k = dx==0 ? 2 : 1
        delta = d*abs(d)
        get!(() -> zeros(Q,2),changes,a)[k] += delta
        get!(() -> zeros(Q,2),changes,b)[k] -= delta
        diamond(a)>diamond(b) && (total[k]+=delta)
    end
    result = Profile()
    for p in sort!(collect(keys(changes)),by=diamond)
        all(iszero,changes[p]) && !isempty(result) && continue
        total .+= changes[p]
        push!(result,(p,Tuple(total) ./ disk.r2))
    end
    result
end
