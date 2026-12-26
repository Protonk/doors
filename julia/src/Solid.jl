const MARGIN = 10
const STORED_CENTER = (-HALF,zero(Q))
struct SolidPlan
    n::Int
    reaches::Vector{Int}
    r2::Q
end

function widths(m)
    d = 4big(m)^2+9
    w = Int[]
    for z in 1:2:m-2
        twice = min(isqrt(d-4big(z+1)^2)-1,isqrt(d-4big(z+2)^2)+1)
        push!(w,2fld(twice-2,4)+1)
    end
    push!(w,1)
end
capacity(w) = 8sum(big,w)-4big(last(w))
function cost(m,z,a)
    z==m && return (2big(a)+1)^2+4big(m)^2
    max((2big(a)+1)^2+4big(z+1)^2,(2big(a)-1)^2+4big(z+2)^2)
end
function solid_plan(n::Int)
    lo,hi = MARGIN÷2,MARGIN
    n>=capacity(widths(2lo+1)) || throw(ArgumentError("at least 268 rooms required"))
    while capacity(widths(2hi+1))<=n
        lo,hi = hi,2hi
    end
    while hi-lo>1
        mid = (lo+hi)÷2
        if capacity(widths(2mid+1))<=n
            lo = mid
        else
            hi = mid
        end
    end
    m = 2lo+1
    w = widths(m)
    size = capacity(w)
    # Tuple order breaks ties by the smaller absolute join height.
    next(k) = minimum((cost(m,2i-1,w[i]+2),i) for i in 1:k)
    while true
        d,i = next(length(w))
        gain = i==length(w) ? 8 : 16
        if size+gain>n
            2i-1>m-MARGIN && ((d,i)=next(length(w)-MARGIN÷2))
            w[i] += 2
            return SolidPlan(n,[reverse(w);w],d//4)
        end
        w[i] += 2
        size += gain
    end
end

function build(plan::SolidPlan)
    w = plan.reaches
    m = length(w)-1
    rooms = Grid[]
    for i in 0:m-1
        a,b = w[i+1],w[i+2]
        s = iseven(i) ? 1 : -1
        for j in 0:a+b-1
            x,y = s*(j-a),2i-m+j%2
            push!(rooms,(-y-1,x),(-y-1,x+s))
        end
    end
    rooms[2:plan.n+1],Disk(STORED_CENTER,plan.r2)
end

function inner_radius2(rooms)
    occupied = Set(rooms)
    (0,0) in occupied && (-1,0) in occupied || return zero(Q)
    nearest = minimum((2max(big(u),-big(u)-1))^2+max(0,2abs(big(v))-1)^2
        for p in occupied for dir in AXES for (u,v) in (p .+ dir,) if !((u,v) in occupied))
    nearest//4
end
