# Layout in the stored frame. Widen before computing areas and capacities.
function layout(b::Int)
    b>=7 && isodd(b) || throw(ArgumentError("odd height of at least 7 required"))
    w = big(b)^2+3
    r2 = (w+2)^2+(2big(b)-1)^2//4
    function reach(j)
        j in (-1,0) && return Int(w)
        h = (abs(j+1)+1)*big(b)+1
        Int(4*(isqrt(w*w-h*h)÷4))
    end
    rows = [(j,-reach(j-1),reach(j)) for j in 1-b:b-2]
    (;r2,rows)
end

function span(j,b,uniform)
    shift = uniform ? 2*(b÷4) : 0
    lo = j*b+(j==0 ? shift : 0)
    hi = (j+1)*b+(j==-1 ? shift : 0)
    lo,hi-lo
end

function capacity(b,rows,uniform)
    low = 2big(b)*(length(rows)-1)-2
    extra = big(0)
    for (j,l,r) in rows
        blocks = (big(r)-l)÷4
        low += 8blocks
        extra += 4*(last(span(j,b,uniform))-3)*blocks
    end
    low,low+extra
end

struct Plan{T}
    b::Int
    n::Union{Int,Nothing}
    uniform::Bool
    tall::Set{Grid}
    threshold::T
    audit::NamedTuple
end

function build(plan::Plan)
    (;b,n,uniform,tall) = plan
    (;r2,rows) = layout(b)
    rooms = Grid[]
    for (j,l,r) in rows
        bottom,h = span(j,b,uniform)
        y = bottom+1
        room(x,v) = push!(rooms,(iseven(j) ? x : -x-1,v))
        function up(x,height)
            for i in 0:height-1
                room(x+i%2,y+i)
                room(x+1-i%2,y+i)
            end
        end
        for x in l:4:r-1
            if x>l
                room(x-1,bottom)
                room(x,bottom)
            end
            height = (j,x) in tall ? h-2 : 1
            up(x,height)
            room(x+1,y+height)
            room(x+2,y+height)
            for i in height-1:-1:0
                room(x+2+i%2,y+i)
                room(x+3-i%2,y+i)
            end
        end
        if j!=b-2
            room(r-1,bottom)
            room(r,bottom)
            up(r,h-1)
            room(r,bottom+h)
            room(r-1,bottom+h)
        end
    end
    isnothing(n) || resize!(rooms,n)
    rooms,Disk(STORED_CENTER,r2)
end

function target_value(target,x::T) where T
    g = checked(number(T,target(x)))
    # The analytic target has range [0,1]. Intersect with this known fact.
    target===mitchell && return min(one(T),max(zero(T),g))
    if T==Enclosure && (IA.inf(g)<0 || IA.sup(g)>1)
        throw(Indeterminate("target range not certified"))
    end
    T!=Enclosure && !(0<=g<=1) && throw(DomainError(g,"target outside [0,1]"))
    g
end

function margin(target,depth,x,y,T,uniform)
    if target isa Exact
        # Squaring preserves both the sign test and, for constant targets,
        # the ordering. Keep every tie exact, even for uniform layouts.
        return uniform ? depth-(1-Q(target)) : Q(target)-depth
    end
    g = target_value(target,turn(T,(x,y)))
    d = number(T,depth)
    checked(uniform ? sqrt(d)-sqrt(one(T)-g) : g-d)
end

# Convert the exact uniform ranking key to the actual radial displacement.
function shift(d,target,T,uniform)
    if uniform && target isa Exact
        t = 1-Q(target)
        return iszero(d) ? zero(T) : number(T,d)/(sqrt(number(T,t+d))+sqrt(number(T,t)))
    end
    number(T,d)
end

"""Layout at a fixed height. Pass a rational constant or a target function."""
function plan(b::Int,target=mitchell; n::Union{Int,Nothing}=nothing,uniform=false,T=Enclosure)
    (;r2,rows) = layout(b)
    low,high = capacity(b,rows,uniform)
    isnothing(n) || low<=n<=high || throw(ArgumentError("height $b supports $low to $high rooms"))
    target isa Exact && !(0<=target<=1) && throw(ArgumentError("target outside [0,1]"))
    target isa AbstractFloat && throw(ArgumentError("supply an exact constant"))
    keys = Grid[]
    scores = (target isa Exact ? Q : T)[]
    for (j,l,r) in rows
        bottom,h = span(j,b,uniform)
        for x in l:4:r-1
            u = iseven(j) ? x+2 : -x-2
            v = bottom+(h-1)÷2
            depth = (big(u)^2+big(v)^2)/r2
            push!(keys,(j,x))
            push!(scores,margin(target,depth,u,v,T,uniform))
        end
    end
    tall = Set{Grid}()
    threshold = zero(T)
    comparisons = ties = 0
    function compare(a,b)
        comparisons += 1
        result = order(a,b)
        ties += result==Equal
        result
    end
    if isnothing(n)
        for (key,d) in zip(keys,scores)
            compare(d,zero(d))!=Less && push!(tall,key)
        end
    else
        # Lower endpoints propose an order only. Check each adjacent pair
        # before using the permutation. Stable sorting preserves exact ties.
        perm = sortperm(scores,by=lower,rev=true)
        for i in 2:length(perm)
            compare(scores[perm[i-1]],scores[perm[i]])==Less && error("bad ordering")
        end
        size = low
        last_in = nothing
        for i in perm
            if size>=n
                threshold = max(threshold,shift(scores[i],target,T,uniform))
                break
            end
            key = keys[i]
            push!(tall,key)
            size += 4*(last(span(first(key),b,uniform))-3)
            last_in = scores[i]
            if size>=n
                threshold = min(zero(T),shift(last_in,target,T,uniform))
            end
        end
    end
    method = target isa Exact ? :exact : T==Enclosure ? :interval : :estimate
    audit = (;method,comparisons,ties)
    Plan(b,n,uniform,tall,checked(threshold),audit)
end

function default_height(n::Int,target=mitchell;mean=nothing,uniform=false,T=Enclosure)
    if isnothing(mean)
        if target===mitchell
            m = inv(log(number(T,2)))-one(T)
            μ = (number(T,1//2)-m)/(log2(one(T)+m)-m)
        elseif target isa Exact
            μ = number(T,target)
        else
            throw(ArgumentError("supply the exact mean"))
        end
    else
        mean isa Exact || throw(ArgumentError("supply the exact mean"))
        μ = number(T,mean)
    end
    sign = order(μ,zero(T))
    (sign==Less || (sign==Equal && !uniform) || order(μ,one(T))==Greater) &&
        throw(ArgumentError("mean must lie in [0,1], with zero only in uniform mode"))
    best = nothing
    b = 7
    while true
        (;r2,rows) = layout(b)
        low,high = capacity(b,rows,uniform)
        low>n && break
        if n<=high
            cost = sign==Equal ? n-low : abs(number(T,n)-μ*number(T,π)*number(T,r2))
            !isnothing(best) && order(cost,first(best))!=Less && break
            best = (cost,b)
        end
        b += 2
    end
    isnothing(best) && throw(ArgumentError("no feasible height"))
    last(best)
end

function length_plan(n::Int,target=mitchell;mean=nothing,uniform=false,neighbors=false,T=Enclosure)
    neighbors && !uniform && throw(ArgumentError("neighbor comparison requires uniform mode"))
    if target isa Exact
        !isnothing(mean) && mean!=target && throw(ArgumentError("inconsistent mean"))
        target==1 && return solid_plan(n)
    end
    b = default_height(n,target;mean,uniform,T)
    best = plan(b,target;n,uniform,T)
    if neighbors
        for h in (b-2,b+2)
            h>=7 || continue
            low,high = capacity(h,layout(h).rows,uniform)
            low<=n<=high || continue
            p = plan(h,target;n,uniform,T)
            order(abs(p.threshold),abs(best.threshold))==Less && (best=p)
        end
    end
    best
end
at_length(args...;kwargs...) = build(length_plan(args...;kwargs...))
