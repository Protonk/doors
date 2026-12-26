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

# The two-peak example in UNIFORM.md is cos²(2πt). On a block ray
# (x,y) that is x²/(x²+y²), even though the angle need not be rational.
two_peak(t) = cospi(t+t)^2

struct RadicalScore
    d::Q
    c::Q
end
Base.zero(::RadicalScore) = RadicalScore(0,0)
lower(a::RadicalScore) = a

# Compare sqrt(d)-sqrt(c) for two blocks by moving both negative
# radicals across and squaring nonnegative sides. This leaves the sign
# of r + sqrt(p) - sqrt(q). Arrange r >= 0 before squaring again.
function radical_cmp(a,b)
    r = a.d+b.c-b.d-a.c
    r<0 && return -radical_cmp(b,a)
    p,q = 4a.d*b.c,4b.d*a.c
    excess = q-r^2-p
    excess<0 ? 1 : sign(cmp(4r^2*p,excess^2))
end
Base.isless(a::RadicalScore,b::RadicalScore) = radical_cmp(a,b)<0
decide(a::RadicalScore,b::RadicalScore) = (Less,Equal,Greater)[2+radical_cmp(a,b)]

function margin(target,depth,x,y,T,uniform)
    if target===two_peak
        g = big(x)^2//(big(x)^2+big(y)^2)
        return uniform ? RadicalScore(depth,1-g) : g-depth
    elseif target isa Exact
        # For a constant target the squared distances alone give the order.
        return uniform ? depth-(1-Q(target)) : Q(target)-depth
    end
    g = target_value(target,turn(T,(x,y)))
    d = number(T,depth)
    checked(uniform ? sqrt(d)-sqrt(one(T)-g) : g-d)
end

function shift(score,target,T,uniform)
    if uniform && (target isa Exact || target===two_peak)
        d,c = target===two_peak ? (score.d,score.c) : (score+1-Q(target),1-Q(target))
        return d==c ? zero(T) : number(T,d-c)/(sqrt(number(T,d))+sqrt(number(T,c)))
    end
    number(T,score)
end

# The proposed ordering inside either group is immaterial, with one
# exception. If the final block could have been cheaper than or equal
# to the trim, a shorter prefix might already have reached n.
function verify_prefix(scores,perm,k,trim,cost)
    chosen = @view perm[1:k]
    excluded = @view perm[k+1:end]
    # Descending scores, ascending input indices on ties. Compare the
    # worst possible selected key with the best possible excluded key.
    lo(i) = (IA.inf(checked(scores[i])),-i)
    hi(i) = (IA.sup(checked(scores[i])),-i)
    comparisons = 0
    if !isempty(chosen) && !isempty(excluded)
        comparisons += 1
        minimum(lo,chosen)>maximum(hi,excluded) ||
            throw(Indeterminate("block order unresolved across the cutoff"))
    end
    if !isempty(chosen)
        last_possible = minimum(hi,chosen)
        for i in chosen
            cost(i)>trim && continue
            comparisons += 1
            lo(i)>last_possible ||
                throw(Indeterminate("a cheaper last block could change the prefix"))
        end
    end
    # The true extreme need not belong to the block sorted at the edge.
    threshold = zero(Enclosure)
    isempty(chosen) || (threshold=min(threshold,reduce(min,@view scores[chosen])))
    isempty(excluded) || (threshold=max(threshold,reduce(max,@view scores[excluded])))
    threshold,comparisons
end

"""Layout at a fixed height. Pass a rational constant or a target function."""
function plan(b::Int,target=mitchell; n::Union{Int,Nothing}=nothing,uniform=false,T=Enclosure)
    (;r2,rows) = layout(b)
    low,high = capacity(b,rows,uniform)
    isnothing(n) || low<=n<=high || throw(ArgumentError("height $b supports $low to $high rooms"))
    target isa Exact && !(0<=target<=1) && throw(ArgumentError("target outside [0,1]"))
    target isa AbstractFloat && throw(ArgumentError("supply an exact constant"))
    keys = Grid[]
    exact = target isa Exact || target===two_peak
    scores = if target===two_peak && uniform
        RadicalScore[]
    elseif exact
        Q[]
    else
        T[]
    end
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
        perm = sortperm(scores,by=lower,rev=true)
        cost(i) = 4*(last(span(first(keys[i]),b,uniform))-3)
        size,k = low,0
        while size<n
            k += 1
            size += cost(perm[k])
        end
        if !exact && T==Enclosure
            threshold,comparisons = verify_prefix(scores,perm,k,size-n,cost)
        else
            for i in 2:length(perm)
                compare(scores[perm[i-1]],scores[perm[i]])==Less && error("bad ordering")
            end
            if k>0
                threshold = min(zero(T),shift(scores[perm[k]],target,T,uniform))
            end
            if k<length(perm)
                threshold = max(threshold,shift(scores[perm[k+1]],target,T,uniform))
            end
        end
        union!(tall,keys[perm[1:k]])
    end
    method = exact ? :exact : T==Enclosure ? :interval : :estimate
    audit = (;method,comparisons,ties)
    Plan(b,n,uniform,tall,checked(threshold),audit)
end

function default_height(n::Int,target=mitchell;mean=nothing,uniform=false,T=Enclosure)
    if isnothing(mean)
        if target===mitchell
            m = inv(log(number(T,2)))-one(T)
            μ = (number(T,1//2)-m)/(log2(one(T)+m)-m)
        elseif target===two_peak
            μ = number(T,1//2)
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
