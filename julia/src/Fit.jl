# Angles in turns, including exact rational grid cuts on the axes and diagonals.
function turn(T,(x,y))
    if iszero(x) || iszero(y) || abs(x)==abs(y)
        return number(T,diamond(ray(x,y))/4)
    end
    u = atan(number(T,abs(Q(y)/Q(x))))/tau(T)
    x<0 && (u=number(T,1//2)-u)
    y<0 ? one(T)-u : u
end

function mitchell(x)
    m = inv(log(one(x)+one(x)))-one(x)
    (log2(one(x)+x)-x)/(log2(one(x)+m)-m)
end

function moments(ab,lo::T,hi::T) where T
    a,b = number.(T,ab)
    left,right = tau(T)*lo,tau(T)*hi
    width = right-left
    area = first = square = zero(T)
    for i in 1:2
        iszero(ab[i]) && continue
        w,other,coord,num = i==1 ? (a,b,cos,sin) : (b,a,sin,t->-cos(t))
        l,r = coord(left),coord(right)
        u,v = num(left)/l,num(right)/r
        delta = sin(width)/(l*r)
        area += w*delta
        first += w*(width*v+log(abs(r/l)))
        square += w*delta*(w*(one(T)+(u*u+u*v+v*v)/number(T,3))+number(T,2)*other)
    end
    checked.((area,first,square))
end

"""Merge two ordered partitions, retaining exact grid coincidences."""
function cells(p,n; T=Float64)
    n>=1 || throw(ArgumentError("positive cell count required"))
    width = tau(T)/number(T,n)
    rows = fill((zero(T),zero(T),zero(T)),n)
    i = j = 1
    lo = zero(T)
    while i<=n && j<=length(p)
        wall = j==length(p) ? one(T) : turn(T,p[j+1][1])
        grid = number(T,i//n)
        side = order(wall,grid)
        hi = side==Less ? wall : grid
        order(lo,hi)==Less || throw(Indeterminate("indistinguishable angular cuts"))
        a,f,s = moments(p[j][2],lo,hi)
        offset = (lo-number(T,(i-1)//n))*tau(T)
        rows[i] = rows[i] .+ (a/width,(f+offset*a)/width^2,s/width)
        lo = hi
        side!=Less && (i+=1)
        side!=Greater && (j+=1)
    end
    i==n+1 && j==length(p)+1 || throw(Indeterminate("incomplete angular partition"))
    rows
end

# Solve the cyclic system directly. Subtract uu' to get a tridiagonal
# matrix, then restore the rank-one term by Sherman–Morrison. This also
# handles two cells, where both off-diagonal neighbors are the same knot.
function linear(rows)
    n = length(rows)
    T = typeof(rows[1][1])
    u = zeros(T,n)
    u[1] = u[end] = one(T)
    d = fill(number(T,4),n) .- u
    h = [number(T,6)*(rows[mod1(i-1,n)][2]+m-f) for (i,(m,f,_)) in enumerate(rows)]
    for i in 2:n
        d[i] -= inv(d[i-1])
        for v in (u,h)
            v[i] -= v[i-1]/d[i-1]
        end
    end
    for v in (u,h)
        v[end] /= d[end]
        for i in n-1:-1:1
            v[i] = (v[i]-v[i+1])/d[i]
        end
    end
    h .-= u .* ((h[1]+h[end])/(one(T)+u[1]+u[end]))
    collect(zip(h,circshift(h,-1)))
end

function score(rows,lines)
    length(rows)==length(lines)>0 || throw(ArgumentError("one line per cell required"))
    T = typeof(rows[1][1])
    n,two,three = number.(T,(length(rows),2,3))
    losses = T[]
    scale = zero(T)
    for ((m,f,s),(a,b)) in zip(rows,lines)
        l2 = (a*a+a*b+b*b)/three
        scale += abs(s)+l2
        push!(losses,s-two*(a*m+(b-a)*f)+l2)
    end
    mse = checked(sum(losses)/n)
    rms = if T==Enclosure
        # The integral of a square is nonnegative, even if the lower bound isn't.
        IA.sup(mse)>=0 || throw(Indeterminate("negative squared loss"))
        checked(sqrt(max(zero(T),mse)))
    elseif mse>max(32eps(T)*scale/n,-minimum(losses))
        sqrt(mse)
    else
        nothing
    end
    (;lines,losses,rms)
end

function experiment(p,n::Int=8; T=Float64,half_step=false,joint=false)
    n>=2 || throw(ArgumentError("at least two cells required"))
    fine = cells(p,Base.Checked.checked_mul(2,n);T)
    half_step && (fine=circshift(fine,-1))
    two,four = number.(T,(2,4))
    combine((m,f,s),(a,b,c)) = ((m+a)/two,(f+a+b)/four,(s+c)/two)
    rows = [combine(fine[2i-1],fine[2i]) for i in 1:n]
    share = sum(first,rows)/number(T,n)
    coarse = linear(rows)
    slopes = joint ? [number(T,12)*(f-m/two) for (m,f,_) in rows] : [b-a for (a,b) in coarse]
    drift = joint ? sum(slopes)/number(T,n) : zero(T)
    corrected = [(m-(s-drift)/two,m+(s-drift)/two) for ((m,_,_),s) in zip(rows,slopes)]
    (score(rows,fill((share,share),n)), score(rows,coarse),
     score(rows,corrected), score(fine,linear(fine)))
end

function groups(n)
    by_diameter = Dict{Q,Vector{Tuple{Q,Q,String}}}()
    for (word,rooms) in valid_runs(n)
        s = radial_strip(rooms)
        push!(get!(by_diameter,4s.disk.r2,Tuple{Q,Q,String}[]),(s.added,s.before,word))
    end
    by_diameter
end

function catalog(n)
    runs = Dict{Profile,Vector{String}}()
    for (word,rooms) in valid_runs(n)
        push!(get!(runs,boundary_profile(rooms,enclosing_disk(rooms)),String[]),word)
    end
    runs
end

function wins(runs,n=8;T=Float64,kwargs...)
    counts = Dict{Tuple{Symbol,Bool},Int}()
    for (p,words) in runs
        _,_,table,fine = experiment(p,n;T,kwargs...)
        a,b = table.rms,fine.rms
        decision = if isnothing(a) || isnothing(b)
            Unresolved
        elseif T==Enclosure
            decide(a,b)
        else
            order(a,b)
        end
        key = (decision==Less ? :table : decision==Greater ? :finer :
               decision==Equal ? :tie : :unresolved,has_jump(p))
        counts[key] = get(counts,key,0)+length(words)
    end
    counts
end

function chords(target,steps,T)
    steps>=1 || throw(ArgumentError("positive segment count required"))
    ys = [number(T,target(number(T,i//steps))) for i in 0:steps]
    collect(zip(ys,ys[2:end]))
end

function target_fit(p,target=mitchell,steps=1024;T=Enclosure)
    score(cells(p,steps;T),chords(target,steps,T))
end

function nearest(runs,target=mitchell,steps=128;T=Float64)
    lines = chords(target,steps,T)
    results = map(collect(runs)) do (p,words)
        rows = cells(p,steps;T)
        rms = score(rows,lines).rms
        isnothing(rms) && throw(Indeterminate("loss below resolution"))
        bias = sum(m-(a+b)/number(T,2) for ((m,_,_),(a,b)) in zip(rows,lines))/number(T,steps)
        (;rms,word=minimum(words),bias,shape=checked(sqrt(max(zero(T),rms^2-bias^2))))
    end
    sort!(results,by=r->(lower(r.rms),r.word))
    best = first(results)
    for r in @view results[2:end]
        order(best.rms,r.rms)
    end
    best
end
