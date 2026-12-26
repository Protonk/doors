reversed(w) = replace(reverse(w),'L'=>'R','R'=>'L')

function register(p, points)
    x,y = points[end-1]
    a,b = points[end-1] .- points[end]
    s,t = p
    (x+b*s+a*t, y-a*s+b*t)
end

function decisions(points)
    seen = Set([points[1]])
    map(2:length(points)-1) do k
        push!(seen,points[k])
        n = count(q -> !(q in seen), destinations(points[k-1],points[k]))
        (:failure,:compulsion,:choice)[n+1]
    end
end

"""Non-passage contacts. Gates have labels 0 and n+1 in the result."""
function contacts(points)
    seen = Dict{Grid,Int}()
    result = NamedTuple[]
    horizontal = points[2][2] == points[3][2]
    for (k,p) in enumerate(points)
        j = k-1
        for dir in ((-1,0),(1,0),(0,-1),(0,1))
            i = get(seen,p .+ dir,-1)
            (i < 0 || i == j-1 || (i==0 && k==length(points))) && continue
            active = (dir[2]==0) == (isodd(j) ? horizontal : !horizontal)
            push!(result,(;i,j,active))
        end
        seen[p] = j
    end
    result
end

function summarize(ds; T=Float64)
    final = last(ds).center
    revisions = [i for i in 2:length(ds) if ds[i].r2 != ds[i-1].r2]
    departure = nothing
    distance = zero(T)
    for i in revisions
        a,b = ds[i-1].center, ds[i].center
        a == final && (departure=i)
        distance += sqrt(number(T,dist2(a,b)))
    end
    (; revisions, first_center=findfirst(d->d.center==final,ds),
       last_departure=departure, established=isempty(revisions) ? 1 : last(revisions),
       travel=distance)
end

function alternative(prefix, disk, n=nothing)
    points = copy(prefix)
    seen = Set(points)
    function visit()
        free = filter(p->!(p in seen),destinations(points[end-1],points[end]))
        isempty(free) && return nothing
        if isnothing(n) || length(points)==n+1
            if enclosing_disk(extremes(@view points[2:end])) != disk
                return [points; [first(free)]]
            end
            !isnothing(n) && return nothing
        end
        for p in free
            push!(points,p)
            push!(seen,p)
            witness = visit()
            !isnothing(witness) && return witness
            delete!(seen,pop!(points))
        end
        nothing
    end
    visit()
end

function knowledge(p, ds=history(p[2:end-1]); known_length=true)
    n = length(ds)
    start = known_length ? 1 : findfirst(==(last(ds)),ds)
    for k in n:-1:start
        if !isnothing(alternative(p[1:k+1],last(ds),known_length ? n : nothing))
            return k<n ? k+1 : nothing
        end
    end
    start
end

"""Compare all completions sharing the same room prefix, including the exit rule."""
function census(n)
    forced = Dict{String,Union{Disk,Nothing}}()
    data = Dict()
    cache = Dict{String,Disk}()
    for (w,rooms) in valid_runs(n)
        ds = Disk[]
        for i in 1:n
            d = get!(cache,w[1:i-1]) do
                enclosing_disk(extremes(@view rooms[1:i]))
            end
            push!(ds,d)
        end
        for i in 1:n
            key = w[1:i-1]
            get!(forced,key,last(ds)) == last(ds) || (forced[key]=nothing)
        end
        data[w] = (turns=decisions(path(w)),geometry=summarize(ds))
    end
    mapreading(w,r) = begin
        prediction = findfirst(i->!isnothing(forced[w[1:i-1]]),1:n)
        (;r..., prediction, certified=max(prediction,r.geometry.established))
    end
    Dict(w=>mapreading(w,r) for (w,r) in data)
end

function interior_tail(k)
    k > 0 || throw(ArgumentError("positive sweep count required"))
    head = "EN"^(12k)*"WN"*"WS"^(6k)
    sweep = "WNWN"*"EN"^(3k)*"WN"*"WS"^(3k)
    steps = "N"*head*sweep^k*"W"
    join(steps[i:i+1] in ("NE","ES","SW","WN") ? 'R' : 'L' for i in 1:length(steps)-1)
end

function matching_walks(limit; exceptions_only=false)
    result = String[]
    limit >= 1 && !exceptions_only && push!(result,"L")
    for h in 1:limit÷2
        groups = Dict{Vector{Symbol},Vector{String}}()
        for (w,_) in valid_runs(h)
            first(w)=='L' || continue
            p = path(w)
            for c in "LR"
                q = path(w*c)
                isnothing(q) && continue
                push!(get!(groups,decisions(q),String[]),w)
                break
            end
        end
        middles = 2h<limit ? ("","L","R") : ("",)
        for group in values(groups), a in group, b in group,
            tail in (reverse(b),reversed(b)), middle in middles
            w = a*middle*tail
            exceptions_only && w in (reverse(w),reversed(w)) && continue
            p = path(w)
            !isnothing(p) && decisions(p)==decisions(reverse(p)) && push!(result,w)
        end
    end
    result
end
