# Same slab keys, depth and selection rule as Doors.plan. Vary the arithmetic
# of scoring the blocks, never the coordinates or the construction of rooms.
const PRECISIONS = [6:24; 28; 32; 40; 53; 64; 69:77; 80; 96]
const THRESHOLD = 52//big(11833) - 1//big(2)^80
const SUBJECTS = (mitchell, THRESHOLD, two_peak)
const DIRECTIONS = (RoundNearest, RoundDown, RoundUp)

function blocks(b)
    (;r2,rows) = layout(b)
    [(;key=(j,x), u, v, depth=(big(u)^2+big(v)^2)/r2)
        for (j,l,r) in rows for x in l:4:r-1
        for u in (iseven(j) ? x+2 : -x-2,) for v in (j*b+(b-1)÷2,)]
end

# Divide exact integers with a single rounding, even at a six-bit setting.
function quotient(q)
    @assert ndigits(numerator(q);base=2)<=160 && ndigits(denominator(q);base=2)<=160
    BigFloat(numerator(q);precision=160)/BigFloat(denominator(q);precision=160)
end

function rounded(t,z)
    (;u,v,depth) = z
    g = if t===mitchell
        a = Doors.turn(BigFloat,(u,v))
        clamp(Doors.checked(mitchell(a)),zero(a),one(a))
    elseif t===two_peak
        clamp(BigFloat(u*u)/BigFloat(u*u+v*v),BigFloat(0),BigFloat(1))
    else
        quotient(t)
    end
    g-quotient(depth)
end

function bounded(t,z)
    (;u,v,depth) = z
    t===mitchell && return Doors.margin(t,depth,u,v,Enclosure,false)
    g = t===two_peak ? big(u)^2//(big(u)^2+big(v)^2) : t
    number(Enclosure,g)-number(Enclosure,depth)
end

# Refusing a label costs a cell, never an invented equality. The budget
# experiment may stop at the first overlap. For fixed n, only the boundary
# between the two groups needs a certificate.
function budget(t,z,k,p,masks)
    setprecision(BigFloat,p) do
        bad = 0
        scores = Enclosure[]
        for (i,block) in enumerate(z)
            local s
            try
                s = bounded(t,block)
            catch e
                e isa Indeterminate || rethrow()
                return (bad==0 ? i : bad, -1)
            end
            if bad==0 && decide(s,zero(s))==Unresolved
                bad = i
            end
            if bad==0 && !isnothing(masks[1])
                @assert masks[1][i]==(decide(s,zero(s))!=Less)
            end
            push!(scores,s)
        end
        perm = sortperm(scores,by=Doors.lower,rev=true)
        try
            Doors.verify_prefix(scores,perm,k,0,i->1)
            if !isnothing(masks[2])
                @assert sort(perm[1:k])==findall(masks[2])
            end
            (bad,0)
        catch e
            e isa Indeterminate || rethrow()
            (bad,-1)
        end
    end
end

function reference(b,t,n,z)
    trial = refine(;bits=192,maxbits=768) do
        plan(b,t;n)
    end
    isnothing(trial.value) && return nothing
    plan0 = trial.value
    mask = [q.key in plan0.tall for q in z]
    rooms,disk = build(plan0)
    @assert length(rooms)==length(Set(rooms))
    @assert all(i -> sum(abs,rooms[i].-rooms[i-1])==1,2:length(rooms))
    # An ordered witness for a second implementation of the integer builder.
    check = [sum(mod(i,251)*r[a] for (i,r) in enumerate(rooms)) for a=1:2]
    (;mask,check,bits=t===mitchell ? last(trial.attempts).bits : 0)
end

function changes(mask,actual,s)
    isnothing(mask) && return nothing
    flips = findall(mask .!= actual)
    isempty(flips) && return ()
    i = first(flips)
    # With a quota, also show the first exchanged block on the other side.
    j = findfirst(l -> mask[l]!=mask[i],flips)
    witness = isnothing(j) ? [i] : [i,flips[j]]
    (flips,[string(Q(s[l])) for l in witness])
end

function study(b,t,n,k,z)
    refs = [reference(b,t,m,z) for m in (nothing,n)]
    checkedmask(r) = isnothing(r) ? nothing : r.mask
    masks = checkedmask.(refs)
    runs = [Any[] for i=1:2]
    for direction in DIRECTIONS
        sets = (Any[],Any[])
        for p in PRECISIONS
            s = setprecision(BigFloat,p) do
                setrounding(BigFloat,direction) do
                    [rounded(t,q) for q in z]
                end
            end
            @assert all(x->precision(x)==p,s)
            selected = falses(length(z))
            selected[sortperm(s,rev=true)[1:k]] .= true
            push!(sets[1],changes(masks[1],s .>= 0,s))
            push!(sets[2],changes(masks[2],selected,s))
        end
        for j=1:2
            push!(runs[j],sets[j])
        end
    end
    certs = Dict{Int,Tuple{Int,Int}}()
    function certify_at(p)
        get!(certs,p) do
            budget(t,z,k,p,masks)
        end
    end
    map(1:2) do j
        ref = refs[j]
        if isnothing(ref)
            return nothing
        end
        status = [certify_at(p)[j] for p in PRECISIONS]
        # Bit doubling with a hard cap. Share evaluations of identical rebuilt
        # inputs between rows, independently of the reference decisions.
        lastbits = map(PRECISIONS) do p
            while certify_at(p)[j]!=0 && p<96
                p=min(2p,96)
            end
            certify_at(p)[j]==0 ? p : 0
        end
        (;tall=findall(ref.mask),ref.check,ref.bits,runs=runs[j],status,lastbits)
    end
end

function column(b)
    (;rows,r2) = layout(b)
    z = blocks(b)
    low,_ = Doors.capacity(b,rows,false)
    k = length(z)÷2
    n = Int(low+4*(b-3)*k)
    targets = [study(b,t,n,k,z) for t in SUBJECTS]
    if b==7
        exact = targets[2][1]
        @assert low==1992 && isempty(exact.tall)
        @assert length(exact.runs[1][findfirst(==(53),PRECISIONS)][1])==2
    end
    (;b,rows,r4=Int(4r2),low=Int(low),n,targets)
end

function field_data()
    cols = map(7:2:23) do b
        println("height ",b)
        flush(stdout)
        column(b)
    end
    (;bits=PRECISIONS,cols)
end
