# A frame is [x, y, corner mask, x numerator, y numerator, R² numerator,
# common denominator, supporting corners in doubled coordinates].
function mask(room,d)
    all(isinteger,d.center) && denominator(d.r2)==2 || return -1
    cs = corner_checks(room,d)
    @assert all(c -> c.decision==Less,cs)
    sum(1<<(i-1) for (i,c) in enumerate(cs) if length(c.attempts)>1;init=0)
end

function memory_frames(n)
    a,b = (place(flag_word(fill(v,n))) for v=0:1)
    ds = history(a)
    @assert ds==history(b)
    changing = findall(a .!= b)
    @assert changing==[i+28j for j in 0:n-1 for i in 41:42]
    fixed = Doors.Grid[]
    frames = Vector{Int}[]
    witness = Int[]
    for (k,d) in enumerate(ds)
        a[k]==b[k] && push!(fixed,a[k])
        if k==1 || d!=ds[k-1]
            cert = first(supports(Doors.extremes(fixed),d))
            witness = [Int(2z) for p in cert.corners for z in p]
        end
        m = mask(a[k],d)
        if a[k]!=b[k]
            @assert m==0 && mask(b[k],d)==(iszero((k-42)%28) ? 4 : 0)
        end
        v = (d.center...,d.r2)
        den = lcm(denominator.(v)...)
        push!(frames,[a[k]...,m,Int.(den .* v)...,Int(den),witness...])
    end
    frames
end
memory_data() = memory_frames.(1:16)
