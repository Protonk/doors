@testset "one flag per arrival" begin
    for n in 1:4
        control = place(flag_word(zeros(Int,n)))
        forward,backward = history(control),history(reverse(control))
        baseline = retry_flags(control,forward)
        @test findfirst(baseline)==6
        for b in Iterators.product(fill(0:1,n)...)
            points = path(flag_word(b))
            @test length(points)==44n+32 && last(points)==(1,-3)
            rooms = points[2:end-1]
            @test history(rooms)==forward
            @test history(reverse(rooms))==backward
            flags = retry_flags(rooms,forward)
            @test decode_flags(flags)==collect(b)
            @test findall(flags .!= baseline)==[42+28*(i-1) for i in 1:n if b[i]==1]
            @test accumulate(|,flags)==accumulate(|,baseline)
            for (i,bit) in enumerate(b)
                k,t = 42+28*(i-1),7+4*(i-1)
                @test forward[k]==forward[k-1]==Disk((t-1,3),t^2+t+25//2)
                @test rooms[k]==(2t-1,2-2bit)
                @test !any(c->length(c.attempts)>1,corner_checks(rooms[k],forward[k];extra=2))
            end
        end
    end
    @test_throws ArgumentError flag_word([])
    @test_throws ArgumentError flag_word([0,2])
    @test_throws ArgumentError decode_flags(falses(73))
    @test_throws DimensionMismatch retry_flags([(0,0)],Disk[])
    @test_throws ArgumentError retry_flags([(3,0)],[Disk((0,0),1//2)])
end

include(joinpath(@__DIR__,"..","recovery.jl"))
@testset "recovery figure and its two flag transcripts" begin
    @test recovery_figure()==read(RECOVERY_SVG,String)
end

@testset "extra rooms below the return" begin
    function padded(bits)
        rooms = place(flag_word(bits))
        for j in 0:10
            x = 1+2j
            append!(rooms,[(x,-3),(x+1,-3),(x+1,-4),(x+2,-4)])
        end
        gate = pop!(rooms)
        @test place(door_word(rooms,gate)) == rooms
        rooms
    end
    a,b = padded([0,0]),padded([1,1])
    @test history(a)==history(b)
    @test history(reverse(a))==history(reverse(b))
    @test findall(retry_flags(a) .!= retry_flags(b))==[42,70]
end

@testset "retry iff rim contact on eligible noninitial disks" begin
    # Cover also the small radii where the input coordinates can round.
    for m in 0:2:16, cx in 0:4, cy in 0:4
        d = Disk((cx,cy),m+1//2)
        farthest(r) = maximum(c -> Doors.dist2(c,d.center),corners((r,)))
        farthest((0,0))<=d.r2 || continue
        for x in cx-4:cx+4, y in cy-4:cy+4
            r = (x,y)
            far = farthest(r)
            far<=d.r2 || continue
            @test only(retry_flags([r],[d])) == (m>0 && far==d.r2)
        end
    end
    @test !only(retry_flags([(0,0)],[Disk((1//2,0),5//4)]))
end

@testset "shared containment bounds" begin
    original = precision(BigFloat)
    for bits in Iterators.product(0:1,0:1)
        rooms = place(flag_word(bits))
        disks = history(rooms)
        trace = certificate_trace(rooms,disks)
        @test trace[1].bits == 2 && trace[1].strict == :first
        @test all(t -> t.strict in (:first,:retry,:skipped),trace)
        @test [t.strict == :retry for t in trace] == retry_flags(rooms,disks)
        @test all(t -> t.once == t.strict,trace)
        @test all(t -> t.wide in (:first,:skipped),trace)
        @test all(t -> t.once_closed in (:first,:skipped),trace)
        a,b = trace[42],trace[70]
        @test (a.bits,b.bits) == (7,8)
        @test a.upper == (bits[1]==1 ? (69,137//2) : (59,117//2))
        @test b.upper == (bits[2]==1 ? (146,289//2) : (136,269//2))
        @test b.once_upper[1] == (bits[2]==1 ? 145 : 135)
        @test a.closed == :first
        @test b.closed == (bits[2]==1 ? :retry : :first)
    end
    @test precision(BigFloat)==original
    @test_throws DimensionMismatch certificate_trace([(0,0)],Disk[])
    @test_throws ArgumentError certificate_trace([(1,0)],[Disk((0,0),3//2)])
    skipped = only(certificate_trace([(0,0)],[Disk((1//2,0),5//4)]))
    @test skipped.strict == skipped.closed == skipped.wide == skipped.once == skipped.once_closed == :skipped
    bad = only(certificate_trace([(3,0)],[Disk((0,0),1//2)]))
    @test bad.strict == bad.closed == bad.wide == bad.once == bad.once_closed == :failed
end

@testset "small disks and entrance-frame rounding" begin
    # At m=2 or 6 an axial center at maximal displacement can round an
    # extreme half-coordinate. Explore every simple alternating prefix
    # in the candidate disk, even when the exit would be blocked.
    function explore(rooms,d,horizontal)
        room = last(rooms)
        if enclosing_disk(rooms)==d
            t = only(certificate_trace([room],[d]))
            @test t.wide == t.once_closed == :first
        end
        for step in (-1,1)
            next = room .+ (horizontal ? (step,0) : (0,step))
            (next in rooms || next==(0,-1)) && continue
            all(c -> Doors.dist2(c,d.center)<=d.r2,corners((next,))) || continue
            explore([rooms;next],d,!horizontal)
        end
    end
    for m in (2,4,6), x in -2:2, y in -2:2
        d = Disk((x,y),m+1//2)
        all(c -> Doors.dist2(c,d.center)<=d.r2,corners(((0,0),))) || continue
        explore([(0,0)],d,true)
    end

    # Without alternating steps the true minimum disk alone is insufficient.
    rooms = [(0,0),(2,0)]
    @test last(history(rooms)) == Disk((1,0),5//2)
    t = last(certificate_trace(rooms))
    @test t.upper == (6,5//2) && t.wide == :retry
    @test t.once_upper == (3,5//2) && t.once_closed == :first
end

@testset "all projections of three bits from fixed arithmetic" begin
    messages = vec(collect(Iterators.product(0:1,0:1,0:1)))
    traces = [certificate_trace(place(flag_word(b))) for b in messages]
    # A strict coarse pass can be proposed only where it actually suffices.
    writes = 42:28:98
    strict = [certificate_flags(_ -> :strict,t)[writes] for t in traces]
    sufficient(i,y) = all(t.upper[1+pass] < t.m+1
                          for (t,pass) in zip(traces[i][writes],y))
    for i in eachindex(traces), y in messages
        @test sufficient(i,y) == all(strict[i] .<= y)
    end
    for mask in messages
        function choose(m)
            j = max(0,isqrt(max(0,m-12))-7) ÷ 4
            j < length(mask) && mask[j+1]==1 ? :strict : :wide
        end
        words = [certificate_flags(choose,t) for t in traces]
        for (b,word) in zip(messages,words)
            @test decode_flags(word)==collect(b .* mask)
            @test findall(word .!= first(words))==[42+28*(i-1) for i in 1:3 if b[i]*mask[i]==1]
            @test count(==(word),words)==2^(3-sum(mask))
        end
        @test length(unique(words))==2^sum(mask)

        # A verdict must be constant on each class of equal full histories.
        reviewable = filter(messages) do y
            all(words[i] != words[j] || sufficient(i,y) == sufficient(j,y)
                for i in eachindex(words) for j in eachindex(words))
        end
        promoted = [max.(b, 1 .- mask) for b in messages]
        @test Set(reviewable) == Set(promoted)
        @test length(reviewable) == 2^sum(mask)
        @test all(sufficient(i,y) for (i,y) in enumerate(promoted))
        @test maximum(sum(y .- b) for (y,b) in zip(promoted,messages)) == 3-sum(mask)
        @test minimum(sum,reviewable) == 3-sum(mask)
    end
    @test length(unique([certificate_flags(_ -> :closed,t) for t in traces]))==4
    @test_throws ArgumentError certificate_flags(_ -> :once,first(traces))
    bad = certificate_trace([(3,0)],[Disk((0,0),1//2)])
    @test_throws Indeterminate certificate_flags(_ -> :wide,bad)
end

@testset "reviewing the five-room fork" begin
    a,b = place("LLRLR"),place("LLRRL")
    ds = history(a)
    @test ds[1:4] == history(b)[1:4]
    @test ds[5] == Disk((-1,-1),9//2)
    @test history(b)[5] == Disk((-1,-1//2),13//4)
    @test retry_flags(a,ds) == retry_flags(b,ds) == [false,false,false,false,true]
    @test retry_flags(b,history(b)) == falses(5)
    @test certificate_trace(a,ds) == certificate_trace(b,ds)
    @test certificate_trace(a,ds)[5].upper == (5,9//2)
    ordered(rs) = [length(c.attempts) for c in corner_checks(last(rs),last(ds))]
    @test ordered(a) == [2,1,1,1]
    @test ordered(b) == [1,2,1,1]
end
