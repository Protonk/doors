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
