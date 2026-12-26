using Test, Doors
import JSON
import IntervalArithmetic as IA

fixture(file) = JSON.parsefile(joinpath(@__DIR__,"..","..","tests",file))
cases = fixture("cases.json")
q(x) = parse(Q,replace(x,"/"=>"//"))
disk(x) = isnothing(x) ? nothing : Disk((q(x[1]),q(x[2])),q(x[3]))

@testset "arithmetic" begin
    I(x) = number(Enclosure,x)
    @test decide(3//4,1)==Less
    @test decide(1.0,1.0)==Unresolved
    @test decide(Inf,Inf)==Unresolved
    @test decide(1//0,1)==Unresolved
    @test decide(I(1),I(1))==Equal
    @test decide(I(1//3),I(1//3))==Unresolved
    @test decide(I(1)+1,I(3))==Unresolved
    @test decide(sqrt(I(-1)),I(0))==Unresolved
    @test_throws ArgumentError I(0.1)
    bits = precision(BigFloat)
    x = 1+1//big(2)^80
    r = certify(()->(I(x),I(1));bits=32,maxbits=96)
    @test r.decision==Greater
    @test getproperty.(r.attempts,:bits)==[32,64,96]
    @test certify(()->(I(x),I(1));bits=32,maxbits=64).decision==Unresolved
    @test precision(BigFloat)==bits
    tasks = [Threads.@spawn(refine(()->(yield(); precision(BigFloat));bits=k)) for k in (56,88,112)]
    @test [fetch(t).value for t in tasks]==[56,88,112]
end

include("diagnostics.jl")
include("recovery.jl")

@testset "shared exact reports" begin
    for t in fixture("transcripts.json")
        p = path(t.word)
        rooms = p[2:end-1]
        @test decisions(p)==Symbol.(t.turns)
        @test history(rooms)==disk.(t.forward)
        @test history(reverse(rooms))==disk.(t.backward)
        @test appraise(rooms,[1])==disk.(t.omit_one)
        @test sort([s.rooms for s in supports(rooms)])==t.witnesses
    end
end

@testset "reversal and evidence" begin
    @test all(isnothing∘place,cases.blocked)
    @test_throws ArgumentError place("XX")
    matches = Set{String}()
    for n in 1:10
        runs = collect(valid_runs(n))
        @test length(runs)==count(x->!isnothing(place(join(x))),Iterators.product(fill("LR",n)...))
        for (w,rooms) in runs
            p,v = path(w),reversed(w)
            @test door_word(rooms,last(p))==reversed(v)==w
            @test [register(q,p) for q in path(v)]==reverse(p)
            ledger = [c for c in contacts(p) if c.active]
            @test findall(==(:compulsion),decisions(p))==sort([c.j for c in ledger if c.j<=n])
            @test findall(==(:compulsion),decisions(reverse(p)))==sort([n+1-c.i for c in ledger if c.i>0])
            first(w)=='L' && decisions(p)==decisions(reverse(p)) && push!(matches,w)
            n>8 && continue
            ds = history(rooms)
            @test last(ds)==enclosing_disk(rooms)
            @test history(reverse(rooms))==[Disk(register(d.center,p),d.r2) for d in history(place(v))]
            @test minimum(maximum(s.rooms) for s in supports(rooms))==summarize(ds).established
        end
    end
    @test Set(matching_walks(10))==matches
    @test all(knowledge(path(w))==r.prediction for (w,r) in census(8))
    p = path("RRLRRLRRLRLRRLRLR")
    @test knowledge(p)==16
    @test isnothing(knowledge(p;known_length=false))
    @test summarize(history(place(interior_tail(1)))).established==27
end

@testset "Cantor" begin
    for bits in Iterators.product(fill(0:1,3)...)
        rooms = place(hallway(bits))
        @test travel(history(rooms)).excess==3-sum(bits)
        @test travel(history(reverse(rooms))).excess==sum(bits)
        @test decode(samples(appraise(place(message(bits)),[1])))==collect(bits)
    end
    a,b = place(message([1])),place(message([0]))
    @test history(a)==history(b)
    @test appraise(a;window=1)==[Disk(p,1//2) for p in a]
    @test distinguishing_omissions(a,b)==[1,5]
    @test last(pooled_walk([1,10]))==[12481,25315]
    @test length(unique(obstruction()))==5
    @test enclosing_disk(place(staircase([0,1,1]))).center[2]==7//2
    @test forks(13)==(count=106,ties=4)
    @test check_instrument()==(checked=2081,matches=[[1,10,16],[2,8,17]])
end

@testset "strips and exposed walls" begin
    for t in cases.walks
        rooms = place(t.doors)
        haskey(t,"rooms") && @test rooms==Tuple.(t.rooms)
        s = radial_strip(rooms)
        @test s.disk==Disk(Tuple(q.(t.center)),q(t.diameter_squared)/4)
        @test (s.occupied,s.before,s.between)==(length(rooms),q(t.before),q(t.between))
        p = profile(s)
        @test p==boundary_profile(rooms,s.disk)
        if haskey(t,"east_limits")
            @test [p[end][2][1],p[1][2][1]]==q.(t.east_limits)
            @test first(closed_axis(rooms,s.disk,1))==q(t.closed_east)
        end
        if haskey(t,"rms_8")
            for T in (Float64,BigFloat,Enclosure)
                fits = experiment(p;T)
                @test all(abs(lowerfit - expected)<1e-9
                          for (fit,expected) in zip(fits,t.rms_8)
                          for lowerfit in (T==Enclosure ? IA.bounds(fit.rms) : (fit.rms,)))
            end
        end
    end
    for n in 1:8, (_,rooms) in valid_runs(n)
        s = radial_strip(rooms)
        @test s.occupied==n
        @test profile(s)==boundary_profile(rooms,s.disk)
        area = sum(first,cells(profile(s),7))/7
        @test area≈n/(π*Float64(s.disk.r2)) atol=1e-12
    end
end

@testset "periodic fits and search" begin
    square = profile(radial_strip(place("L")))
    @test isnothing(experiment(square,8192)[4].rms)
    rect = profile(radial_strip(place("LRRLLRRLLRRLLR")))
    for (half_step,rms) in ((false,.07419105),(true,.07250133))
        fits = experiment(rect;half_step,T=Enclosure)
        @test decide(fits[3].rms,fits[4].rms)==(half_step ? Greater : Less)
        @test experiment(rect;joint=true,half_step)[3].rms≈rms atol=1e-8
    end
    runs = catalog(8)
    @test length(runs)==25
    @test wins(runs)[(:table,true)]==8
    @test sum(length,values(groups(8)))==68
    @test nearest(catalog(9);T=Enclosure).word=="LRLRRLRRL"
    @test IA.in_interval(sqrt(4/(3big(π))),target_fit(square,x->0,8).rms)
    # Against zero, the congruent three-room profiles tie. No unique
    # minimum is certified by their overlapping enclosures.
    @test_throws Indeterminate nearest(catalog(3),x->0,8;T=Enclosure)
    best = nearest(catalog(9))
    @test best.word=="LRLRRLRRL"
    @test best.rms≈.2064695 atol=1e-7
end

@testset "solid disk" begin
    @test_throws ArgumentError solid_plan(267)
    for t in cases.solid
        rooms,d = build(solid_plan(t.rooms))
        @test length(door_word(rooms))==t.rooms
        @test 4d.r2==q(t.diameter_squared)
        @test inner_radius2(rooms)==q(t.inner_radius_squared)
        @test all(p->Doors.dist2(p,d.center)<=d.r2,corners(rooms))
        @test any(s->length(s.corners)==2,supports(rooms,d))
    end
end

@testset "decisions that change the walk" begin
    t = 52//big(11833)
    targets = [t+i//big(2)^80 for i in -1:1]
    @test all(==(Float64(t)),Float64.(targets))
    plans = [plan(7,g) for g in targets]
    @test [p.audit.ties for p in plans]==[0,2,0]
    @test [length(first(build(p))) for p in plans]==[1992,2024,2024]
    @test plans[2].tall==plans[3].tall==Set([(0,-4),(0,0)])
    for uniform in (false,true)
        p = plan(7,1//2;n=1993,uniform)
        @test p.audit.ties>0
        @test length(door_word(first(build(p))))==1993
    end
    @test plan(7,1//2;n=1993).tall==Set([(0,-4)])
    @test at_length(268,1)==build(solid_plan(268))
    @test_throws ArgumentError plan(7,0.25)
    @test_throws ArgumentError plan(7;n=1991)
    @test_throws ArgumentError length_plan(50000;neighbors=true)
    @test_throws ArgumentError plan(7,x->0.1)
    @test isnothing(refine(()->plan(7;n=3000);bits=8,maxbits=8).value)
    r = refine(()->plan(7;n=3000);bits=8,maxbits=128)
    @test length(r.attempts)>=2
    @test r.value.tall==plan(7;n=3000).tall
end

@testset "Mitchell construction and worst rays" begin
    for t in cases.mitchell
        neighbors = get(t,"neighbors",false)
        p = length_plan(t.rooms;uniform=t.uniform,neighbors)
        @test p.audit.method==:interval
        rooms,d = build(p)
        @test length(door_word(rooms))==t.rooms
        @test 4d.r2==q(t.diameter_squared)
        peak = estimate_worst(rooms,d)
        @test peak.error≈t.worst atol=2e-6
        @test peak.degrees≈t.degrees atol=.001
        bounds = bound_worst(rooms,d)
        @test IA.diam(bounds.error)<=1e-6
        @test IA.inf(bounds.error)-2e-6<=t.worst<=IA.sup(bounds.error)+2e-6
    end
    @test 1/8 in Doors.monotone_cuts((1//2,1//2),0.,.25)
    # This interior maximum is missed by a sweep of endpoints alone.
    a = place("LLRLRRLLR")
    d = enclosing_disk(a)
    coarse = bound_worst(a,d;tolerance=1//100)
    fine = bound_worst(a,d;tolerance=1//10^6)
    @test IA.inf(fine.error)>0.92
    @test IA.sup(coarse.error)>=IA.inf(fine.error)
    @test 132.65<estimate_worst(a,d).degrees<132.68
    a = place("LLRLRRLRLLRRLRLLRLRL")
    d = enclosing_disk(a)
    @test_throws Indeterminate bound_worst(a,d;maxboxes=1)
    @test IA.in_interval(121//125,bound_worst(a,d).error)
end

@testset "certify the shortest sufficient prefix" begin
    verify = Doors.verify_prefix
    I(a,b) = IA.interval(BigFloat,a,b)
    scores = [I(4,6),I(3,5),I(0,1)]
    # The third block is certainly out. The first two can swap. If the
    # cheaper block finishes last, removing it might still suffice.
    @test_throws Indeterminate verify(scores,[1,2,3],2,4,i->(4,8,8)[i])
    threshold,_ = verify(scores,[1,2,3],2,3,i->(4,8,8)[i])
    @test IA.bounds(threshold)==(0,1)
    @test_throws Indeterminate verify(scores,[1,2,3],1,0,i->8)
    # Stronger evidence that the cheap block comes earlier resolves it.
    scores[1] = I(6,7)
    @test !isnothing(verify(scores,[1,2,3],2,4,i->(4,8,8)[i]))
    @test IA.bounds(first(verify(scores,[1,2,3],0,0,i->8)))==(6,7)
    @test IA.bounds(first(verify(-scores,[3,2,1],3,0,i->8)))==(-7,-6)
end

@testset "two peaks and exact mirror ties" begin
    S = Doors.RadicalScore
    @test decide(S(8,2),S(2,0))==Equal
    @test decide(S(8,2),S(3,0))==Less
    @test decide(S(2,8),S(0,3))==Greater
    # Squaring the two radicands separately would reverse this comparison.
    @test decide(S(1,1//4),S(9//25,0))==Less
    for n in (2500,5000,50000)
        p = length_plan(n,two_peak;uniform=true)
        @test p.audit.method==:exact && p.audit.ties>0
        @test length(door_word(first(build(p))))==n
        generic = refine(()->length_plan(n,x->two_peak(x);mean=1//2,uniform=true);
                         bits=96,maxbits=96)
        if n==50000
            @test generic.value.tall==p.tall
            @test IA.in_interval(IA.mid(p.threshold),generic.value.threshold)
        else
            @test isnothing(generic.value)
        end
    end
end

include(joinpath(@__DIR__, "..", "dozen.jl"))
@testset "standalone reversal player" begin
    page = read(PLAYER,String)
    @test render_dozen(page)==page
end
