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
end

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
    @test 1 in distinguishing_omissions(a,b)
    @test forks(13)==(count=106,ties=4)
    @test check_instrument()==(checked=2081,matches=[[1,10,16],[2,8,17]])
end
