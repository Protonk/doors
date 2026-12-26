@testset "same numbers, different inexact additions" begin
    ambient = precision(BigFloat)
    for m in (2,4,6)
        masks = Set{BitVector}()
        inputs = addition_trace("L"^m * "R"^m).inputs
        for sides in Iterators.product(fill("LR",2m)...)
            count(==('L'),sides)==m || continue
            a = addition_trace(join(sides))
            @test a.inputs == inputs
            @test a.values == sum(inputs)-2m+1:sum(inputs)
            @test a.inexact == [c=='L' for c in sides]
            @test sum(a.errors)==0
            push!(masks,a.inexact)
        end
        @test length(masks)==binomial(2m,m)
    end
    a = addition_trace("LR"^32;bits=7)
    b = addition_trace("L"^32 * "R"^32;bits=7)
    @test a.inputs == b.inputs
    @test a.values == b.values == 65:128
    @test a.errors[1:4] == [-1//4,0,1//4,0]
    @test a.inexact != b.inexact
    @test accumulate(|,a.inexact) == accumulate(|,b.inexact)
    @test precision(BigFloat)==ambient
    @test_throws ArgumentError addition_trace("")
    @test_throws ArgumentError addition_trace("LR")
    @test_throws ArgumentError addition_trace("LLX")
    @test_throws ArgumentError addition_trace("LLRRR";bits=3)
end

@testset "disk checks from actual arrivals" begin
    attempts(cs) = length.(getproperty.(cs,:attempts))
    function readout(rooms,ds,extra)
        map(13:4:length(rooms)-13) do k
            cs = corner_checks(rooms[k],ds[k];extra)
            @test all(c -> c.decision==Less,cs)
            retry_digit(attempts(cs))
        end
    end
    for n in 1:4
        reference = place(message(zeros(Int,n)))
        f,r = history(reference),history(reverse(reference))
        a = addition_trace(message(zeros(Int,n)))
        for bits in Iterators.product(fill(0:1,n)...)
            w = message(bits)
            rooms = place(w)
            @test history(rooms)==f && history(reverse(rooms))==r
            trace = addition_trace(w)
            @test (trace.inputs,trace.values)==(a.inputs,a.values)
            @test accumulate(|,trace.inexact)==accumulate(|,a.inexact)
            @test join(readout(rooms,f,0)) == join(bits)
            @test join(readout(rooms,f,2)) == "?"^n
        end
    end
    for n in (1,4,7,8,89,92,177,178)
        bits = repeat("101001",cld(n,6))[1:n]
        rooms = place(message(parse.(Int,collect(bits))))
        back = [(last(rooms)[1]-x,y) for (x,y) in reverse(rooms)]
        f = readout(rooms,history(rooms),1)
        r = reverse(readout(back,history(back),1))
        @test all(f[i] == (i in (1,4,89) ? '?' : bits[i]) for i in 1:n)
        @test all(r[i] == (n-i+1 in (1,4,89) ? '?' : bits[i]) for i in 1:n)
        missing = count(i -> f[i]==r[i]=='?',1:n)
        @test missing == (n in (1,7,177) ? 1 : n in (4,89,92) ? 2 : 0)
    end
    @test_throws ArgumentError retry_digit([1,2])
    @test_throws ArgumentError corner_checks((0,0),Disk((1//2,0),5//4))
    @test all(c -> c.decision==Greater,corner_checks((5,5),Disk((0,0),1//2)))
end

@testset "a retry total can distinguish identical forward reports" begin
    a,b = place("RLRLRLLRLLRLL"),place("RLRLRLLRLLRRL")
    @test history(a)==history(b)
    d = last(history(a))
    @test d == Disk((1,2),17//2)
    for (room,expected) in ((last(a),[1,1,1,1]),(last(b),[1,2,1,1]))
        checks = corner_checks(room,d)
        @test all(c -> c.decision==Less,checks)
        @test length.(getproperty.(checks,:attempts)) == expected
    end
end

@testset "precision boundaries with both detours" begin
    for t in 2:256, bit in 0:1, extra in -1:2
        m = t^2+t+2
        disk = Disk((t,1),m+1//2)
        room = (2t,2bit)
        cs = corner_checks(room,disk;extra)
        @test all(c -> c.decision==Less,cs)
        @test all(c -> Doors.dist2(c,disk.center)<=disk.r2,corners((room,)))
        counts = length.(getproperty.(cs,:attempts))
        expected = if extra == -1
            t == 3 ? [2,1,2,2] : [1,1,2,2]
        elseif extra == 0 || (extra == 1 && !ispow2(m))
            [1,1,2,1]
        else
            [1,1,1,1]
        end
        @test counts == (bit==0 ? expected : expected[[2,1,4,3]])
    end
end
