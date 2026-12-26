# Independently reproduce tests/lean-cases.json with the experimental apparatus.
using Doors
import JSON
import IntervalArithmetic as IA

q(v) = big(v[1]) // big(v[2])

function check_reports(rooms, rows)
    disks = history(rooms)
    @assert length(rows) == length(disks)
    for (k, (d, row)) in enumerate(zip(disks, rows))
        @assert d == Disk((q(row.x), q(row.y)), q(row.r2))
        corners = [(big(x)//2, big(y)//2) for (x,y) in row.support]
        @assert any(w -> w.corners == corners, supports(rooms[1:k], d))
    end
    disks
end

# corner_checks exposes precision and verdict, but not endpoints.
# Repeat its expression at each recorded precision to extract both bounds.
function check_steps(room, d, evidence)
    if !all(isinteger, d.center) || denominator(d.r2) != 2
        @assert isempty(evidence)
        return
    end
    checks = corner_checks(room, d)
    @assert length(evidence) == 4
    I(x) = number(Enclosure, x)
    for (z, c, steps) in zip(corners((room,)), checks, evidence)
        @assert c.decision == Less && length(c.attempts) == length(steps)
        for (a, (p, lo, hi)) in zip(c.attempts, steps)
            @assert a.bits == p
            setprecision(BigFloat, p) do
                x = I(z[1]) - I(d.center[1])
                y = I(z[2]) - I(d.center[2])
                bounds = x*x + y*y
                @assert 4*Q(IA.inf(bounds)) == lo && 4*Q(IA.sup(bounds)) == hi
            end
        end
    end
    @assert all(c -> c.decision == Less && length(c.attempts) == 1, corner_checks(room, d; extra=2))
end

function check_case(c)
    points = path(c.word)
    if isnothing(points)
        @assert isempty(c.points)
        return
    end
    @assert points == Tuple.(c.points)
    rooms = points[2:end-1]
    ds = check_reports(rooms, c.forward)
    check_reports(reverse(rooms), c.backward)
    @assert length(c.attempts) == length(rooms)
    for (p, d, evidence) in zip(rooms, ds, c.attempts)
        check_steps(p, d, evidence)
    end
    flags = retry_flags(rooms, ds)
    @assert flags == c.flags && accumulate(|, flags) == c.sticky
    @assert falses(length(rooms)) == c.wide  # old field means two extra precision bits
    trace = certificate_trace(rooms,ds)
    @assert certificate_flags(_ -> :strict,trace) == flags
    @assert all(t -> t.once == t.strict && t.once_closed in (:first,:skipped),trace)
    for (cut,rule) in ((1,:closed),(2,:wide))
        # Reuse the recorded upper endpoints in quarter units.
        expected = [any(a -> a[1][3] > 4*(floor(BigInt,d.r2)+cut),steps)
                    for (d,steps) in zip(ds,c.attempts)]
        @assert certificate_flags(_ -> rule,trace) == expected
    end
    if c.family == "flag"
        @assert decode_flags(flags) == c.decoded && flag_word(c.decoded) == c.word
    elseif c.family == "cantor"
        omitted = check_reports(rooms[2:end], c.omitted)
        @assert [nothing; omitted] == appraise(rooms, [1])
        @assert decode(samples([nothing; omitted])) == c.decoded && message(c.decoded) == c.word
    end
end

cases = JSON.parsefile(joinpath(@__DIR__, "..", "tests", "lean-cases.json"))
foreach(check_case, cases)
println("Julia reproduced ", length(cases), " examples")
