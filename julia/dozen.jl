# Precompute the animation. The browser only draws these exact reports.
using Doors
import JSON

const DOZEN = [
    "Kite" => "LRLRLRLLRLRLRLLRLRLRRLLRLLRLRLRLRLRRLLRLLRLRRLRLRLLRLLRLRLRLR",
    "Crescent" => "RLRRLRLRLRLRRLRRLRLRLLRLRRLRLRLRLRLRRLLRRLRRLLRLRLRRLRLRRLRLR",
    "Manta" => "RRLRLRLRLLRLRLLRLRLLRRLRLRLRRLLRLRLLRLRLRLRLRLLRLRLRLLRLRLRLL",
    "Anchor" => "LLRLRLLRLRLRLRLLRLLRLRRLRRLRLLRLLRRLLRLRLRLRLRLRLRLLRLLRLRLRR",
    "Breaker" => "RLRLRLRLRRLRLRRLRRLLRLRLRLRRLLRLRRLLRRLRLRRLRLRLRLRLRLRRLRRLR",
    "Gourd" => "RLRRLRLRRLLRRLRLRLRRLLRRLRLRLRLRRLRLRLRLLRRLRLRLRLRRLRRLRLRLR",
    "Hook" => "RRLRLRRLRLRLLRLLRLRLRLRLLRLRLRLRLRRLLRLRLRLLRLRLRLLRLRLRLLRLL",
    "Bow" => "LRLRLRLRLLRLRLLRLRLRLRLRLLRLRLRRLRLRLLRLRLLRRLLRLRLLRRLRLLRLR",
    "Sail" => "RLRRLRRLRLLRRLRLRLRRLRRLLRLRLLRRLRRLRLRLRLRLRLRLRLRRLRRLRLRLR",
    "Crown" => "RLRRLRLRLRLRRLRRLRLRLLRLRLRRLRLRRLRLLRLRLRLRRLRRLRLLRLRRLRRLR",
    "Hourglass" => "RRLRLRRLRLRLRLRRLRLRLRRLRLRLRLLRLRLRRLRRLLRLRLRRLRLRRLRLRLRRL",
    "Eclipse" => "RLRRLRLRLRLRRLRLRRLRLRLLRLRRLRLRRLRLLRLRLRLRRLRLRRLLRRLRLRRLR",
]
const PLAYER = joinpath(@__DIR__, "..", "docs", "figures", "dozen.html")

# Store (x, y, R²) as three fractions with a common positive denominator.
function pack_disk(d)
    values = (d.center...,d.r2)
    den = lcm(denominator.(values)...)
    record = (Int.((values .* den))...,Int(den))
    @assert all(x -> abs(x)<2^53,record)
    record
end

function reading(points)
    ds = history(points[2:end-1])
    @assert last(ds)==Disk((0,0),125//2)
    forced = findall(==(:compulsion),decisions(points))
    revisions = summarize(ds).revisions
    @assert length(forced)==12 && length(revisions)==24
    (;forced,revisions,disks=pack_disk.(ds))
end

function dozen()
    walks = map(DOZEN) do (name,word)
        points = path(word)
        @assert length(word)==61 && points[end-1:end]==[(0,2),(-1,2)]
        @assert [register(q,points) for q in path(reversed(word))]==reverse(points)
        (;name,word,rooms=points[2:end-1],outward=reading(points),inward=reading(reverse(points)))
    end
    @assert length(unique(Set(w.rooms) for w in walks))==12
    @assert length(unique(h.revisions for w in walks for h in (w.outward,w.inward)))==24
    walks
end

function render_dozen(html)
    tag = "<script type=\"application/json\" id=\"walks\">"
    before,tail = split(html,tag; limit=2)
    _,after = split(tail,"</script>"; limit=2)
    data = join(JSON.json.(dozen()),",\n")
    before * tag * "\n[\n" * data * "\n]\n</script>" * after
end

if abspath(PROGRAM_FILE)==@__FILE__
    template = read(PLAYER,String)
    page = render_dozen(template)
    if ARGS==["--check"]
        page==template || error("stale player, regenerate with julia/dozen.jl")
    elseif isempty(ARGS)
        write(PLAYER,page)
    else
        error("expected no arguments or --check")
    end
    println("12 walks, 24 distinct revision schedules, 1,464 exact reports")
end
