using Doors

const HELP = """
Run with julia +1.13.5 --project=julia --startup-file=no --threads=1 julia/doors.jl

  threshold                      compare three nearly identical rational targets
  walk LLRLLRLLRLR               compare directions and fit the finished strip
  cantor 1011001                 decode a message after omitting the first room
  search 9                       find the closest short walk to Mitchell chords
  weave 15250 [uniform|neighbors]  construct a walk and bound its worst error
  solid 37920                    measure the paired-row disk
"""

function resolve(f)
    result = refine(f)
    for (;bits,reason) in result.attempts
        println("  ",bits," bits    ",isnothing(reason) ? "completed" : reason)
    end
    isnothing(result.value) && throw(Indeterminate("unresolved at maximum precision"))
    result.value
end

function threshold()
    t = 52//big(11833)
    for i in -1:1
        g = t+i//big(2)^80
        p = plan(7,g)
        println("offset ",i," × 2^-80    Float64 ",Float64(g),"    ",
                length(first(build(p)))," rooms    ",p.audit)
    end
end

function walk(w)
    p = path(w)
    isnothing(p) && throw(ArgumentError("blocked walk"))
    for (name,points) in (("forward",p),("reverse",reverse(p)))
        ds = history(points[2:end-1])
        println(name,"    compulsions ",findall(==(:compulsion),decisions(points)),
                "    revisions ",summarize(ds).revisions,"    excess ",travel(ds).excess)
    end
    s = radial_strip(p[2:end-1])
    println(s.disk,"    before ",s.before,"    between ",s.between)
    fits = resolve(()->experiment(profile(s);T=Enclosure))
    println("RMS bounds    ",getproperty.(fits,:rms))
    println("table vs finer    ",decide(fits[3].rms,fits[4].rms))
end

function cantor(data)
    w = message([parse(Int,c) for c in data])
    rooms = place(w)
    println(w)
    println("full heights    ",samples(history(rooms)))
    heights = samples(appraise(rooms,[1]))
    println("omit 1          ",heights)
    println("reader          ",join(decode(heights)))
end

function weave(n,mode)
    mode in ("default","uniform","neighbors") || throw(ArgumentError(HELP))
    p = resolve(()->length_plan(n;uniform=mode!="default",neighbors=mode=="neighbors"))
    rooms,d = build(p)
    println(length(door_word(rooms))," rooms    height ",p.b,"    D² ",4d.r2)
    println("block ranking    ",p.audit,"    threshold ",p.threshold)
    peak = resolve(()->bound_worst(rooms,d))
    println("worst error    ",peak.error,"    lower witness in turns ",peak.witness_turn)
end

function main(args)
    (isempty(args) || args==["--help"]) && return print(HELP)
    args==["threshold"] && return threshold()
    length(args) in 2:3 || throw(ArgumentError(HELP))
    cmd,arg = args[1:2]
    cmd=="weave" && return weave(parse(Int,arg),get(args,3,"default"))
    length(args)==2 || throw(ArgumentError(HELP))
    cmd=="walk" && return walk(arg)
    cmd=="cantor" && return cantor(arg)
    if cmd=="search"
        runs = catalog(parse(Int,arg))
        println(resolve(()->nearest(runs;T=Enclosure)))
    elseif cmd=="solid"
        rooms,d = build(solid_plan(parse(Int,arg)))
        println(length(door_word(rooms))," rooms    D² ",4d.r2,"    inner R² ",inner_radius2(rooms))
    else
        throw(ArgumentError(HELP))
    end
end

if abspath(PROGRAM_FILE)==@__FILE__
    try
        main(ARGS)
    catch e
        e isa Union{ArgumentError,Indeterminate} || rethrow()
        showerror(stderr,e)
        println(stderr)
        exit(1)
    end
end
