# The figure doubles as a pair of portable words and retry transcripts.
using Doors

const RECOVERY_SVG = joinpath(@__DIR__,"..","docs","figures","recovery.svg")

function recovery_figure()
    io = IOBuffer()
    println(io,"""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1024 536" width="1024" height="536"
        font-family="Helvetica,Arial,sans-serif" text-anchor="middle" fill="#211d38">
    <title>Two 74-room walks at visit 42</title>
    <desc>The disks agree. Only the second arrival touches the rim and sets the retry flag. Gray rooms come later.</desc>
    <rect width="1024" height="536" rx="16" fill="#fbfaf7"/>
    <path d="M512 22V476M28 480H996" stroke="#dcdbe4"/>""")
    for b in 0:1
        word = flag_word([b])
        rooms = place(word)
        ds = history(rooms)
        flags = retry_flags(rooms,ds)
        d = ds[42]
        corner = argmax(c->Doors.dist2(c,d.center),corners((rooms[42],)))
        far = Doors.dist2(corner,d.center)
        color = flags[42] ? "#b92850" : "#68429a"
        caption = flags[42] ? "On the rim" : "Inside"
        println(io,"""<g transform="translate($(512b) 0)" data-word="$word" data-flags="$(join(Int.(flags)))">
        <text x="256" y="38" font-size="24" font-weight="bold" fill="$color">$caption   ·   Flag $(Int(flags[42]))</text>
        <text x="256" y="65" font-size="17">Squared distance $(Float64(far))   ·   R² $(Float64(d.r2))</text>
        <g transform="translate(250 271) scale(23 -23)">
        <circle r="$(round(sqrt(Float64(d.r2));digits=6))" fill="white"/>""")
        points = [Int.(r .- d.center) for r in rooms]
        for (range,fill) in ((43:74,"#ebeaf0"),(1:40,"#c3e5df"),(41:42,color))
            squares = join("M$(x-.5),$(y-.5)h1v1h-1z" for (x,y) in points[range])
            println(io,"""<path d="$squares" fill="$fill" stroke="white" stroke-width=".05"/>""")
        end
        for (range,stroke) in ((42:74,"#b7b5c5"),(1:40,"#00766d"),(40:42,color),(41:42,"white"))
            line = join(("$x,$y" for (x,y) in points[range])," ")
            println(io,"""<polyline points="$line" stroke="$stroke" stroke-width=".14" fill="none"/>""")
        end
        x,y = Float64.(corner .- d.center)
        println(io,"""<circle r="$(round(sqrt(Float64(d.r2));digits=6))" fill="none" stroke="#403c55" stroke-width=".085"/>
        <path d="M0,0L$x,$y" stroke="$color" stroke-width=".09" stroke-dasharray=".19 .14"/>
        <circle r=".17"/><circle cx="$x" cy="$y" r=".2" stroke="white" stroke-width=".07" fill="$color"/>
        </g></g>""")
    end
    println(io,"""<text x="512" y="514" font-size="18">Visit 42 of 74   ·   Teal rooms came first   ·   Visits 41–42 differ   ·   Gray rooms come later</text>
    </svg>""")
    String(take!(io))
end

if abspath(PROGRAM_FILE)==@__FILE__
    write(RECOVERY_SVG,recovery_figure())
end
