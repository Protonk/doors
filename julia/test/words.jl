# One record per portable construction, for an optional cross-language check.
using Doors
import JSON

cases = JSON.parsefile(joinpath(@__DIR__,"..","..","tests","cases.json"))
for t in cases.solid
    println(door_word(first(build(solid_plan(t.rooms)))))
end
for t in cases.mitchell
    rooms,_ = at_length(t.rooms;uniform=t.uniform,neighbors=get(t,"neighbors",false))
    println(door_word(rooms))
end
