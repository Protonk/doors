using Doors
import JSON
const ROOT = normpath(joinpath(@__DIR__, "../.."))
const SOURCE = joinpath(ROOT,"instruments")
const PUBLIC = joinpath(ROOT,"docs","figures")
source(name) = read(joinpath(SOURCE,name),String)

function publish(name,data)
    html = replace(source(name*".html"),
        "{{style}}" => source("lab.css"), "{{shared}}" => source("lab.js"),
        "{{model}}" => source(name*"-model.js"), "{{controls}}" => source(name*".js"),
        "{{data}}" => JSON.json(data))
    file = joinpath(PUBLIC,name*".html")
    if "--check" in ARGS
        read(file,String)==html || error("regenerate $file")
    else
        write(file,html)
    end
    println(name,"   ",sizeof(html)," bytes")
end

include("memory.jl")
if abspath(PROGRAM_FILE)==@__FILE__
    name=first(ARGS)
    if name=="memory"
        publish(name,memory_data())
    elseif name=="microscope"
        include("microscope.jl")
        publish(name,field_data())
    else
        error("choose memory or microscope")
    end
end
