# Freeze the diamond knots of Unrolled at t=0, before screen rotation.
function clock_tick(x)
    a = x + number(Enclosure,1//2)
    tick = floor(Int,Doors.lower(a))
    Doors.IA.sup(a) < tick+1 && Doors.IA.inf(a) > tick && return tick
    throw(Indeterminate("clock tick touches a rounding boundary"))
end

function opening_knot(i)
    n(x) = number(Enclosure,x)
    q,r = divrem(i,32)
    a = n(q//2)*n(π) + (r==0 ? n(0) : atan(n(r//(32-r))))
    wave = (n(48) + n(25)*sin(n(2)*a-n(9//10)) + n(19)*cos(n(3)*a+n(16//25)) +
                 n(13)*sin(n(5)*a-n(1//2)) + n(7)*cos(n(7)*a))/n(100)
    clamp(clock_tick(n(256)*wave),12,253)
end

function opening_blocks(b,rows,r4,knots)
    tall = Set{Doors.Grid}()
    for (j,l,r) in rows, x in l:4:r-1
        u = iseven(j) ? x+2 : -x-2
        v = j*b+(b-1)÷2
        d = abs(u)+abs(v)
        i,s = divrem((v>=0 ? d-u : 3*d+u)*32,d)
        g = (d-s)*knots[mod1(i+1,128)] + s*knots[mod1(i+2,128)]
        g*r4 >= 4*(u*u+v*v)*d*256 && push!(tall,(j,x))
    end
    tall
end

# Wall crossings on the squared-radius clock. Two walls crossed in the
# same tick have no sample between them, so their order is immaterial.
function column(rooms,r2,turn,frames)
    a = number(Enclosure,turn)*Doors.tau(Enclosure)
    dx,dy = (turn<1//4 || turn>3//4 ? 1 : -1), (turn<1//2 ? 1 : -1)
    scale = number(Enclosure,frames/r2)
    tx,ty = scale/cos(a)^2, scale/sin(a)^2/number(Enclosure,4)
    x,y = (dx>0 ? 0 : -1), 0
    ix,iy = 1,1
    ex,ey = clock_tick(tx),clock_tick(ty)
    runs = Tuple{Int,Int}[]
    k = 0
    while k<frames
        stop = min(ex,ey,frames)
        if stop>k && (x,y) in rooms
            start = !isempty(runs) && last(runs)[2]==k ? pop!(runs)[1] : k
            push!(runs,(start,stop))
        end
        if stop==ex
            x += dx
            ix += 1
            ex = clock_tick(number(Enclosure,ix^2)*tx)
        end
        if stop==ey
            y += dy
            iy += 2
            ey = clock_tick(number(Enclosure,iy^2)*ty)
        end
        k = stop
    end
    runs
end

function breath_data()
    b,angles,frames = 7,2048,37440
    (;r2,rows) = layout(b)
    low,high = Doors.capacity(b,rows,false)
    r4 = Int(4r2)
    knots = something(refine(() -> opening_knot.(0:127)).value)
    tall = opening_blocks(b,rows,r4,knots)
    rooms = Set(first(build(Doors.Plan(b,nothing,false,tall,0,(;)))))
    runs = [something(refine(() -> column(rooms,r2,(2j+1)//(2angles),frames)).value)
            for j in 0:angles-1]
    trio = [28,1209,1525]
    @assert all(sum(z-a for (a,z) in runs[j+1])==19034 for j in trio)
    (;b,rows,r4,low=Int(low),high=Int(high),knots,runs,trio)
end
