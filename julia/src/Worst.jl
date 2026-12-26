# Include both open-sector limits and the actual value on every axis.
function axis_values(rooms,disk)
    x,y = closed_axis(rooms,disk,1),closed_axis(rooms,disk,2)
    zip((0//1,1//4,1//2,3//4),(x[1],y[1],x[2],y[2]))
end

function thickness(ab,t::T) where T
    z = zero(T)
    a,b = ab
    iszero(a) || (z+=number(T,a)/cospi(t+t)^2)
    iszero(b) || (z+=number(T,b)/sinpi(t+t)^2)
    checked(z)
end

function arcs(p,T)
    cuts = [turn(T,ray) for (ray,_) in p]
    push!(cuts,one(T))
    ((cuts[i],cuts[i+1],p[i][2]) for i in eachindex(p))
end

# On each part both curves are monotone. Thickness is stationary
# where tan⁴(2πt) = b/a when the coefficients have the same sign.
function monotone_cuts(ab,lo::T,hi::T) where T
    cuts = T[inv(log(T(2)))-1,1//4,1//2,3//4]
    a,b = ab
    if a*b>0
        t = atan(sqrt(sqrt(T(b/a))))/tau(T)
        append!(cuts,(t,T(1//2)-t,T(1//2)+t,1-t))
    end
    filter!(t->lo<t<hi,cuts)
    pushfirst!(sort!(cuts),lo)
    push!(cuts,hi)
end

"""Estimate the supremum and a witness direction in degrees."""
function estimate_worst(rooms,disk;T=Float64,tolerance=1//10^6)
    tol = number(T,tolerance)
    checked(tol)>0 || throw(ArgumentError("positive tolerance required"))
    best = maximum((abs(number(T,x)-mitchell(number(T,t))),number(T,t))
                   for (t,x) in axis_values(rooms,disk))
    for (lo,hi,ab) in arcs(boundary_profile(rooms,disk),T)
        cuts = monotone_cuts(ab,lo,hi)
        sample(t) = (t,thickness(ab,t),mitchell(t))
        points = sample.(cuts)
        stack = collect(zip(points,points[2:end]))
        while !isempty(stack)
            (u,f,g),(v,h,k) = pop!(stack)
            best = max(best,(abs(f-g),u),(abs(h-k),v))
            if max(abs(f-k),abs(h-g))>first(best)+tol
                m = (u+v)/2
                u<m<v || throw(Indeterminate("cannot split arc"))
                mid = sample(m)
                push!(stack,((u,f,g),mid),(mid,(v,h,k)))
            end
        end
    end
    (;error=first(best),degrees=360last(best))
end

"""Enclose the supremum. The witness bounds the error from below only."""
function bound_worst(rooms,disk; tolerance=1//10^6, maxboxes=1_000_000)
    tolerance isa Exact && isfinite(tolerance) && tolerance>0 ||
        throw(ArgumentError("supply a positive rational tolerance"))
    I(x) = number(Enclosure,x)
    tol = IA.inf(checked(I(tolerance)))
    lower_bound = upper_bound = BigFloat(0)
    witness = I(0)
    function sample(t,value)
        err = checked(abs(value-mitchell(t)))
        if IA.inf(err)>lower_bound
            lower_bound,witness = IA.inf(err),t
        end
        upper_bound = max(upper_bound,IA.sup(err))
    end
    for (t,x) in axis_values(rooms,disk)
        sample(I(t),I(x))
    end
    pieces = collect(arcs(boundary_profile(rooms,disk),Enclosure))
    for (lo,hi,ab) in pieces, t in (lo,hi)
        sample(t,thickness(ab,t))
    end
    # Endpoints are themselves enclosures. An interior split must be strictly
    # between them, so each sample comes from the sector being evaluated.
    boxes = 0
    gap(u) = IA.sup(IA.interval(BigFloat,u)-IA.interval(BigFloat,lower_bound))
    while !isempty(pieces)
        boxes += 1
        boxes<=maxboxes || throw(Indeterminate("subdivision budget exhausted"))
        lo,hi,ab = pop!(pieces)
        t = IA.interval(BigFloat,IA.inf(lo),IA.sup(hi))
        upper = IA.sup(checked(abs(thickness(ab,t)-mitchell(t))))
        if gap(upper)<=tol
            upper_bound = max(upper_bound,upper)
        else
            m = (IA.sup(lo)+IA.inf(hi))/2
            IA.sup(lo)<m<IA.inf(hi) || throw(Indeterminate("cannot certify interior split"))
            mid = IA.interval(BigFloat,m)
            sample(mid,thickness(ab,mid))
            push!(pieces,(lo,mid,ab),(mid,hi,ab))
        end
    end
    gap(upper_bound)<=tol || throw(Indeterminate("endpoint enclosure too wide"))
    (;error=IA.interval(BigFloat,lower_bound,upper_bound),witness_turn=witness,boxes)
end
