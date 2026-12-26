"""Grow a sum outwards from its middle leaf, preserving the order of the inputs.
The schedule need not be a legal walk. Each pair of left leaves sums to two.
"""
function addition_trace(schedule::AbstractString;
                        bits=max(3,ndigits(length(schedule)-1;base=2)+1))
    n = length(schedule)
    n > 0 && all(c -> c in ('L','R'),schedule) ||
        throw(ArgumentError("expected a nonempty L/R schedule"))
    left = count(==('L'),schedule)
    iseven(left) || throw(ArgumentError("use an even number of left additions"))
    bits >= 3 && ndigits(n-1;base=2) < bits ||
        throw(ArgumentError("need at least three bits and length ≤ 2^(bits−1)"))
    rounding(BigFloat) == RoundNearest || throw(ArgumentError("need round-to-nearest"))

    base = big(1) << (bits-1)
    inputs = [repeat(Q[3//4,5//4],left÷2); base; ones(Q,n-left)]
    values, errors = Q[], Q[]
    setprecision(BigFloat,bits) do
        lo = hi = left+1
        acc = BigFloat(inputs[lo])
        for side in schedule
            i = side == 'L' ? (lo -= 1) : (hi += 1)
            term = BigFloat(inputs[i])
            next = side == 'L' ? term + acc : acc + term
            push!(values,Q(next))
            # Compare with the exact local sum of the actual operands.
            push!(errors,Q(next)-Q(acc)-inputs[i])
            acc = next
        end
    end
    (;inputs,values,errors,inexact=.!iszero.(errors))
end

function interval_distance2(c,center)
    I(x) = number(Enclosure,x)
    dx = I(c[1])-I(center[1])
    dy = I(c[2])-I(center[2])
    dx*dx + dy*dy
end

"""Check a room against an integral-center disk with half-odd squared radius.
Return the four certificates in SW, NW, SE, NE order. Each attempt rebuilds
the squared distance from coordinates, with a separate rounding per operation.
"""
function corner_checks(room::Grid,d::Disk; extra=0)
    all(isinteger,d.center) && d.r2 > 0 && denominator(d.r2)==2 ||
        throw(ArgumentError("need an integral center and half-odd squared radius"))
    m = floor(BigInt,d.r2)
    bits = max(2,ndigits(m;base=2)+extra)
    # Each squared corner distance is a half-integer. The strict comparison
    # with m+1 is equivalent to the closed disk test, including the rim.
    map(corners((room,))) do c
        certify(;bits,maxbits=2bits) do
            (interval_distance2(c,d.center), number(Enclosure,m+1))
        end
    end
end

"""Read only the four attempt counts at a Cantor detour. '?' means erased."""
function retry_digit(counts)
    length(counts)==4 && all(x -> x in (1,2),counts) ||
        throw(ArgumentError("need four attempt counts of one or two"))
    sw,nw,se,ne = counts
    south, north = sw+se, nw+ne
    south == north ? '?' : south > north ? '0' : '1'
end
