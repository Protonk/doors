"""A legal 44N+30 room walk with one optional rim contact per bit.
See docs/RECOVERY.md for the coordinates of these fixed pieces.
"""
function flag_word(values)
    bits = bits_of(values)
    approach = "LRRLRLRLRLRLRRLLRRLLRRLLRLRRL"
    bridge = "LRLRLRLRLRLRRL"
    turn(b) = "RRLRLRLLRL" * (b == 1 ? "RLLR" : "LRRL")
    # The two-row return gives the reverse appraiser both ends of the strip.
    tail = "RLRRL" * "RRLL"^(4length(bits)+2) * "RL"
    approach * join(turn.(bits),bridge) * tail
end

"""One bit per arrival. Clear before each room, OR the four retries, then read.
The public skip rule writes zero. A failed certificate never becomes a bit.
"""
function retry_flags(rooms,disks=history(rooms))
    length(rooms)==length(disks) || throw(DimensionMismatch("need one disk per room"))
    flags = falses(length(rooms))
    for (k,(room,d)) in enumerate(zip(rooms,disks))
        all(isinteger,d.center) && denominator(d.r2)==2 || continue
        for c in corner_checks(room,d)
            c.decision == Unresolved && throw(Indeterminate("unresolved corner at visit $k"))
            c.decision == Less || throw(ArgumentError("outside disk at visit $k"))
            flags[k] |= length(c.attempts)>1
        end
    end
    flags
end

"""Decode a flag_word given only its forward bits, including zeros for skips."""
function decode_flags(flags::AbstractVector{Bool})
    n,extra = divrem(length(flags)-30,44)
    n>0 && extra==0 || throw(ArgumentError("expected 44N+30 flags with N positive"))
    Int.(flags[42:28:42+28*(n-1)])
end

"""Replay three containment tests on shared bounds at p and 2p bits.

Each upper bound is the maximum over the four corners. Compare it with
m+1 strictly (strict), m+1 inclusively (closed), or m+2 inclusively (wide).
Round each exact squared distance once for the strict (once) and inclusive
(once_closed) controls at m+1.
Both passes run unconditionally. :first and :retry name the earliest pass
that certifies every corner. :skipped and :failed are not successful checks.
"""
function certificate_trace(rooms,disks=history(rooms))
    length(rooms)==length(disks) || throw(DimensionMismatch("need one disk per room"))
    status(ok) = ok[1] ? :first : ok[2] ? :retry : :failed
    map(rooms,disks) do room,d
        if !all(isinteger,d.center) || denominator(d.r2)!=2
            return (;m=nothing,bits=nothing,upper=nothing,once_upper=nothing,
                    strict=:skipped,closed=:skipped,wide=:skipped,once=:skipped,
                    once_closed=:skipped)
        end
        m = floor(BigInt,d.r2)
        # The larger cut is equivalent only on the parity class of actual minima.
        m >= 0 && iseven(m) || throw(ArgumentError("expected nonnegative even m for a minimum disk"))
        bits = max(2,ndigits(m;base=2))
        points = corners((room,))
        passes = map((bits,2bits)) do p
            setprecision(BigFloat,p) do
                upper = maximum(c -> IA.sup(checked(interval_distance2(c,d.center))),points)
                once = maximum(c -> IA.sup(checked(number(Enclosure,dist2(c,d.center)))),points)
                (;upper,once)
            end
        end
        upper = map(a -> a.upper,passes)
        once_upper = map(a -> a.once,passes)
        # Compare BigFloat endpoints to exact BigInt thresholds. In particular
        # m+2 can be a power of two and equality is a successful closed test.
        (;m,bits,upper,once_upper,strict=status(upper .< m+1),
          closed=status(upper .<= m+1),wide=status(upper .<= m+2),
          once=status(once_upper .< m+1),once_closed=status(once_upper .<= m+1))
    end
end

"""Read a frozen trace under a public rule m -> :strict, :closed or :wide.
The projection theorem assumes the rule is a fixed function of m alone.
"""
function certificate_flags(rule,trace)
    flags = falses(length(trace))
    for (k,t) in enumerate(trace)
        isnothing(t.m) && continue
        choice = rule(t.m)
        choice in (:strict,:closed,:wide) || throw(ArgumentError("unknown certificate"))
        status = getproperty(t,choice)
        status in (:first,:retry) || throw(Indeterminate("uncertified room at visit $k"))
        flags[k] = status == :retry
    end
    flags
end
