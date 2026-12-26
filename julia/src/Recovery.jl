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
