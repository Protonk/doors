module Doors

import IntervalArithmetic as IA

export Q, Disk, place, path, door_word, valid_runs, reversed, register, decisions,
       contacts, corners, enclosing_disk, supports, history, appraise, travel,
       summarize, knowledge, alternative, census, interior_tail, matching_walks,
       hallway, message, staircase, samples, decode, signal, counters, candidates,
       check_instrument, pooled_walk, recover_pair, forks, distinguishing_omissions,
       obstruction, Enclosure, Order, Less, Equal, Greater, Unresolved, decide,
       number, refine, certify, Indeterminate

include("Arithmetic.jl")
include("Walk.jl")
include("Disk.jl")
include("Reversal.jl")
include("Cantor.jl")

end
