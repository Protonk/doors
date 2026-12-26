import Doors.Observation.Certified
import Doors.Walk.Basic

namespace Doors.Observation.Fork

open Doors.Rational

def rooms (p : Grid) : List Grid := [(0,0), (-1,0), (-1,-1), (-2,-1), p]

def fourth : Report := ⟨(-1,1), (-1,2), (13,4), [(1,1), (-5,-3)]⟩

def initialReports : List Report :=
  [⟨(0,1), (0,1), (1,2), [(1,1), (-1,-1)]⟩,
   ⟨(-1,2), (0,1), (5,4), [(1,1), (-3,-1)]⟩,
   ⟨(-1,2), (-1,2), (2,1), [(1,1), (-3,-3)]⟩,
   fourth]

def candidate : Report := ⟨(-1,1), (-1,1), (9,2), [(1,1), (-5,-5)]⟩

def submitted := initialReports ++ [candidate]

/-- Check the submitted disks without requiring a support witness. -/
def readings (p : Grid) := (List.zipWith checkRoom submitted (rooms p))

/-- Four times squared distance from the submitted center, on doubled corners. -/
def distance4 (p : Grid) : ℤ := (p.1 + 2)^2 + (p.2 + 2)^2

set_option maxHeartbeats 2000000 in
theorem fork :
    Valid [.L,.L,.R,.L,.R] ∧
    trace (0,-1) (0,0) [.L,.L,.R,.L,.R] = rooms (-2,-2) ++ [(-3,-2)] ∧
    Valid [.L,.L,.R,.R,.L] ∧
    trace (0,-1) (0,0) [.L,.L,.R,.R,.L] = rooms (-2,0) ++ [(-3,0)] ∧
    certificates (rooms (-2,-2)) submitted = true ∧
    certificates (rooms (-2,0)) (initialReports ++ [fourth]) = true ∧
    q (fourth).r2 < q candidate.r2 ∧
    readings (-2,-2) = readings (-2,0) ∧
    readings (-2,-2) = [some false, some false, some false, some false, some true] ∧
    (corners2 (-2,-2)).map distance4 =
      [(-5,1),(-5,-1),(-3,1),(-3,-1)].map distance4 ∧
    [(-5,1),(-5,-1),(-3,1),(-3,-1)].Perm (corners2 (-2,0)) := by
  refine ⟨by unfold Valid; decide, rfl, by unfold Valid; decide, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide
  · exact (List.Perm.swap _ _ _).trans
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))

end Doors.Observation.Fork
