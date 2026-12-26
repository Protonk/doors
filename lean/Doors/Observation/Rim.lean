import Doors.Observation.History

namespace Doors

noncomputable section
open scoped Classical

/-- The purely geometric observation, with initialization excluded by m > 0. -/
def eligibleRim (d : Disk) (p : Grid) : Bool :=
  decide ((∃ x y : ℤ, ∃ m : ℕ, 0 < m ∧ d.x = x ∧ d.y = y ∧ d.r2 = (m : ℝ) + 1/2) ∧ Rim d p)

theorem eligibleRim_iff (d : Disk) (p : Grid) :
    eligibleRim d p = true ↔
      (∃ x y : ℤ, ∃ m : ℕ, 0 < m ∧ d.x = x ∧ d.y = y ∧ d.r2 = (m : ℝ) + 1/2) ∧ Rim d p := by
  simp [eligibleRim]

def geometricFlags (s : List Grid) : List Bool :=
  List.zipWith (fun p d => eligibleRim d p) s (diskHistory s)

end

end Doors
