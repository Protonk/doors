import Doors.Observation.Submission
import Doors.Construction.Write

/-! Check the proposed pass itself at all four corners, including a fine
pass submitted at a write where coarse would already have succeeded. -/

namespace Doors.Submission
open Arithmetic Certificate Doors.Flag

/-- Direct evaluation of the selected upper bounds in the entrance frame. -/
def acceptsWrite (j : ℕ) (bit fine : Bool) : Prop :=
  ∀ p ∈ Rational.corners2 (column j - 1, height bit),
    let e := evidence (radius j) ((u j : ℤ)-1) 3 p.1 p.2
    Rule.strict.accept (radius j) (if fine then e.second else e.first) = true

private theorem first (m : ℕ) (cx cy x y : ℤ) :
    corner .strict m cx cy x y = some false ↔
      Rule.strict.accept m (evidence m cx cy x y).first = true := by
  unfold corner Rule.read
  split <;> simp_all

private theorem four (a b c d : Option Bool) :
    (do
      let w ← a
      let x ← b
      let y ← c
      let z ← d
      return w || x || y || z) = some false ↔
      a = some false ∧ b = some false ∧ c = some false ∧ d = some false := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [and_assoc]

private theorem coarse (j : ℕ) (bit : Bool) :
    acceptsWrite j bit false ↔ bit = false := by
  have h := Certificate.write (fixed .strict) j bit
  rw [focus_disk,report_eligible] at h
  have eq : room .strict (radius j) ((u j:ℤ)-1) 3 (column j-1,height bit) =
      some false ↔ bit = false := by
    simpa [fixed,passes] using congrArg (fun x => x = some false) h
  rw [room,four] at eq
  simpa [acceptsWrite,Rational.corners2,first] using eq

private theorem fine (j : ℕ) (bit : Bool) : acceptsWrite j bit true := by
  intro p hp
  apply Rule.of_strict
  have hu : 7 ≤ (u j : ℤ) := by unfold u; omega
  have c : column j = 2*(u j : ℤ) := by unfold column u; omega
  have m : (radius j : ℤ) = (u j : ℤ)^2 + (u j : ℤ) + 12 := by simp [radius]
  apply fine_pass (by nlinarith)
  simp [Rational.corners2,c] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> cases bit <;>
    simp [dist4,height] <;> linarith

/-- The pass protocol agrees with the four strict comparisons at the
selected precision at every write. -/
theorem sufficient_iff_checks {n : ℕ} (b y : Message n) :
    sufficient b y ↔ ∀ i : Fin n, acceptsWrite i (b i) (y i) := by
  rw [← allowed_iff]
  apply forall_congr'
  intro i
  cases y i
  · rw [coarse]
    cases b i <;> simp
  · simp [fine]

end Doors.Submission
