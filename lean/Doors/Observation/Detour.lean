import Doors.Construction.CantorHistory
import Doors.Arithmetic.Coarse
import Doors.Observation.Diagnostic

namespace Doors.Cantor
open Arithmetic Arithmetic.Exceptions

private theorem bit_at {u : ℤ} {s : List Grid} (hr : Ready u s)
    {bs : List Bool} {j : ℕ} (hj : j < bs.length) :
    let k := ((0,0) :: s).length + 4*j
    let rs := ((0,0) :: s) ++ remaining u bs
    rs[k]? = some (u + 2*j,height bs[j]) ∧
    minimumDisk (rs.take (k+1)) = rect (u+2*j) false := by
  dsimp only
  induction bs generalizing u s j with
  | nil => simp at hj
  | cons b bs ih =>
    rw [remaining_cons]
    cases j with
    | zero =>
      simp only [Nat.cast_zero,mul_zero,add_zero,List.getElem_cons_zero]
      constructor
      · rw [List.getElem?_append_right (le_refl _),Nat.sub_self]
        rfl
      · rw [List.take_length_add_append,List.take_append_of_le_length (show 1 ≤ (block u b).length by change 1 ≤ 4; decide)]
        simpa using frontier_disk hr b false 0 (by decide)
    | succ j =>
      rw [← List.append_assoc,List.cons_append]
      have e : ((0,0)::s).length + 4*(j+1) = ((0,0)::(s ++ block u b)).length + 4*j := by
        rw [List.length_cons,List.length_cons,List.length_append,
          show (block u b).length = 4 by rfl]
        omega
      rw [e, List.getElem_cons_succ, show u+2*((j+1:ℕ):ℤ) = u+2+2*j by omega]
      exact ih (ready_append hr b) (by simpa using hj)

/-- The inputs to the four-precision experiment are actual arrivals and
minimum reports in the physical entrance frame. Detour j is zero-based. -/
theorem detour_input (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    let t := j+2
    (walk bs)[12+4*j]? = some (2*(t:ℤ),height bs[j]) ∧
    minimumDisk ((walk bs).take (13+4*j)) = eligibleDisk (t,1,m t) := by
  have h := bit_at ready_opening hj
  rw [walk_eq]
  simp only [List.length_cons,opening_length,List.cons_append] at h
  dsimp only
  rw [show 13+4*j = 11+1+4*j+1 by omega]
  refine ⟨h.1.trans ?_,h.2.trans ?_⟩
  · rw [show (4:ℤ)+2*j = 2*((j+2:ℕ):ℤ) by omega]
  · ext <;> simp [rect, eligibleDisk,m] <;> ring

/-- Four ordered attempts for the supplied arrival. No gate or disk support
information is used after the conversion of the three disk parameters. -/
def checksAt (q m : ℕ) (cx cy : ℤ) (p : Grid) : Option (List Bool) :=
  let test := verifyAt q m cx cy
  [(2*p.1-1,2*p.2-1),(2*p.1-1,2*p.2+1),
   (2*p.1+1,2*p.2-1),(2*p.1+1,2*p.2+1)].mapM fun (x,y) => test x y

theorem detour_checks (t q : ℕ) (b : Bool) :
    checksAt q (m t) t 1 (2*(t:ℤ),height b) = detourFlags t q b := by
  cases b <;> simp only [checksAt,detourFlags,height,Bool.false_eq_true,↓reduceIte]
  all_goals
    rw [show 2*(2*(t:ℤ)) = 4*t by ring]
    rfl

end Doors.Cantor
