import Doors.Observation.Labels
import Doors.Results.Recovery

namespace Doors.Review
noncomputable section
open scoped Classical
open Rational

abbrev Reading := Disk × Multiset ℝ

/-- No arithmetic flags, supplier numbers or corner labels. -/
def radii (s : List Grid) : List Reading :=
  List.zipWith (fun p d => (d,(ordered d p : Multiset ℝ))) s (diskHistory s)

def contact (x : Reading) : Bool :=
  let d := x.1
  decide ((∃ a b : ℤ, ∃ m : ℕ, 0 < m ∧ d.x = a ∧ d.y = b ∧ d.r2 = (m:ℝ)+1/2)
    ∧ d.r2 ∈ x.2)

private theorem test (p : Grid) (d : Disk) (hc : far d.x d.y p ≤ d.r2) :
    contact (d, (ordered d p : Multiset ℝ)) = eligibleRim d p := by
  have on : d.r2 ∈ ordered d p ↔ Rim d p := by
    rw [ordered,List.mem_map]
    constructor
    · rintro ⟨a,ha,h⟩
      have le := far_upper ((corner_iff _ _).mpr ⟨a,ha,rfl⟩).inRoom d.center
      exact le_antisymm hc (h ▸ le)
    · intro h
      obtain ⟨z,hz,e⟩ := far_attained p d.center
      obtain ⟨a,ha,rfl⟩ := (corner_iff _ _).mp hz
      exact ⟨a,ha,e.trans h⟩
  apply Bool.eq_iff_iff.mpr
  simp [contact,eligibleRim_iff,on]

theorem contacts (s : List Grid) :
    (radii s).map contact = geometricFlags s := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map,geometric_at,radii,List.getElem?_zipWith]
  by_cases hi : i < s.length
  · have h : s[i] ∈ s.take (i+1) := List.mem_of_getElem?
      ((List.getElem?_take_of_lt (Nat.lt_succ_self i)).trans (List.getElem?_eq_getElem hi))
    have le := (minimumDisk_spec _ (List.ne_nil_of_mem h)).1 _ h
    simp [hi,diskHistory,test _ _ le]
  simp [List.getElem?_eq_none (le_of_not_gt hi)]

/-- Project the previous record to just the distances and disks. -/
theorem strip_flags {s : List Grid} {ds : List Report}
    (h : ds.map Report.disk = diskHistory s) :
    (record s ds).map (fun t => (t.1,t.2.1)) = radii s := by
  rw [radii,← h]
  clear h
  induction s generalizing ds with
  | nil => rfl
  | cons p s ih =>
    cases ds with
    | nil => rfl
    | cons d ds => exact congrArg (List.cons _) (ih (ds:=ds))
end
end Doors.Review

open Doors.Review in
theorem Doors.Results.recovery_unlabelled {bs : List Bool} (h : bs ≠ []) :
    decodeFlags ((radii (flagWalk bs)).map contact) = bs :=
  decode_of_geometric h (contacts _)
