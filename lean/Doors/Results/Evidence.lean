import Doors.Construction.Common
import Doors.Results.Capacity

namespace Doors.Results
open Basis Doors.Flag

/-- All tied irredundant sets, including the index of each corner's
supplier. Direction changes the order of arrivals, not the coordinates. -/
theorem common_evidence (n : ℕ) (hn : 0 < n) (back : Bool)
    (i : ℕ) (hi : 0 < i) (stop : i ≤ 44*n+30) :
    ∃ d : Disk, ∃ B : Set Witness, B.Nonempty ∧
      ∀ bs : List Bool, bs.length = n →
        let s := (view back (flagWalk bs)).take i
        IsMinimumDisk d s ∧ bases s = B := by
  let base := List.replicate n false
  let part := fun bs => (view back (flagWalk bs)).take i
  have nonempty (bs : List Bool) (h : bs.length = n) : part bs ≠ [] := by
    have ne : bs ≠ [] := List.ne_nil_of_length_pos (by omega)
    have len : (part bs).length = i := by
      cases back <;> simp [part,view,flagWalk_length ne,h,min_eq_left stop]
    exact List.ne_nil_of_length_pos (by omega)
  refine ⟨minimumDisk (part base), bases (part base), inhabited _ (nonempty _ (by simp [base])),?_⟩
  intro bs h
  have eq := common (bs := base) (cs := bs) (by simp [base,h]) back i
  exact ⟨eq.1.symm ▸ minimumDisk_spec _ (nonempty _ h),eq.2.symm⟩

/-- Coverage of every admissible corner, and one common set forcing
the lower bound. No choice of message enters the public witness. -/
theorem uniform_certificate (n : ℕ) (hn : 0 < n) (back : Bool)
    (i : ℕ) (hi : 0 < i) (stop : i ≤ 44*n+30) :
    ∃ d : Disk, ∃ w : Witness, Irredundant d w ∧
      ∀ bs : List Bool, bs.length = n →
        let s := (view back (flagWalk bs)).take i
        Covers d s ∧ ∀ a ∈ w, supplied s a := by
  obtain ⟨d,B,⟨w,hw⟩,h⟩ := common_evidence n hn back i hi stop
  have mem (bs : List Bool) (e : bs.length = n) :
      w ∈ bases ((view back (flagWalk bs)).take i) := (h bs e).2.symm ▸ hw
  have base := (mem (List.replicate n false) (by simp)).1
  rw [minimumDisk_eq (h _ (List.length_replicate (n := n) (a := false))).1] at base
  exact ⟨d,w,base,fun bs e => ⟨(h bs e).1.1,(mem bs e).2⟩⟩

end Doors.Results
