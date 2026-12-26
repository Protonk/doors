import Doors.Construction.Common
import Doors.Results.Capacity
import Doors.Observation.Reader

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

/-- Family membership and length are public. No private observation is
needed to judge a proposed history, even though the true history alone
cannot identify the message. Equality here is mathematical. -/
theorem disk_review (n : ℕ) (hn : 0 < n) (back : Bool) :
    let expected := fun b : Fin n → Bool => diskHistory (view back (flagWalk (List.ofFn b)))
    Review.Reviews (fun _ : Fin n → Bool => ()) (fun b ds => ds = expected b) ∧
      ¬ Review.Recovers expected := by
  classical
  intro expected
  have eq (b c : Fin n → Bool) : expected b = expected c := by
    cases back
    · exact recovery_forward (by simp)
    · exact recovery_reverse (by simp)
  let z : Fin n → Bool := fun _ => false
  constructor
  · refine ⟨fun _ ds => decide (ds = expected z), ?_⟩
    intro b ds
    rw [decide_eq_true_eq,eq z b]
  · rintro ⟨decode,h⟩
    let o : Fin n → Bool := fun _ => true
    have same : z = o := (h z).symm.trans ((congrArg decode (eq z o)).trans (h o))
    exact Bool.false_ne_true (congrFun same ⟨0,hn⟩)

end Doors.Results
