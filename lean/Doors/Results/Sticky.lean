import Doors.Observation.Sticky
import Doors.Results.Count

namespace Doors.Results

/-- A step at position n means the flag never fires. -/
def stepTrace (n : ℕ) (t : Fin (n+1)) : List Bool :=
  (List.range n).map fun i => decide (t.val ≤ i)

private theorem first (xs : List Bool) (i : ℕ) (h : i < xs.length) :
    true ∈ xs.take (i+1) ↔ xs.idxOf true ≤ i := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases x
    · cases i with
      | zero => simp
      | succ i => simpa using ih i (by simpa using h)
    · simp

theorem sticky_step (xs : List Bool) :
    stickyHistory xs = stepTrace xs.length
      ⟨xs.idxOf true,Nat.lt_succ_of_le List.idxOf_le_length⟩ := by
  unfold stickyHistory stepTrace
  apply List.map_congr_left
  intro i h
  rw [Bool.eq_iff_iff, List.contains_iff_mem, decide_eq_true_eq]
  exact first xs i (List.mem_range.mp h)

private theorem step_at {n : ℕ} (t : Fin (n+1)) (i : ℕ) (hi : i < n) :
    (stepTrace n t)[i]? = some (decide (t.val ≤ i)) := by
  simp [stepTrace, hi]

private theorem steps_distinct (n : ℕ) : Function.Injective (stepTrace n) := by
  intro a b e
  have same (i : ℕ) (hi : i < n) : a.val ≤ i ↔ b.val ≤ i := by
    have h := step_at a i hi
    rw [e, step_at b i hi] at h
    simpa using h.symm
  exact Fin.ext (by
    by_contra ne
    rcases lt_or_gt_of_ne ne with hab|hab
    · have := same a (by omega)
      omega
    · have := same b (by omega)
      omega)

private theorem steps_fixed (n : ℕ) (t : Fin (n+1)) :
    stickyHistory (stepTrace n t) = stepTrace n t := by
  have len : (stepTrace n t).length = n := by simp [stepTrace]
  rw [stickyHistory,len]
  conv_rhs => unfold stepTrace
  apply List.map_congr_left
  intro i hi
  replace hi := List.mem_range.mp hi
  rw [Bool.eq_iff_iff, List.contains_iff_mem, decide_eq_true_eq, List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j,hj,h⟩
    simp [stepTrace] at h
    omega
  · intro h
    refine ⟨i,by omega,?_⟩
    simp [stepTrace,h]

/-- Exactly n+1 possible transcripts when a sticky flag is read at all n
arrivals. This allows arbitrary input bits, independent of the walk family. -/
theorem sticky_count (n : ℕ) :
    {ys | ∃ xs : List Bool, xs.length = n ∧ stickyHistory xs = ys}.ncard = n+1 := by
  have e : {ys | ∃ xs : List Bool, xs.length = n ∧ stickyHistory xs = ys} =
      Set.range (stepTrace n) := by
    ext ys
    constructor
    · rintro ⟨xs,rfl,rfl⟩
      exact ⟨_,(sticky_step xs).symm⟩
    · rintro ⟨t,rfl⟩
      exact ⟨_,by simp [stepTrace],steps_fixed n t⟩
  rw [e, Set.ncard_range_of_injective (steps_distinct n), Nat.card_fin]

end Doors.Results
