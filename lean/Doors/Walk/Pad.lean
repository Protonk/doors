import Doors.Walk.FlagLegal

/-!
Padding never needs a length bound for legality. The bounds in the
recovery argument concern the disk geometry and attainable rate.
-/

namespace Doors

def padTurn (i : ℕ) : Turn := if i = 0 ∨ 2 ≤ i % 4 then .L else .R

def padWord (i : ℕ) : ℕ → List Turn
  | 0 => []
  | k+1 => padTurn i :: padWord (i+1) k

private def padPrev : ℕ → Grid
  | 0 => (1,-2)
  | i+1 => padGate i

private theorem padStep (i : ℕ) :
    step (padPrev i) (padGate i) (padTurn i) = padGate (i+1) := by
  cases i with
  | zero => rfl
  | succ n =>
    simp only [padPrev,padGate,padTurn,Nat.succ_ne_zero,false_or]
    split_ifs <;> simp only [step, Prod.mk.injEq] <;> omega

private theorem trace_pad (i k : ℕ) :
    trace (padPrev i) (padGate i) (padWord i k) =
      (List.range' i k).map padGate ++ [padGate (i+k)] := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [padWord, trace, padStep, List.range'_succ, List.map_cons, List.cons_append]
    have hh := ih (i+1)
    rw [show i+1+k = i+k.succ by omega] at hh
    exact congrArg (List.cons (padGate i)) hh

theorem trace_flagPadded {bs : List Bool} (h : bs ≠ []) (k : ℕ) :
    trace (0,-1) (0,0) (flagWord bs ++ padWord 0 k) =
      flagPadded bs k ++ [padGate k] := by
  rw [trace_flagWord_append h, flagPadded, flagPad, List.range_eq_range', List.append_assoc]
  have hh := trace_pad 0 k
  rw [Nat.zero_add] at hh
  exact congrArg (List.append (flagWalk bs)) hh

theorem padGate_injective : Function.Injective padGate := by
  intro i j h
  simp only [padGate, Prod.mk.injEq] at h
  split_ifs at h <;> omega

theorem flagPadded_legal {bs : List Bool} (h : bs ≠ []) (k : ℕ) :
    Legal (flagPadded bs k) (padGate k) := by
  refine ⟨List.ne_nil_of_length_pos (by rw [flagPadded_length h]; omega),
          ?_, flagWord bs ++ padWord 0 k, trace_flagPadded h k⟩
  have e : flagPad k ++ [padGate k] = flagPad (k+1) := by
    simp only [flagPad, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  rw [flagPadded,List.append_assoc,e,← List.cons_append,List.nodup_append]
  refine ⟨flagWalk_nodup h,List.nodup_range.map padGate_injective,?_⟩
  rintro r hr _ hx rfl
  have bounds := flagPad_mem_bounds hx
  rcases List.mem_cons.mp hr with rfl|he
  · dsimp only at bounds
    omega
  · have := flagWalk_mem_bounds he
    omega

end Doors
