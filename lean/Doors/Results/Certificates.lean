import Doors.Observation.Projection
import Doors.Construction.Exceptions
import Doors.Results.Capacity

namespace Doors.Results

open Certificate

variable {bs cs : List Bool}

/-- A fixed policy erases whole coordinates. This describes equality
of complete transcripts, including all intervening arrivals. -/
theorem certificate_projection (f : Policy) (len : bs.length = cs.length) :
    history f (flagWalk bs) = history f (flagWalk cs) ↔
      ∀ j < bs.length, passes f j = true → bs[j]? = cs[j]? := by
  simpa [flagPadded,flagPad] using projection f len 0

/-- Every set of coordinates can be selected in advance, uniformly in n.
The policy has access only to the integer part of the public squared radius. -/
theorem certificate_select (g : ℕ → Bool) (len : bs.length = cs.length) :
    history (select g) (flagWalk bs) = history (select g) (flagWalk cs) ↔
      ∀ j < bs.length, g j = true → bs[j]? = cs[j]? := by
  simp only [certificate_projection _ len, selected]

theorem certificate_wide (len : bs.length = cs.length) :
    history (fixed .wide) (flagWalk bs) = history (fixed .wide) (flagWalk cs) := by
  simp [certificate_projection _ len,passes,fixed]

/-- Only this simplification of the closed projection uses number theory. -/
theorem certificate_closed (bound : BeukersBound) (len : bs.length = cs.length) :
    history (fixed .closed) (flagWalk bs) = history (fixed .closed) (flagWalk cs) ↔
      ∀ j < bs.length, 0 < j → bs[j]? = cs[j]? := by
  simp [certificate_projection _ len,passes,fixed,visible_iff bound]

/-- Count complete histories and the messages compatible with each.
The public input length n is fixed. -/
theorem certificate_counts (f : Policy) (n : ℕ) :
    let k := Fintype.card {j : Fin n // passes f j = true}
    let send := fun b : Fin n → Bool => history f (flagWalk (List.ofFn b))
    (Set.range send).ncard = 2^k ∧ ∀ b, {c | send c = send b}.ncard = 2^(n-k) := by
  intro k send
  let P := fun i : Fin n => passes f i = true
  have h (a b : Fin n → Bool) :
      send a = send b ↔ ∀ i, P i → a i = b i := by
    rw [show send a = send b ↔ _ from certificate_projection f
      (show (List.ofFn a).length = (List.ofFn b).length by simp)]
    simp only [List.length_ofFn,List.getElem?_ofFn]
    constructor
    · intro eq i hi
      simpa [i.isLt] using eq i i.isLt hi
    · intro eq j hj hv
      simpa [hj] using eq ⟨j,hj⟩ hv
  constructor
  · let extend := fun (a : {i // P i} → Bool) (i : Fin n) =>
      if hi : P i then a ⟨i,hi⟩ else false
    have inj : Function.Injective (send ∘ extend) := by
      intro a b hab
      funext i
      simpa [extend,i.property] using (h _ _).mp hab i i.property
    have eq : Set.range send = Set.range (send ∘ extend) := by
      ext y
      constructor
      · rintro ⟨b,rfl⟩
        refine ⟨fun i => b i, (h _ _).mpr ?_⟩
        intro i hi
        simp [extend,hi]
      · rintro ⟨a,rfl⟩
        exact ⟨extend a,rfl⟩
    rw [eq,Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_fun,
        Fintype.card_bool]
  · intro b
    let extend := fun (a : {i // ¬ P i} → Bool) (i : Fin n) =>
      if hi : P i then b i else a ⟨i,hi⟩
    have inj : Function.Injective extend := by
      intro a c he
      funext i
      simpa [extend,i.property] using congrFun he i
    have eq : {c | send c = send b} = Set.range extend := by
      ext c
      constructor
      · intro hc
        refine ⟨fun i => c i,?_⟩
        funext i
        by_cases hi : P i
        · simp [extend,hi,(h c b).mp hc i hi]
        · simp [extend,hi]
      · rintro ⟨a,rfl⟩
        apply (h _ _).mpr
        intro i hi
        simp [extend,hi]
    rw [eq,Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_fun,
        Fintype.card_bool,Fintype.card_subtype_compl P,Fintype.card_fin]

end Doors.Results
