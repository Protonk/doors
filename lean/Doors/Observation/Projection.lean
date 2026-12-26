import Doors.Construction.Write

namespace Doors.Certificate

open Doors.Flag

/-- The radius alone carries a public address at a write. It need not
be unique elsewhere, since those arrivals are independent of the word. -/
def select (g : ℕ → Bool) : Policy := fun m =>
  if g ((Nat.sqrt (m-12)-7)/4) then .strict else .wide

theorem selected (g : ℕ → Bool) (j : ℕ) : passes (select g) j = g j := by
  have he : (Nat.sqrt (radius j - 12)-7)/4 = j := by
    rw [radius,Nat.add_sub_cancel,Nat.sqrt_add_eq' _ (by omega)]
    unfold u
    omega
  unfold passes select
  rw [he]
  cases g j <;> rfl

private theorem second {j n k : ℕ} {l r : List Grid} (f : Policy)
    (fr : Frame j n k l r) (b : Bool) :
    (history f (l ++ patch (column j) b ++ r))[l.length+1]? =
      some (some (b && passes f j)) := by
  rw [at_visit,fr.during b _ (by omega) (by omega),List.append_assoc,
    List.getElem?_append_right (by omega), show l.length+1-l.length=1 by omega]
  exact congrArg some (write f j b)

theorem sample (f : Policy) (bs : List Bool) (k j : ℕ) (hj : j < bs.length) :
    (history f (flagPadded bs k))[41+28*j]? = some (some (bs[j] && passes f j)) := by
  obtain ⟨l,r,fr,w⟩ := isolate (bs.take j) (bs.drop (j+1)) k
  have eq := second f fr bs[j]
  rw [← w,← List.drop_eq_getElem_cons hj,List.take_append_drop,fr.len,
      List.length_take,min_eq_left hj.le,show 40+28*j+1=41+28*j by omega] at eq
  exact eq

theorem elsewhere (f : Policy) {bs cs : List Bool} (len : bs.length = cs.length) (k i : ℕ)
    (off : ∀ j < bs.length, i ≠ 41+28*j) :
    (history f (flagPadded bs k))[i]? = (history f (flagPadded cs k))[i]? := by
  refine via_replacements (fun w => (history f (flagPadded w k))[i]?) bs.length
    ?_ bs cs rfl len.symm
  intro a b c t e
  obtain ⟨l,r,fr,w⟩ := isolate a t k
  have h : i ≠ l.length+1 := by
    have := off a.length (by omega)
    rw [fr.len]
    omega
  rw [w,w]
  by_cases h0 : i = l.length
  · have first (v : Bool) :
        (history f (l ++ patch (column a.length) v ++ r))[l.length]? = some (some false) := by
      have ho := start (a ++ v :: t) k
      rw [w] at ho
      obtain ⟨bit,hb,hg,_⟩ := guaranteed f ho l.length (by simp [patch])
      rw [fr.first] at hg
      cases bit
      · exact hb
      · exact absurd (hg rfl) (by decide)
    rw [h0,first,first]
  rw [at_visit,at_visit,fr.forward b c]
  by_cases h1 : i < l.length
  · rw [List.append_assoc,List.append_assoc,List.getElem?_append_left h1,List.getElem?_append_left h1]
  simp only [List.getElem?_append_right (show (l ++ patch (column a.length) b).length ≤ i by
      simp [patch]; omega), List.getElem?_append_right (show (l ++ patch (column a.length) c).length ≤ i by
      simp [patch]; omega),List.length_append,show (patch (column a.length) b).length=2 by rfl,
      show (patch (column a.length) c).length=2 by rfl]

theorem projection (f : Policy) {bs cs : List Bool} (len : bs.length = cs.length) (k : ℕ) :
    history f (flagPadded bs k) = history f (flagPadded cs k) ↔
      ∀ j < bs.length, passes f j = true → bs[j]? = cs[j]? := by
  constructor
  · intro h j hj hv
    have hj' := hj.trans_eq len
    have a := sample f bs k j hj
    rw [h,sample f cs k j hj'] at a
    simpa [hj,hj',hv] using a.symm
  intro h
  apply List.ext_getElem?
  intro i
  by_cases off : ∀ j < bs.length, i ≠ 41+28*j
  · exact elsewhere f len k i off
  push Not at off
  obtain ⟨j,hj,rfl⟩ := off
  have hj' := hj.trans_eq len
  rw [sample f bs k j hj, sample f cs k j hj']
  cases hv : passes f j
  · simp
  · simpa [hj,hj'] using h j hj hv

end Doors.Certificate
