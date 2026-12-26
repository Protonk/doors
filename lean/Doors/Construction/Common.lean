import Doors.Construction.Active

namespace Doors.Flag
open Basis Rational
noncomputable section

variable {l r : List Grid} {j n k : ℕ}

private theorem unchanged {a b : List Grid} {i m : ℕ} {p : Grid}
    (len : a.length = b.length) (atP : ((l ++ a ++ r).take i)[m]? = some p)
    (out : p ∉ a) : ((l ++ b ++ r).take i)[m]? = some p := by
  have mi : m < i := by
    obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp atP
    exact lt_of_lt_of_le h (List.length_take_le _ _)
  rw [List.getElem?_take_of_lt mi] at atP ⊢
  by_cases left : m < l.length
  · rw [List.append_assoc,List.getElem?_append_left left] at atP ⊢
    exact atP
  by_cases mid : m < l.length + a.length
  · rw [List.getElem?_append_left (by simpa using mid),List.getElem?_append_right (by omega)] at atP
    exact absurd (List.mem_of_getElem? atP) out
  rw [List.getElem?_append_right (by simp; omega),List.length_append,len] at atP
  rwa [List.getElem?_append_right (by simp; omega),List.length_append]

private theorem transfer {a b : List Grid} {i : ℕ}
    (len : a.length = b.length)
    (eq : minimumDisk ((l ++ a ++ r).take i) = minimumDisk ((l ++ b ++ r).take i))
    (out : ∀ w ∈ bases ((l ++ a ++ r).take i), ∀ z ∈ w,
      ∀ p ∈ a, Corner p (point z.2) → False) :
    bases ((l ++ a ++ r).take i) ⊆ bases ((l ++ b ++ r).take i) := by
  intro w hw
  refine ⟨eq ▸ hw.1,?_⟩
  intro z hz
  obtain ⟨p,hp,hc⟩ := hw.2 z hz
  exact ⟨p,unchanged len hp (fun h => out w hw z hz p h hc),hc⟩

private theorem Frame.forward_sub (f : Frame j n k l r) (b c : Bool) (i : ℕ) :
    bases ((l ++ patch (column j) b ++ r).take i) ⊆
      bases ((l ++ patch (column j) c ++ r).take i) := by
  by_cases early : i ≤ l.length
  · simp only [List.append_assoc,List.take_append_of_le_length early,Set.Subset.rfl]
  apply transfer (by simp [patch]) (f.forward b c i)
  intro w hw z hz p hp hc
  have hh : 14 ≤ column j := by unfold column; omega
  by_cases during : i ≤ l.length+3
  · have he := diameter_only hh (f.envelope b i (by omega) during)
      (f.during b i (by omega) during) hw z hz
    have X : 0 ≤ p.1 := by simp [patch] at hp; rcases hp with rfl|rfl <;> dsimp <;> omega
    have Y : p.2 ≤ 2 := by
      simp [patch] at hp
      rcases hp with rfl|rfl <;> cases b <;> simp [height]
    have x : (0:ℝ) ≤ p.1 := by exact_mod_cast X
    have y : (p.2:ℝ) ≤ 2 := by exact_mod_cast Y
    rcases he with h|h
    · rw [h] at hc
      have a := abs_le.mp hc.1.le
      dsimp at a; linarith
    · rw [h] at hc
      have a := abs_le.mp hc.2.le
      dsimp at a; linarith
  have ht := tight hw hz
  rw [f.later b i (by omega)] at ht
  have left := List.mem_append_left (r.take (i-(l.length+2))) f.leftUp
  refine (after_join_strict (k := k) hh ?_ left ?_ b p hp).not_ge (ht.ge.trans (far_upper hc.inRoom _))
  · intro q hq
    exact (List.mem_append.mp hq).elim (f.band_left q)
      (fun h => f.band q (List.mem_of_mem_take h))
  · obtain ⟨t,he⟩ := f.join
    apply List.mem_append_right
    rw [he,show i-(l.length+2) = (i-(l.length+4)+1)+1 by omega]
    exact List.Mem.tail _ (List.Mem.head _)

private theorem Frame.backward_sub (f : Frame j n k l r) (ok : k = 0 ∨ 2 ≤ n)
    (b c : Bool) (i : ℕ) :
    bases ((l ++ patch (column j) b ++ r).reverse.take i) ⊆
      bases ((l ++ patch (column j) c ++ r).reverse.take i) := by
  have eq := f.backward ok b c i
  simp only [List.reverse_append, ← List.append_assoc] at eq ⊢
  by_cases early : i ≤ r.reverse.length
  · simp only [List.append_assoc,List.take_append_of_le_length early,Set.Subset.rfl]
  apply transfer (by simp [patch]) eq
  intro w hw z hz p hp hc
  let s := (r.reverse ++ (patch (column j) b).reverse ++ l.reverse).take i
  have band : Band k s := by
    intro a ha
    rcases List.mem_append.mp (List.mem_of_mem_take ha) with h|h
    · rcases List.mem_append.mp h with h|h
      · exact f.band _ (List.mem_reverse.mp h)
      · have ht := List.mem_reverse.mp h
        simp [patch] at ht
        rcases ht with rfl|rfl <;> cases b <;> simp [low,height] <;> split <;> norm_num
    · exact f.band_left _ (List.mem_reverse.mp h)
  have incl : ∀ q ∈ r, q ∈ s := by
    intro q hq
    simp only [s,List.append_assoc,List.take_append,List.take_of_length_le (le_of_not_ge early)]
    exact List.mem_append_left _ (List.mem_reverse.mpr hq)
  have bound := reverse_hidden_strict ok f.index band (incl _ f.west) (incl _ f.east)
    b p (List.mem_reverse.mp hp)
  have h := far_upper hc.inRoom (minimumDisk s).center
  exact bound.not_ge ((tight hw hz).ge.trans h)

/-- Prefix indices always run from the observer's end. Both readings
use the original physical coordinate system. -/
def view (back : Bool) (s : List Grid) := if back then s.reverse else s

theorem common {bs cs : List Bool} (len : bs.length = cs.length)
    (back : Bool) (i : ℕ) :
    let a := (view back (flagWalk bs)).take i
    let b := (view back (flagWalk cs)).take i
    minimumDisk a = minimumDisk b ∧ bases a = bases b := by
  let F := fun w =>
    let s := (view back (flagPadded w 0)).take i
    (minimumDisk s,bases s)
  have eq : F bs = F cs := by
    refine via_replacements F bs.length ?_ bs cs rfl len.symm
    intro a b c t _
    obtain ⟨l,r,f,w⟩ := isolate a t 0
    cases back
    · simp only [F,w,view,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq]
      exact ⟨f.forward b c i,Set.Subset.antisymm (f.forward_sub b c i) (f.forward_sub c b i)⟩
    · simp only [F,w,view,↓reduceIte,Prod.mk.injEq]
      exact ⟨f.backward (.inl rfl) b c i,Set.Subset.antisymm
        (f.backward_sub (.inl rfl) b c i) (f.backward_sub (.inl rfl) c b i)⟩
  simpa [F,flagPadded,flagPad] using eq

end
end Doors.Flag
