import Doors.Construction.Forward
import Doors.Construction.Hidden

namespace Doors.Flag
noncomputable section

variable {l r : List Grid} {j n k : ℕ}

theorem Frame.envelope (f : Frame j n k l r) (b : Bool) (i : ℕ)
    (hi : l.length ≤ i) (hi' : i ≤ l.length+3) :
    ∀ p ∈ (l ++ patch (column j) b ++ r).take i, inside (column j) p := by
  have h : 14 ≤ column j := by unfold column; omega
  rw [List.append_assoc,List.take_append,List.take_of_length_le hi]
  intro p hp
  rcases List.mem_append.mp hp with hl|hr
  · exact f.box p hl
  obtain ⟨t,ht⟩ := f.join
  have hb : 0 ≤ height b ∧ height b ≤ 2 := by cases b <;> decide
  have hm : p ∈ patch (column j) b ++ [(column j-1,1)] := by
    rw [ht] at hr
    have mem : p ∈ ((patch (column j) b ++ (column j-1,1) ::
        (column j,1) :: t).take 3).take (i-l.length) := by
      rw [List.take_take,min_eq_left (by omega)]
      exact hr
    exact List.mem_of_mem_take mem
  simp only [patch,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl <;> simp only [inside] <;> omega

/-- Either variant has the diameter disk from just before the first
variable room until (and including) the rejoin at height one. -/
theorem Frame.during (f : Frame j n k l r) (b : Bool) (i : ℕ)
    (hi : l.length ≤ i) (hi' : i ≤ l.length+3) :
    minimumDisk ((l ++ patch (column j) b ++ r).take i) = focus (column j) := by
  have h : 14 ≤ column j := by unfold column; omega
  rw [List.append_assoc,List.take_append,List.take_of_length_le hi]
  apply focus_eq h (List.mem_append_left _ f.left) (List.mem_append_left _ f.top)
  have box := f.envelope b i hi hi'
  rwa [List.append_assoc,List.take_append,List.take_of_length_le hi] at box

theorem Frame.later (f : Frame j n k l r) (b : Bool) (i : ℕ)
    (hi : l.length+4 ≤ i) :
    minimumDisk ((l ++ patch (column j) b ++ r).take i) =
      minimumDisk (l ++ r.take (i-(l.length+2))) := by
  have h : 14 ≤ column j := by unfold column; omega
  have sz : (l ++ patch (column j) b).length = l.length+2 := by simp [patch]
  rw [List.take_append,List.take_of_length_le (by omega),sz]
  have left := List.mem_append_left (r.take (i-(l.length+2))) f.leftUp
  apply insert_hidden (minimumDisk_spec _ (List.ne_nil_of_mem left))
  apply after_join (k := k) h _ left
  · obtain ⟨t,ht⟩ := f.join
    apply List.mem_append_right
    rw [ht,show i-(l.length+2) = (i-(l.length+4)+1)+1 by omega]
    exact List.Mem.tail _ (List.Mem.head _)
  · intro p hp
    exact (List.mem_append.mp hp).elim (f.band_left p)
      (fun h => f.band p (List.mem_of_mem_take h))

theorem Frame.forward (f : Frame j n k l r) (b c : Bool) (i : ℕ) :
    minimumDisk ((l ++ patch (column j) b ++ r).take i) =
    minimumDisk ((l ++ patch (column j) c ++ r).take i) := by
  by_cases he : i ≤ l.length
  · rw [List.append_assoc,List.append_assoc,List.take_append_of_le_length he,
        List.take_append_of_le_length he]
  by_cases hi : i ≤ l.length + 3
  · rw [f.during b i (by omega) hi, f.during c i (by omega) hi]
  rw [f.later b i (by omega),f.later c i (by omega)]

theorem Frame.backward (f : Frame j n k l r) (ok : k = 0 ∨ 2 ≤ n) (b c : Bool) (i : ℕ) :
    minimumDisk ((l ++ patch (column j) b ++ r).reverse.take i) =
    minimumDisk ((l ++ patch (column j) c ++ r).reverse.take i) := by
  simp only [List.reverse_append]
  by_cases he : i ≤ r.reverse.length
  · rw [List.take_append_of_le_length he,List.take_append_of_le_length he]
  let t := i-r.reverse.length
  let s := r.reverse ++ l.reverse.take (t-2)
  have band : Band k s := by
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact f.band p (List.mem_reverse.mp h)
    · exact f.band_left p (List.mem_reverse.mp (List.mem_of_mem_take h))
  have left : (2,-1) ∈ s := List.mem_append_left _ (List.mem_reverse.mpr f.west)
  have right : (endColumn n,-1) ∈ s := List.mem_append_left _ (List.mem_reverse.mpr f.east)
  have common (a : Bool) : minimumDisk
      ((r.reverse ++ ((patch (column j) a).reverse ++ l.reverse)).take i) = minimumDisk s := by
    rw [List.take_append, List.take_of_length_le (by omega),List.take_append,
        show (patch (column j) a).reverse.length=2 by simp [patch], ← List.append_assoc]
    apply insert_hidden (minimumDisk_spec _ (List.ne_nil_of_mem left))
    intro p hp
    exact reverse_hidden ok f.index band left right a p
      (List.mem_reverse.mp (List.mem_of_mem_take hp))
  exact (common b).trans (common c).symm

/-- Move between equal-length lists by changing one coordinate at a time. -/
theorem via_replacements {α β : Type} (F : List α → β) (n : ℕ)
    (single : ∀ (a : List α) b c (t : List α), a.length + t.length + 1 = n →
      F (a ++ b :: t) = F (a ++ c :: t))
    (bs cs : List α) (hb : bs.length = n) (hc : cs.length = n) : F bs = F cs := by
  suffices ∀ (l s t : List α), l.length+s.length = n → s.length = t.length →
      F (l ++ s) = F (l ++ t) by simpa using this [] bs cs (by simp [hb]) (by omega)
  intro l s
  induction s generalizing l with
  | nil =>
    rintro (_|_) h he
    · rfl
    · simp at he
  | cons b s ih =>
    rintro (_|⟨c,t⟩) h he
    · simp at he
    simp only [List.length_cons] at h he
    refine (single l b c s (by omega)).trans ?_
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      ih (l ++ [c]) t (by simp; omega) (by omega)


theorem histories {bs cs : List Bool} (len : bs.length = cs.length)
    (ok : k = 0 ∨ 2 ≤ bs.length) :
    diskHistory (flagPadded bs k) = diskHistory (flagPadded cs k) ∧
    reverseDiskHistory (flagPadded bs k) = reverseDiskHistory (flagPadded cs k) := by
  let F := fun w => (diskHistory (flagPadded w k), reverseDiskHistory (flagPadded w k))
  have both : F bs = F cs := by
    refine via_replacements F bs.length ?_ bs cs rfl len.symm
    intro a b c t e
    obtain ⟨l,r,f,w⟩ := isolate a t k
    simp only [F,w,Prod.mk.injEq]
    constructor
    · exact diskHistory_eq (by simp [patch]) (fun i _ _ => f.forward b c i)
    · exact diskHistory_eq (by simp [patch]) (fun i _ _ =>
        f.backward (by omega) b c i)
  exact Prod.mk.inj both

end
end Doors.Flag
