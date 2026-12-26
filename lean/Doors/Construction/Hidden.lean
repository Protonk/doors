import Doors.Construction.Frame

namespace Doors.Flag

variable {s l r : List Grid} {j n k : ℕ}

theorem Frame.band_left (f : Frame j n k l r) : Band k l := by
  intro p hp
  have h := f.box p hp
  unfold inside at h
  unfold low
  split <;> omega

theorem Band.y (hs : Band k s) (ne : s ≠ []) :
    (low k : ℝ) ≤ (minimumDisk s).y ∧ (minimumDisk s).y ≤ 7 := by
  apply (minimumDisk_spec s ne).bounds_y ne
  intro p hp
  exact_mod_cast hs p hp

private theorem forward_cost (v : ℝ) (hv : -4 ≤ v) (hv' : v ≤ 7) (b : Bool) :
    (|(height b:ℝ)-v|+1/2)^2 - (|1-v|+1/2)^2 ≤ 14 := by
  cases b <;> norm_num [height] <;> simp only [abs_eq_max_neg] <;>
    simp only [max_def] <;> split_ifs <;> linarith

private theorem reverse_cost (v a : ℝ) (hv : a ≤ v) (_hv' : v ≤ 7) (ha : a ≤ -2) (b : Bool) :
    (|(height b:ℝ)-v|+1/2)^2 - (|-1-v|+1/2)^2 ≤ 6-6*a := by
  cases b <;> norm_num [height] <;> simp only [abs_eq_max_neg] <;>
    simp only [max_def] <;> split_ifs <;> linarith

/-- No nesting assumption. From each common obligation, add any
subcollection of the two rooms, anywhere in the list. -/
theorem insert_hidden {d : Disk} {l m r : List Grid} (hd : IsMinimumDisk d (l ++ r))
    (hm : Covers d m) : minimumDisk (l ++ m ++ r) = d := by
  apply minimumDisk_eq
  constructor
  · intro p hp
    rcases List.mem_append.mp hp with h|h
    · rcases List.mem_append.mp h with a|a
      · exact hd.1 p (List.mem_append_left _ a)
      · exact hm p a
    · exact hd.1 p (List.mem_append_right _ h)
  · intro e he
    apply hd.2
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact he p (List.mem_append_left _ (List.mem_append_left _ h))
    · exact he p (List.mem_append_right _ h)

theorem after_join_strict {h : ℤ} (hh : 14 ≤ h) (band : Band k s)
    (left : (-1,1) ∈ s) (right : (h,1) ∈ s) (b : Bool) :
    ∀ p ∈ patch h b, far (minimumDisk s).x (minimumDisk s).y p < (minimumDisk s).r2 := by
  have ne := List.ne_nil_of_mem left
  have hv := band.y ne
  have low' : (-4:ℝ) ≤ low k := by unfold low; split <;> norm_num
  have hv' := forward_cost _ (low'.trans hv.1) hv.2 b
  have bound (x : ℤ) (hx : x = h-2 ∨ x = h-1) :
      far (minimumDisk s).x (minimumDisk s).y (x,height b) < (minimumDisk s).r2 := by
    apply (minimumDisk_spec s ne).1.interpolate_strict left right (by omega) (by omega) (by omega)
    push_cast
    apply hv'.trans
    have h14 : (14:ℝ) ≤ h := by exact_mod_cast hh
    rcases hx with rfl|rfl <;> push_cast <;> linarith
  intro p hp
  simp [patch] at hp
  rcases hp with rfl | rfl
  · exact bound _ (.inl rfl)
  · exact bound _ (.inr rfl)


theorem reverse_hidden_strict (ok : k = 0 ∨ 2 ≤ n) (idx : j < n) (band : Band k s)
    (left : (2,-1) ∈ s) (right : (endColumn n,-1) ∈ s) (b : Bool) :
    ∀ p ∈ patch (column j) b, far (minimumDisk s).x (minimumDisk s).y p < (minimumDisk s).r2 := by
  have ne := List.ne_nil_of_mem left
  have hv := band.y ne
  have ha : (low k:ℝ) ≤ -2 := by unfold low; split <;> norm_num
  have cost := reverse_cost _ _ hv.1 hv.2 ha b
  have bound (x : ℤ) (hx : x = column j-2 ∨ x = column j-1) :
      far (minimumDisk s).x (minimumDisk s).y (x,height b) < (minimumDisk s).r2 := by
    unfold column at hx
    have u : 4 ≤ x := by omega
    have v : x ≤ endColumn n - 2 := by unfold endColumn; omega
    apply (minimumDisk_spec s ne).1.interpolate_strict left right (by omega) (by omega) (by omega)
    push_cast
    apply cost.trans
    have h : 6-6*low k ≤ 2*(endColumn n-4) := by
      unfold low endColumn
      split <;> omega
    have w : 6-6*low k ≤ (x-2)*(endColumn n-x) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]
    have castBound := (Int.cast_le (R := ℝ)).mpr w
    push_cast at castBound
    exact castBound
  intro p hp
  simp [patch] at hp
  rcases hp with rfl | rfl
  · exact bound _ (.inl rfl)
  · exact bound _ (.inr rfl)

theorem after_join {h : ℤ} (hh : 14 ≤ h) (band : Band k s)
    (left : (-1,1) ∈ s) (right : (h,1) ∈ s) (b : Bool) :
    Covers (minimumDisk s) (patch h b) := by
  exact fun p hp => (after_join_strict hh band left right b p hp).le

theorem reverse_hidden (ok : k = 0 ∨ 2 ≤ n) (idx : j < n) (band : Band k s)
    (left : (2,-1) ∈ s) (right : (endColumn n,-1) ∈ s) (b : Bool) :
    Covers (minimumDisk s) (patch (column j) b) := by
  exact fun p hp => (reverse_hidden_strict ok idx band left right b p hp).le

end Doors.Flag
