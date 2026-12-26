import Doors.Construction.CantorBlocks
import Doors.Geometry.Disk

/-! The two diameter disks needed at detours, and a separate slack argument
for all times after rejoining. -/

namespace Doors.Cantor
noncomputable section

private lemma span_sq (a b u : ℝ) :
    (|a - b| + 1) ^ 2 ≤ 2 * ((|a - u| + 1/2)^2 + (|b - u| + 1/2)^2) := by
  have h : |a - b| ≤ |a - u| + |b - u| := by
    rw [abs_sub_comm b u]
    exact abs_sub_le a u b
  have h₁ : (|a - b| + 1)^2 ≤ (|a - u| + |b - u| + 1)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  nlinarith [sq_nonneg (|a - u| - |b - u|)]

def rect (h : ℤ) (omitUpper : Bool) : Disk :=
  if omitUpper then ⟨h/2, 3/2, (((h:ℝ)+1)^2 + 4)/4⟩
  else ⟨h/2, 1, (((h:ℝ)+1)^2 + 9)/4⟩

/-- The diameter certificate needs only a horizontal and vertical span. -/
theorem rect_min {s : List Grid} {h l r : ℤ} {b : Bool}
    (hh : 4 ≤ h) (hl : (0,l) ∈ s) (hr : (h,r) ∈ s)
    (span : |(l:ℝ)-r|+1 = if b then 2 else 3) (hc : Covers (rect h b) s) :
    IsMinimumDisk (rect h b) s := by
  refine ⟨hc, ?_⟩
  intro d hd
  have x := span_sq 0 h d.x
  have y := span_sq l r d.y
  have lft := hd _ hl
  have rgt := hd _ hr
  norm_num [far] at lft rgt x
  rw [abs_of_nonneg (show 0 ≤ (h:ℝ) by exact_mod_cast (by omega : 0 ≤ h))] at x
  rw [span] at y
  cases b <;> simp [rect] at y ⊢ <;> linarith

/-- At either edge y belongs to [0,2], or [1,2] in the smaller disk.
Interior columns have enough slack for all the rows [0,3]. -/
def allowed (h : ℤ) (b : Bool) (p : Grid) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ h ∧ 0 ≤ p.2 ∧ p.2 ≤ 3 ∧
    (p.1 = 0 ∨ p.1 = h → (if b then 1 else 0) ≤ p.2 ∧ p.2 ≤ 2)

private theorem axis {x u a : ℝ} (l : -a ≤ x-u) (r : x-u ≤ a) :
    (|x-u| + 1/2)^2 ≤ (a+1/2)^2 :=
  pow_le_pow_left₀ (by positivity) (by linarith [abs_le.mpr ⟨l,r⟩]) _

theorem rect_covers {h : ℤ} {s : List Grid} {b : Bool} (hh : 4 ≤ h)
    (ha : ∀ p ∈ s, allowed h b p) : Covers (rect h b) s := by
  rintro ⟨x,y⟩ hp
  obtain ⟨h₁,h₂,h₃,h₄,bound⟩ := ha _ hp
  dsimp only at h₁ h₂ h₃ h₄ bound
  have hh' : (4:ℝ) ≤ h := by exact_mod_cast hh
  have lo : (0:ℝ) ≤ x := by exact_mod_cast h₁
  have hi : (x:ℝ) ≤ h := by exact_mod_cast h₂
  have low : (0:ℝ) ≤ y := by exact_mod_cast h₃
  have high : (y:ℝ) ≤ 3 := by exact_mod_cast h₄
  by_cases edge : x = 0 ∨ x = h
  · obtain ⟨a,z⟩ := bound edge
    have htop : (y:ℝ) ≤ 2 := by exact_mod_cast z
    have xx := axis (x:=x) (u:=h/2) (a:=h/2) (by linarith) (by linarith)
    cases b
    · have yy := axis (x:=y) (u:=1) (a:=1) (by linarith) (by linarith)
      simp only [far, rect, Bool.false_eq_true, if_false]
      linarith
    · have hbot : (1:ℝ) ≤ y := by exact_mod_cast (show (1:ℤ) ≤ y from a)
      have yy := axis (x:=y) (u:=3/2) (a:=1/2) (by linarith) (by linarith)
      simp only [far, rect, if_true]
      linarith
  · have left : (1:ℝ) ≤ x := by exact_mod_cast (show (1:ℤ) ≤ x by omega)
    have right : (x:ℝ) + 1 ≤ h := by exact_mod_cast (show x + 1 ≤ h by omega)
    have xx := axis (x:=x) (u:=h/2) (a:=h/2-1) (by linarith) (by linarith)
    cases b
    · have yy := axis (x:=y) (u:=1) (a:=2) (by linarith) (by linarith)
      simp only [far, rect, Bool.false_eq_true, if_false]
      linarith
    · have yy := axis (x:=y) (u:=3/2) (a:=3/2) (by linarith) (by linarith)
      simp only [far, rect, if_true]
      linarith


private lemma displacement (a : ℤ) (v : ℝ) (ha : a = 0 ∨ a = 2)
    (hv : 0 ≤ v ∧ v ≤ 3) :
    (|(a:ℝ)-v| + 1/2)^2 ≤ (|1-v| + 1/2)^2 + 6 := by
  have hab : |(a:ℝ)-v| ≤ 1 + |1-v| := by
    have h := abs_sub_le (a:ℝ) 1 v
    rcases ha with rfl|rfl <;> norm_num at h ⊢ <;> exact h
  have hp := pow_le_pow_left₀ (show 0 ≤ |(a:ℝ)-v|+1/2 by positivity)
    (show |(a:ℝ)-v|+1/2 ≤ 1+|1-v|+1/2 by linarith) 2
  have : |1-v| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma interpolate (u W z : ℝ) (hw : 6 ≤ W) (hz : 0 ≤ z) (hz' : z+1 ≤ W) :
    W * ((|z-u|+1/2)^2) + 6*z ≤
    (W-z) * ((|0-u|+1/2)^2) + z * ((|W-u|+1/2)^2) := by
  have hw' : 0 < W := by linarith
  have diff : 0 ≤ W-z := by linarith
  have hab : W*|z-u| ≤ (W-z)*|0-u| + z*|W-u| := by
    calc
      _ = |W*(z-u)| := by rw [abs_mul, abs_of_pos hw']
      _ = |(W-z)*(0-u)+z*(W-u)| := by ring_nf
      _ ≤ |(W-z)*(0-u)| + |z*(W-u)| := abs_add_le _ _
      _ = _ := by rw [abs_mul,abs_mul,abs_of_nonneg hz,abs_of_nonneg diff]
  have spare : 6*z ≤ W*z*(W-z) := by
    have hc := mul_le_mul_of_nonneg_left (show 1 ≤ W-z by linarith) (mul_nonneg hw'.le hz)
    nlinarith
  linarith only [hab, spare, congrArg (W * ·) (sq_abs (z-u)),
      congrArg ((W-z) * ·) (sq_abs (0-u)), congrArg (z * ·) (sq_abs (W-u))]

/-- Once we rejoin at (W,1), the old detour cells are redundant. We can
compare to a *hypothetical* square (W,a) that costs up to six extra units.
Its weight z/W discounts this cost enough for every interior column. -/
theorem bridge {d : Disk} {s : List Grid} {W z a : ℤ} (hd : Covers d s)
    (hv : 0 ≤ d.y ∧ d.y ≤ 3) (hw : 6 ≤ W) (hz : 0 ≤ z) (hz' : z+1 ≤ W)
    (ha : a = 0 ∨ a = 2) (hl : (0,a) ∈ s) (hr : (W,1) ∈ s) :
    far d.x d.y (z,a) ≤ d.r2 := by
  have lo : (0:ℝ) ≤ z := by exact_mod_cast hz
  have hi : (z:ℝ)+1 ≤ W := by exact_mod_cast hz'
  have w : (6:ℝ) ≤ W := by exact_mod_cast hw
  have left := hd _ hl
  have right := hd _ hr
  simp only [far, Int.cast_zero, Int.cast_one] at left right ⊢
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < W by linarith)
  linarith only [interpolate d.x W z w lo hi, mul_le_mul_of_nonneg_left left
    (show 0 ≤ (W:ℝ)-z by linarith), mul_le_mul_of_nonneg_left right lo,
    mul_le_mul_of_nonneg_left (displacement a d.y ha hv) lo]

def reflectDisk (X : ℤ) (d : Disk) : Disk := ⟨X-d.x,d.y,d.r2⟩

private lemma reflection (X : ℤ) (d : Disk) (p : Grid) :
    far (reflectDisk X d).x (reflectDisk X d).y p =
    far d.x d.y (mirror X p) := by
  simp only [reflectDisk, far, mirror, Int.cast_sub]
  rw [show (p.1:ℝ) - (X - d.x) = -(((X:ℝ)-p.1)-d.x) by ring, abs_neg]

theorem reflect_min (X : ℤ) (s : List Grid) (hs : s ≠ []) :
    minimumDisk s = reflectDisk X (minimumDisk (s.map (mirror X))) := by
  apply minimumDisk_eq
  have hh := minimumDisk_spec (s.map (mirror X)) (by simpa using hs)
  constructor
  · intro p hp
    rw [reflection]
    exact hh.1 _ (List.mem_map_of_mem hp)
  · intro d hd
    apply hh.2 (reflectDisk X d)
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    rw [reflection, show mirror X (mirror X p) = p by simp [mirror]]
    exact hd _ hp

end
end Doors.Cantor
