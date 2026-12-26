import Doors.Geometry.Support

namespace Doors

/-- The equal-height component cancels. Multiply through by W to avoid division. -/
theorem interpolation_slack (x c W z : ℝ) :
    (W-z)*(x-c)^2 + z*(x+W-c)^2 =
    W*((x+z-c)^2 + z*(W-z)) := by ring

private theorem side_le (x c u : ℝ) (hu : |u| = 1/2) :
    (x+u-c)^2 ≤ (|x-c|+1/2)^2 := by
  rw [← sq_abs,show x+u-c = x-c+u by ring]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mpr (by rw [← hu]; exact abs_add_le _ _)

/-- Strict even at equality in the slack budget. For an interior
column the far-side corner cannot be farthest at both ends, unless the
two end squares themselves have different farthest distances. -/
theorem horizontal_strict (x c W z v R : ℝ) (hw : 0 < W) (hz : 0 < z) (hwz : z < W)
    (hl : (|x-c|+1/2)^2 + v ≤ R)
    (hr : (|x+W-c|+1/2)^2 + v ≤ R) :
    (|x+z-c|+1/2)^2 + v + z*(W-z) < R := by
  obtain ⟨u,hu,eq⟩ : ∃ u : ℝ, |u| = 1/2 ∧
      (|x+z-c|+1/2)^2 = (x+u+z-c)^2 := by
    rcases le_total c (x+z) with h|h
    · refine ⟨1/2,by norm_num,?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · refine ⟨-1/2,by norm_num,?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  rw [eq]
  have l := (add_le_add_left (side_le x c u hu) v).trans hl
  have r := (add_le_add_left (side_le (x+W) c u hu) v).trans hr
  have either : (x+u-c)^2 + v < R ∨ (x+W+u-c)^2 + v < R := by
    rw [abs_eq (by norm_num)] at hu
    rcases hu with rfl|rfl
    · left
      by_cases h : x < c
      · rw [abs_of_neg (by linarith : x-c < 0)] at hl
        linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ x+W-c)] at hr
        nlinarith
    · right
      by_cases h : c < x+W
      · rw [abs_of_pos (by linarith : 0 < x+W-c)] at hr
        linarith
      · rw [abs_of_nonpos (by linarith : x-c ≤ 0)] at hl
        nlinarith
  rw [show x+W+u=x+u+W by ring] at r either
  apply lt_of_mul_lt_mul_left _ hw.le
  rcases either with a|a
  · linarith only [interpolation_slack (x+u) c W z,
      mul_lt_mul_of_pos_left a (sub_pos.mpr hwz),mul_le_mul_of_nonneg_left r hz.le]
  · linarith only [interpolation_slack (x+u) c W z,
      mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hwz.le),mul_lt_mul_of_pos_left a hz]

theorem vertical_cost (d : Disk) (x y a : ℤ) :
    far d.x d.y (x,a) - far d.x d.y (x,y) =
    (|(a:ℝ)-d.y|+1/2)^2 - (|(y:ℝ)-d.y|+1/2)^2 := by simp [far]

theorem Covers.interpolate_strict {s : List Grid} {d : Disk} (hd : Covers d s)
    {l r y x a : ℤ} (hl : (l,y) ∈ s) (hr : (r,y) ∈ s)
    (hw : l < r) (hx : l < x) (hxr : x < r)
    (cost : (|(a:ℝ)-d.y|+1/2)^2 - (|(y:ℝ)-d.y|+1/2)^2 ≤
      ((x:ℝ)-l)*(r-x)) : far d.x d.y (x,a) < d.r2 := by
  have h₁ := hd _ hl
  have h₂ := hd _ hr
  simp only [far] at h₁ h₂
  have h := horizontal_strict l d.x ((r:ℝ)-l) ((x:ℝ)-l) _ _ (by exact_mod_cast sub_pos.mpr hw)
    (by exact_mod_cast sub_pos.mpr hx) (by gcongr)
    h₁ (by simpa using h₂)
  simp only [add_sub_cancel, sub_sub_sub_cancel_right] at h
  simp only [far]
  linarith

theorem Covers.interpolate {s : List Grid} {d : Disk} (hd : Covers d s)
    {l r y x a : ℤ} (hl : (l,y) ∈ s) (hr : (r,y) ∈ s)
    (hw : l < r) (hx : l ≤ x) (hxr : x ≤ r)
    (cost : (|(a:ℝ)-d.y|+1/2)^2 - (|(y:ℝ)-d.y|+1/2)^2 ≤
      ((x:ℝ)-l)*(r-x)) : far d.x d.y (x,a) ≤ d.r2 := by
  rcases hx.eq_or_lt with rfl|hx
  · have := hd _ hl
    simp only [far] at this ⊢
    simp at cost
    linarith
  rcases hxr.eq_or_lt with rfl|hxr
  · have := hd _ hr
    simp only [far] at this ⊢
    simp at cost
    linarith
  exact (hd.interpolate_strict hl hr hw hx hxr cost).le

end Doors
