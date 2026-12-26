import Doors.Geometry.Disk
import Mathlib.Analysis.Convex.Hull

namespace Doors

variable {p : Grid} {z : ℝ × ℝ} {s : List Grid} {d : Disk}

theorem Corner.inRoom (h : Corner p z) : InRoom p z := ⟨h.1.le,h.2.le⟩

private theorem axis_max (x u c : ℝ) (h : |x-u| ≤ 1/2) :
    (x-c)^2 ≤ (|u-c| + 1/2)^2 := by
  rw [← sq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (by linarith [abs_sub_le x u c])

theorem far_upper (h : InRoom p z) (c : ℝ × ℝ) :
    sqDist z c ≤ far c.1 c.2 p :=
  add_le_add (axis_max _ _ _ h.1) (axis_max _ _ _ h.2)

private theorem axis_extreme (u c : ℝ) :
    ∃ x : ℝ, |x-u| = 1/2 ∧ (x-c)^2 = (|u-c|+1/2)^2 := by
  rcases le_total c u with h|h
  · refine ⟨u+1/2, by norm_num, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · refine ⟨u-1/2, by norm_num, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    ring

theorem far_attained (p : Grid) (c : ℝ × ℝ) :
    ∃ z, Corner p z ∧ sqDist z c = far c.1 c.2 p := by
  obtain ⟨x,hx,ex⟩ := axis_extreme p.1 c.1
  obtain ⟨y,hy,ey⟩ := axis_extreme p.2 c.2
  exact ⟨(x,y),⟨hx,hy⟩,congrArg₂ (· + ·) ex ey⟩

theorem Covers.point (h : Covers d s) (hp : p ∈ s) (hz : InRoom p z) :
    sqDist z d.center ≤ d.r2 := (far_upper hz _).trans (h p hp)

theorem covers_iff_corners :
    Covers d s ↔ ∀ p ∈ s, ∀ z, Corner p z → sqDist z d.center ≤ d.r2 := by
  refine ⟨fun h _ hp _ hz => h.point hp hz.inRoom, ?_⟩
  intro h p hp
  obtain ⟨z,hz,e⟩ := far_attained p d.center
  exact e ▸ h p hp z hz

theorem covers_iff_closed :
    Covers d s ↔ ∀ p ∈ s, ∀ z, InRoom p z → sqDist z d.center ≤ d.r2 :=
  ⟨fun h _ hp _ hz => h.point hp hz,
    fun h => covers_iff_corners.mpr fun p hp z hz => h p hp z hz.inRoom⟩

theorem diameter_minimum (hd : Covers d s)
    {p q : Grid} (hp : p ∈ s) (hq : q ∈ s)
    (u v : ℝ × ℝ) (hu : InRoom p u) (hv : InRoom q v)
    (hx : u.1 + v.1 = 2*d.x) (hy : u.2 + v.2 = 2*d.y)
    (hr : sqDist u d.center = d.r2) : IsMinimumDisk d s := by
  refine ⟨hd,fun e he => ?_⟩
  have a := he.point hp hu
  have b := he.point hq hv
  simp only [sqDist,Disk.center] at a b hr
  rw [show v.1 = 2*d.x-u.1 by linarith,show v.2 = 2*d.y-u.2 by linarith] at b
  nlinarith [sq_nonneg (d.x-e.x),sq_nonneg (d.y-e.y)]

private theorem mix_dist (u v c : ℝ × ℝ) (a b : ℝ) (h : a+b=1) :
    sqDist (a • u + b • v) c =
      a * sqDist u c + b * sqDist v c - a*b*sqDist u v := by
  rw [show b=1-a by linarith]
  simp [sqDist]
  ring

theorem Covers.hull (h : Covers d s) :
    convexHull ℝ {z | ∃ p ∈ s, InRoom p z} ⊆ {z | sqDist z d.center ≤ d.r2} := by
  apply convexHull_min
  · rintro z ⟨p,hp,hz⟩
    exact h.point hp hz
  intro u hu v hv a b ha hb hab
  change sqDist _ _ ≤ _
  rw [mix_dist u v _ _ _ hab]
  have hn : 0 ≤ sqDist u v := by unfold sqDist; positivity
  have hn' : 0 ≤ a*b*sqDist u v := by positivity
  have h1 := add_le_add (mul_le_mul_of_nonneg_left (show sqDist u _ ≤ _ from hu) ha)
    (mul_le_mul_of_nonneg_left (show sqDist v _ ≤ _ from hv) hb)
  rw [← add_mul,hab,one_mul] at h1
  exact (sub_le_self _ hn').trans h1

/-- A finite or infinite support certificate. The power difference between
two candidate disks is affine in the tested point. -/
theorem support_minimum (hd : Covers d s) (w : Set (ℝ × ℝ))
    (hw : ∀ z ∈ w, (∃ p ∈ s, InRoom p z) ∧ sqDist z d.center = d.r2)
    (hc : d.center ∈ convexHull ℝ w) : IsMinimumDisk d s := by
  refine ⟨hd,fun e he => ?_⟩
  let t := {z | sqDist z e.center - sqDist z d.center ≤ e.r2 - d.r2}
  have ht : w ⊆ t := by
    intro z hz
    obtain ⟨⟨p,hp,hz⟩,hr⟩ := hw z hz
    exact sub_le_sub (he.point hp hz) hr.ge
  have hconv : Convex ℝ t := by
    intro u hu v hv a b ha hb hab
    simp only [t, Set.mem_ofPred_eq] at hu hv ⊢
    rw [mix_dist u v _ _ _ hab,mix_dist u v _ _ _ hab]
    have h1 := add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
    rw [← add_mul,hab,one_mul] at h1
    linarith
  have h := convexHull_min ht hconv hc
  simp only [t,Set.mem_ofPred_eq,sqDist,sub_self] at h
  nlinarith [sq_nonneg (d.center.1-e.center.1),sq_nonneg (d.center.2-e.center.2)]

end Doors
