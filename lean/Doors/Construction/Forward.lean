import Doors.Construction.Frame
import Doors.Observation.Diagnostic

namespace Doors.Flag
noncomputable section

def focus (h : ℤ) : Disk :=
  ⟨(h:ℝ)/2-1,3,(((h:ℝ)+1)^2+49)/4⟩

private theorem inside_le {h : ℤ} (hh : 14 ≤ h) {p : Grid} (hp : inside h p) :
    far (focus h).x (focus h).y p ≤ (focus h).r2 := by
  have h14 : (14:ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨hx,hx',hy,hy',hz⟩ := hp
  simp only [far,focus]
  by_cases hs : p.2 = 7
  · obtain ⟨u,v⟩ := hz hs
    have u' : (0:ℝ) ≤ p.1 := by exact_mod_cast u
    have v' : (p.1:ℝ) ≤ (h:ℝ)-2 := by exact_mod_cast v
    have hx1 : |(p.1:ℝ)-(h/2-1)| + 1/2 ≤ ((h:ℝ)-1)/2 := by
      rw [← le_sub_iff_add_le,abs_le]
      constructor <;> linarith
    have hsq := (sq_le_sq₀ (by positivity) (by linarith)).mpr hx1
    norm_num [hs]
    linarith
  · have hx1 : -(1:ℝ) ≤ p.1 := by exact_mod_cast hx
    have hx2 : (p.1:ℝ) ≤ (h:ℝ)-1 := by exact_mod_cast hx'
    have hy1 : (0:ℝ) ≤ p.2 := by exact_mod_cast hy
    have hy2 : (p.2:ℝ) ≤ 6 := by exact_mod_cast (show p.2 ≤ 6 by omega)
    have u : |(p.1:ℝ)-(h/2-1)| + 1/2 ≤ ((h:ℝ)+1)/2 := by
      rw [← le_sub_iff_add_le,abs_le]
      constructor <;> linarith
    have v : |(p.2:ℝ)-3| + 1/2 ≤ 7/2 := by
      rw [← le_sub_iff_add_le,abs_le]
      constructor <;> linarith
    linarith [(sq_le_sq₀ (by positivity) (by linarith)).mpr u,
      (sq_le_sq₀ (by positivity) (by norm_num)).mpr v]

theorem focus_eq {h : ℤ} (hh : 14 ≤ h) {s : List Grid}
    (left : (-1,0) ∈ s) (top : (h-1,6) ∈ s) (box : ∀ p ∈ s, inside h p) :
    minimumDisk s = focus h := by
  apply minimumDisk_eq
  apply diameter_minimum (fun p hp => inside_le hh (box p hp)) left top
    (-3/2,-1/2) ((h:ℝ)-1/2,13/2)
  · norm_num [InRoom]
  · norm_num [InRoom, show (h:ℝ)-1/2-((h:ℝ)-1)=1/2 by ring]
  · simp [focus]; ring
  · norm_num [focus]
  · norm_num [focus,sqDist,Disk.center]; ring

theorem focus_eligible (j : ℕ) :
    ∃ x y : ℤ, ∃ m : ℕ, 0 < m ∧ (focus (column j)).x = x ∧
      (focus (column j)).y = y ∧ (focus (column j)).r2 = (m:ℝ)+1/2 := by
  let u := 7+4*j
  refine ⟨(u:ℤ)-1,3,u^2+u+12,by omega,?_,?_,?_⟩ <;>
    norm_num [focus,column,u] <;> ring

theorem first_interior {h : ℤ} (hh : 14 ≤ h) (b : Bool) :
    far (focus h).x (focus h).y (h-2,height b) < (focus h).r2 := by
  have h14 : (14:ℝ) ≤ h := by exact_mod_cast hh
  cases b <;> norm_num [far,focus,height] <;>
    rw [abs_of_nonneg (by linarith)] <;> linarith

theorem second_rim {h : ℤ} (hh : 14 ≤ h) (b : Bool) :
    Rim (focus h) (h-1,height b) ↔ b = true := by
  have h14 : (14:ℝ) ≤ h := by exact_mod_cast hh
  cases b <;> norm_num [Rim,far,focus,height] <;>
    rw [abs_of_nonneg (by linarith)] <;> linarith

end
end Doors.Flag
