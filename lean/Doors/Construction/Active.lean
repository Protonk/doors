import Doors.Geometry.Basis
import Doors.Construction.Histories

namespace Doors.Flag
open Basis Rational
noncomputable section

/-- Only three of the four extreme corners are available. -/
private theorem extremes {h : ℤ} (hh : 14 ≤ h) {p : Grid} (hp : inside h p)
    {z : ℝ × ℝ} (hz : Corner p z) (eq : sqDist z (focus h).center = (focus h).r2) :
    z = (-3/2,-1/2) ∨ (z.1 = (h:ℝ)-1/2 ∧ (z.2 = -1/2 ∨ z.2 = 13/2)) := by
  have H : (14:ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨hx,hx',hy,hy',high,west⟩ := hp
  have X := abs_le.mp hz.1.le
  have Y := abs_le.mp hz.2.le
  simp only [sqDist,focus,Disk.center] at eq
  have lo : (0:ℝ) ≤ p.2 := by exact_mod_cast hy
  have hi : (p.2:ℝ) ≤ 7 := by exact_mod_cast hy'
  have mid (a : 0 ≤ p.1) (b : p.1 ≤ h-2) : False := by
    have a' : (0:ℝ) ≤ p.1 := by exact_mod_cast a
    have b' : (p.1:ℝ) ≤ (h:ℝ)-2 := by exact_mod_cast b
    nlinarith [mul_nonneg (show 0 ≤ z.1+1/2 by linarith)
      (show 0 ≤ (h:ℝ)-3/2-z.1 by linarith),
      mul_nonneg (show 0 ≤ z.2+1/2 by linarith) (show 0 ≤ 15/2-z.2 by linarith)]
  have low : p.2 ≤ 6 := by
    by_contra h6
    exact (high (by omega)).elim mid
  have h6 : (p.2:ℝ) ≤ 6 := by exact_mod_cast low
  have a : (-1:ℝ) ≤ p.1 := by exact_mod_cast hx
  have b : (p.1:ℝ) ≤ (h:ℝ)-1 := by exact_mod_cast hx'
  have xy : (z.1 = -3/2 ∨ z.1 = (h:ℝ)-1/2) ∧ (z.2 = -1/2 ∨ z.2 = 13/2) := by
    have e : (z.1+3/2)*((h:ℝ)-1/2-z.1) + (z.2+1/2)*(13/2-z.2) = 0 := by
      linarith
    have e₁ := mul_nonneg (show 0 ≤ z.1+3/2 by linarith) (show 0 ≤ (h:ℝ)-1/2-z.1 by linarith)
    have e₂ := mul_nonneg (show 0 ≤ z.2+1/2 by linarith) (show 0 ≤ 13/2-z.2 by linarith)
    constructor
    · rcases mul_eq_zero.mp (le_antisymm (by linarith) e₁) with h|h
      · left; linarith
      · right; linarith
    · rcases mul_eq_zero.mp (le_antisymm (by linarith) e₂) with h|h
      · left; linarith
      · right; linarith
  rcases xy.1 with x|x
  · have ax : (p.1:ℝ) = -1 := by linarith
    have by' : (p.2:ℝ) ≤ 1 := by exact_mod_cast west (by exact_mod_cast ax)
    exact .inl (Prod.ext x (xy.2.resolve_right (by linarith)))
  · exact .inr ⟨x,xy.2⟩

variable {j n k : ℕ} {l r : List Grid}

/-- Every irredundant witness consists entirely of the fixed diameter.
In particular, no bit-dependent square supplies any member. -/
theorem diameter_only {s : List Grid} {w : Witness} {h : ℤ} (hh : 14 ≤ h)
    (box : ∀ p ∈ s, inside h p) (eq : minimumDisk s = focus h) (hw : w ∈ bases s)
    (a : Site) (ha : a ∈ w) :
    point a.2 = (-3/2,-1/2) ∨ point a.2 = ((h:ℝ)-1/2,13/2) := by
  have H : (14:ℝ) ≤ h := by exact_mod_cast hh
  have hf : forces (focus h) w := eq ▸ hw.1.1
  have on (i) (hi : i ∈ w) : sqDist (point i.2) (focus h).center = (focus h).r2 := by
    rw [← eq]; exact tight hw hi
  have ext (i : Site) (hi : i ∈ w) :
      point i.2 = (-3/2,-1/2) ∨ ((point i.2).1 = (h:ℝ)-1/2 ∧
        ((point i.2).2 = -1/2 ∨ (point i.2).2 = 13/2)) := by
    obtain ⟨p,hp,hz⟩ := hw.2 i hi
    exact extremes hh (box p (List.mem_of_getElem? hp)) hz (on i hi)
  obtain ⟨b,hb,_,left⟩ := opposed hf (fun i hi => (on i hi).le) 1 0
  obtain ⟨c,hc,_,top⟩ := opposed hf (fun i hi => (on i hi).le) 0 (-1)
  have B : point b.2 = (-3/2,-1/2) := by
    apply (ext b hb).resolve_right
    simp only [dot,focus] at left
    rintro ⟨hx,_⟩
    linarith
  have C : point c.2 = ((h:ℝ)-1/2,13/2) := by
    simp only [dot,focus] at top
    rcases ext c hc with e|⟨hx,hy|hy⟩
    · rw [e] at top; norm_num at top
    · linarith
    · exact Prod.ext hx hy
  have pair : forces (minimumDisk s) {b,c} := by
    rw [eq]
    intro z
    by_cases ge : (focus h).r2 ≤ sqDist (point b.2) z
    · exact ⟨b,by simp,ge⟩
    refine ⟨c,by simp,?_⟩
    rw [B] at ge
    rw [C]
    simp only [focus,sqDist] at ge ⊢
    nlinarith [sq_nonneg (z.1-((h:ℝ)/2-1)),sq_nonneg (z.2-3)]
  have sub : ({b,c} : Witness) ⊆ w := by simp [Finset.insert_subset_iff,hb,hc]
  have mem := hw.1.2 {b,c} sub pair ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact .inl B
  · exact .inr C

end
end Doors.Flag
