import Doors.Geometry.Room
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp

namespace Doors
noncomputable section

private def peak (c : ℝ × ℝ) : List Grid → ℝ
  | [] => 0
  | p::ps => max (far c.1 c.2 p) (peak c ps)

private lemma peak_cont (s : List Grid) : Continuous (fun c => peak c s) := by
  induction s with
  | nil => exact continuous_const
  | cons p s ih =>
    simp only [peak]
    exact Continuous.max (by unfold far; fun_prop) ih

private lemma peak_cover (s : List Grid) (c : ℝ × ℝ) :
    Covers ⟨c.1,c.2,peak c s⟩ s := by
  induction s with
  | nil => simp [Covers]
  | cons p s ih =>
    intro q h
    simp only [peak]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih q h)

private lemma peak_mem (c : ℝ × ℝ) {s : List Grid} (h : s ≠ []) :
    ∃ p ∈ s, far c.1 c.2 p = peak c s := by
  induction s with
  | nil => contradiction
  | cons p s ih =>
    by_cases hu : peak c s ≤ far c.1 c.2 p
    · exact ⟨p,by simp,by simp [peak, max_eq_left hu]⟩
    have hn : s ≠ [] := by
      rintro rfl
      apply hu
      simp only [peak, far]
      positivity
    obtain ⟨q,hq,e⟩ := ih hn
    exact ⟨q,by simp [hq],by simp [peak, max_eq_right (le_of_not_ge hu),e]⟩

private lemma reduce {s : List Grid} {d : Disk} (hd : IsMinimumDisk d s)
    (hs : s ≠ []) (x y : ℝ) (h : ∀ p ∈ s, far x y p < d.r2) : False := by
  obtain ⟨q,hq,e⟩ := peak_mem (x,y) hs
  apply (h q hq).not_ge
  rw [show far x y q = _ from e]
  exact hd.2 _ (peak_cover s (x,y))

private lemma axis_bound (a x r : ℝ) (h : (|a-x| + 1/2)^2 ≤ r) :
    a-r ≤ x ∧ x ≤ a+r := by
  constructor <;> nlinarith [le_abs_self (a-x), neg_le_abs (a-x), sq_nonneg |a-x|]

theorem exists_minimumDisk (s : List Grid) (hs : s ≠ []) : ∃ d, IsMinimumDisk d s := by
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil s hs
  let a : ℝ × ℝ := (p.1,p.2)
  let r := peak a s
  have hr : 0 ≤ r := by
    have h : far a.1 a.2 p ≤ r := peak_cover s a p hp
    exact le_trans (by unfold far; positivity) h
  let box := Set.Icc (a.1-r,a.2-r) (a.1+r,a.2+r)
  have ha : a ∈ box := by
    simp only [box, Set.mem_Icc, Prod.le_def]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  obtain ⟨c,_,hc⟩ := isCompact_Icc.exists_isMinOn ⟨a,ha⟩ (peak_cont s).continuousOn
  refine ⟨⟨c.1,c.2,peak c s⟩,peak_cover s c,?_⟩
  intro e he
  change peak c s ≤ e.r2
  by_cases h : r ≤ e.r2
  · exact le_trans (hc ha) h
  have hpr := le_trans (he p hp) (le_of_not_ge h)
  unfold far at hpr
  have hx := axis_bound a.1 e.x r ((le_add_of_nonneg_right (sq_nonneg _)).trans hpr)
  have hy := axis_bound a.2 e.y r ((le_add_of_nonneg_left (sq_nonneg _)).trans hpr)
  have hm : e.center ∈ box := ⟨⟨hx.1,hy.1⟩,hx.2,hy.2⟩
  obtain ⟨q,hq,eq⟩ := peak_mem e.center hs
  exact le_trans (hc hm) (eq ▸ he q hq : peak e.center s ≤ e.r2)

private lemma mid_axis (p x y : ℝ) :
    (|p-(x+y)/2|+1/2)^2 + (x-y)^2/4 ≤
    ((|p-x|+1/2)^2 + (|p-y|+1/2)^2)/2 := by
  have h : |p-(x+y)/2| ≤ (|p-x| + |p-y|)/2 := by
    rw [show p-(x+y)/2 = ((p-x)+(p-y))/2 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
  nlinarith [sq_abs (p-x),sq_abs (p-y),sq_abs (p-(x+y)/2)]

variable {d e : Disk} {s t : List Grid}

theorem IsMinimumDisk.unique (hd : IsMinimumDisk d s) (he : IsMinimumDisk e s) : d = e := by
  have er := le_antisymm (hd.2 e he.1) (he.2 d hd.1)
  let m : Disk := ⟨(d.x+e.x)/2,(d.y+e.y)/2,d.r2 - ((d.x-e.x)^2+(d.y-e.y)^2)/4⟩
  have hm : Covers m s := by
    intro p hp
    have a := hd.1 p hp
    have b := he.1 p hp
    simp only [m,far] at a b ⊢
    linarith [mid_axis p.1 d.x e.x,mid_axis p.2 d.y e.y]
  have h := hd.2 m hm
  dsimp only [m] at h
  ext
  · nlinarith [sq_nonneg (d.y-e.y)]
  · nlinarith [sq_nonneg (d.x-e.x)]
  · exact er

def minimumDisk (s : List Grid) : Disk :=
  if h : s ≠ [] then (exists_minimumDisk s h).choose else ⟨0,0,0⟩

theorem minimumDisk_spec (s : List Grid) (hs : s ≠ []) : IsMinimumDisk (minimumDisk s) s := by
  rw [minimumDisk,dif_pos hs]
  exact (exists_minimumDisk s hs).choose_spec

theorem minimumDisk_eq (hd : IsMinimumDisk d s) : minimumDisk s = d := by
  by_cases hs : s = []
  · subst s
    have bad := hd.2 ⟨0,0,d.r2-1⟩ (by simp [Covers])
    dsimp at bad
    linarith
  exact (minimumDisk_spec s hs).unique hd

theorem IsMinimumDisk.redundant (hd : IsMinimumDisk d s) (h : Covers d t) :
    IsMinimumDisk d (s ++ t) := by
  constructor
  · intro p hp
    exact (List.mem_append.mp hp).elim (hd.1 p) (h p)
  · exact fun e he => hd.2 e fun p hp => he p (List.mem_append_left _ hp)

theorem IsMinimumDisk.bounds_y {a b : ℝ} (hd : IsMinimumDisk d s) (hs : s ≠ [])
    (hb : ∀ p ∈ s, a ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ b) : a ≤ d.y ∧ d.y ≤ b := by
  constructor
  · by_contra! h
    apply reduce hd hs d.x a
    intro p hp
    apply lt_of_lt_of_le _ (hd.1 p hp)
    unfold far
    have h' := (hb p hp).1
    rw [abs_of_nonneg (sub_nonneg.mpr h'), abs_of_nonneg (sub_nonneg.mpr (h.le.trans h'))]
    nlinarith
  · by_contra! h
    apply reduce hd hs d.x b
    intro p hp
    apply lt_of_lt_of_le _ (hd.1 p hp)
    unfold far
    have h' := (hb p hp).2
    rw [abs_of_nonpos (sub_nonpos.mpr h'), abs_of_nonpos (sub_nonpos.mpr (h'.trans h.le))]
    nlinarith

theorem IsMinimumDisk.bounds_x {a b : ℝ} (hd : IsMinimumDisk d s) (hs : s ≠ [])
    (hb : ∀ p ∈ s, a ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ b) : a ≤ d.x ∧ d.x ≤ b := by
  constructor
  · by_contra! h
    apply reduce hd hs a d.y
    intro p hp
    apply lt_of_lt_of_le _ (hd.1 p hp)
    unfold far
    have h' := (hb p hp).1
    rw [abs_of_nonneg (sub_nonneg.mpr h'), abs_of_nonneg (sub_nonneg.mpr (h.le.trans h'))]
    nlinarith
  · by_contra! h
    apply reduce hd hs b d.y
    intro p hp
    apply lt_of_lt_of_le _ (hd.1 p hp)
    unfold far
    have h' := (hb p hp).2
    rw [abs_of_nonpos (sub_nonpos.mpr h'), abs_of_nonpos (sub_nonpos.mpr (h'.trans h.le))]
    nlinarith

theorem IsMinimumDisk.touches (hd : IsMinimumDisk d s) (hs : s ≠ []) :
    ∃ p ∈ s, Rim d p := by
  by_contra! h
  exact reduce hd hs d.x d.y fun p hp => lt_of_le_of_ne (hd.1 p hp) (h p hp)

end
end Doors
