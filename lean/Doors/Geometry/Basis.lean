import Doors.Geometry.Rational
import Mathlib.Order.Filter.Finite

/-! An observation keeps *all* irredundant lower bounds, with the
index of each supplier. Coordinates of the corner are doubled. -/
namespace Doors.Basis
open Rational Filter Topology
noncomputable section

abbrev Site := ℕ × Grid
abbrev Witness := Finset Site

def supplied (s : List Grid) (a : Site) : Prop :=
  ∃ p, s[a.1]? = some p ∧ Corner p (point a.2)

def forces (d : Disk) (w : Witness) : Prop :=
  ∀ c : ℝ × ℝ, ∃ a ∈ w, d.r2 ≤ sqDist (point a.2) c

def Irredundant (d : Disk) (w : Witness) : Prop :=
  forces d w ∧ ∀ v ⊆ w, forces d v → w ⊆ v

def bases (s : List Grid) : Set Witness :=
  {w | Irredundant (minimumDisk s) w ∧ ∀ a ∈ w, supplied s a}

theorem minimum_of_forces {s : List Grid} {d : Disk} {w : Witness}
    (hd : Covers d s) (hs : ∀ a ∈ w, supplied s a) (hf : forces d w) :
    IsMinimumDisk d s := by
  refine ⟨hd, fun e he => ?_⟩
  obtain ⟨a,ha,le⟩ := hf e.center
  obtain ⟨p,hp,hc⟩ := hs a ha
  exact le.trans (he.point (List.mem_of_getElem? hp) hc.inRoom)

private def sites (s : List Grid) : Witness :=
  (s.zipIdx.flatMap fun (p,i) => (corners2 p).map (i,·)).toFinset

private theorem all_sites {s : List Grid} {a : Site} (ha : a ∈ sites s) : supplied s a := by
  simp only [sites,List.mem_toFinset,List.mem_flatMap,List.mem_map] at ha
  obtain ⟨⟨p,i⟩,hp,q,hq,rfl⟩ := ha
  exact ⟨p,List.mem_zipIdx_iff_getElem?.mp hp,(corner_iff _ _).mpr ⟨q,hq,rfl⟩⟩

private theorem all_force {s : List Grid} (hs : s ≠ []) :
    forces (minimumDisk s) (sites s) := by
  have full (p : Grid) (hp : p ∈ s) (z : ℝ × ℝ) (hz : Corner p z) :
      ∃ a ∈ sites s, point a.2 = z := by
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨q,hq,rfl⟩ := (corner_iff _ _).mp hz
    refine ⟨(i,q),?_,rfl⟩
    simp only [sites,List.mem_toFinset,List.mem_flatMap,List.mem_map]
    exact ⟨(p,i),List.mem_zipIdx_iff_getElem?.mpr hi,q,hq,rfl⟩
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil s hs
  obtain ⟨z,hz,_⟩ := far_attained p (0,0)
  obtain ⟨a,ha,_⟩ := full p hp z hz
  intro c
  obtain ⟨b,hb,hm⟩ := (sites s).exists_max_image (fun t => sqDist (point t.2) c) ⟨a,ha⟩
  refine ⟨b,hb,(minimumDisk_spec s hs).2 ⟨c.1,c.2,sqDist (point b.2) c⟩ ?_⟩
  apply covers_iff_corners.mpr
  intro p hp z hz
  obtain ⟨t,ht,rfl⟩ := full p hp z hz
  exact hm t ht

theorem inhabited (s : List Grid) (hs : s ≠ []) : (bases s).Nonempty := by
  classical
  let S := (sites s).powerset.filter (forces (minimumDisk s))
  have ne : S.Nonempty := ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl,all_force hs⟩⟩
  obtain ⟨w,hw,hm⟩ := S.exists_min_image Finset.card ne
  obtain ⟨sub,f⟩ := Finset.mem_filter.mp hw
  have incl := Finset.mem_powerset.mp sub
  refine ⟨w,⟨f,?_⟩,fun a ha => all_sites (incl ha)⟩
  intro v hv hf
  have := hm v (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hv.trans incl),hf⟩)
  exact (Finset.eq_of_subset_of_card_le hv this).ge

variable {d : Disk} {w : Witness} {s : List Grid}

def dot (d : Disk) (z : ℝ × ℝ) (u v : ℝ) := (z.1-d.x)*u + (z.2-d.y)*v

/-- At least one active constraint opposes every displacement.
Otherwise a sufficiently short move decreases all finitely many distances. -/
theorem opposed (hf : forces d w)
    (hc : ∀ a ∈ w, sqDist (point a.2) d.center ≤ d.r2) (u v : ℝ) :
    ∃ a ∈ w, sqDist (point a.2) d.center = d.r2 ∧ dot d (point a.2) u v ≤ 0 := by
  by_contra! h
  let c := fun t : ℝ => (d.x+t*u,d.y+t*v)
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a ∈ w, sqDist (point a.2) (c t) < d.r2 := by
    rw [eventually_all_finset]
    intro a ha
    rcases (hc a ha).lt_or_eq with lt|eq
    · have cont : Continuous (fun t => sqDist (point a.2) (c t)) := by
        unfold sqDist c
        fun_prop
      exact cont.continuousWithinAt.eventually (gt_mem_nhds (by simpa [c,Disk.center] using lt))
    · let g := fun t : ℝ => t*(u^2+v^2)
      have cont : Continuous g := by unfold g; fun_prop
      have sm : ∀ᶠ t in 𝓝[>] (0:ℝ), g t < 2*dot d (point a.2) u v :=
        cont.continuousWithinAt.eventually (gt_mem_nhds (by simp [g,h a ha eq]))
      filter_upwards [sm,self_mem_nhdsWithin] with t ht hpos
      have hh := mul_lt_mul_of_pos_left ht (show 0 < t from hpos)
      simp only [dot,g] at hh
      simp only [sqDist,Disk.center,c] at eq ⊢
      linarith
  obtain ⟨t,ht⟩ := ev.exists
  obtain ⟨a,ha,he⟩ := hf (c t)
  exact he.not_gt (ht a ha)

theorem tight {a : Site} (hw : w ∈ bases s) (ha : a ∈ w) :
    sqDist (point a.2) (minimumDisk s).center = (minimumDisk s).r2 := by
  classical
  let d := minimumDisk s
  have hc (b) (hb : b ∈ w) : sqDist (point b.2) d.center ≤ d.r2 := by
    obtain ⟨p,hp,he⟩ := hw.2 b hb
    have hm := List.mem_of_getElem? hp
    exact (minimumDisk_spec s (List.ne_nil_of_mem hm)).1.point hm he.inRoom
  let r := w.filter fun b => sqDist (point b.2) d.center = d.r2
  have hr : forces d r := by
    intro c
    obtain ⟨b,hb,eq,le⟩ := opposed hw.1.1 hc (c.1-d.x) (c.2-d.y)
    refine ⟨b,Finset.mem_filter.mpr ⟨hb,eq⟩,?_⟩
    change sqDist _ d.center = d.r2 at eq
    simp only [dot,sqDist,Disk.center] at eq le ⊢
    nlinarith [sq_nonneg (c.1-d.x),sq_nonneg (c.2-d.y)]
  exact (Finset.mem_filter.mp (hw.1.2 r (Finset.filter_subset _ _) hr ha)).2

end
end Doors.Basis
