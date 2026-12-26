import Doors.Geometry.Support

/-!
Single-arrival revisions. The old and new disks need not be nested.
We interpolate trial centers, applying the squared-distance identity
to every point of every obligated room. No assumptions about which
boundary points determine the old disk are necessary.
-/

namespace Doors
noncomputable section

private def betweenDisks (d e : Disk) (t r : ℝ) : Disk :=
  ⟨(1-t)*d.x + t*e.x,(1-t)*d.y + t*e.y,r⟩

private theorem sqDist_nonneg (x y : ℝ × ℝ) : 0 ≤ sqDist x y := by
  unfold sqDist
  positivity

variable {d e : Disk} {s u : List Grid} {p : Grid}

private theorem interpolate {t r : ℝ} (hd : Covers d s) (he : Covers e s)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr : (1-t)*d.r2 + t*e.r2 - t*(1-t)*sqDist d.center e.center ≤ r) :
    Covers (betweenDisks d e t r) s := by
  apply covers_iff_closed.mpr
  intro q hq z hz
  have eq : sqDist z (betweenDisks d e t r).center =
      (1-t)*sqDist z d.center + t*sqDist z e.center - t*(1-t)*sqDist d.center e.center := by
    simp only [sqDist,Disk.center,betweenDisks]
    ring
  rw [eq]
  apply le_trans _ hr
  refine sub_le_sub ?_ le_rfl
  exact add_le_add (mul_le_mul_of_nonneg_left (hd.point hq hz) (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left (he.point hq hz) ht)

/-- Strong convexity at the old minimum. Applying this to every prefix
bounds the sum of squared center steps by the total growth in squared radius. -/
theorem IsMinimumDisk.step_sq_le (hd : IsMinimumDisk d s) (he : Covers e s) :
    sqDist d.center e.center ≤ e.r2 - d.r2 := by
  let a := sqDist d.center e.center
  have hmono := hd.2 e he
  by_contra! h
  change e.r2 - d.r2 < a at h
  have ha : 0 < a := by linarith
  let t := (a-(e.r2-d.r2))/(2*a)
  have ht : 0 < t := div_pos (by linarith) (by positivity)
  have ht' : t ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*a)).mpr (by linarith)
  have ht'' : t * (2*a) = a-(e.r2-d.r2) := div_mul_cancel₀ _ (by positivity)
  have lower := hd.2 _ (interpolate hd.1 he ht.le ht' le_rfl)
  change d.r2 ≤ (1-t)*d.r2 + t*e.r2 - t*(1-t)*a at lower
  have gap : e.r2-d.r2 < (1-t)*a := by linarith
  linarith [mul_lt_mul_of_pos_left gap ht]

private theorem some_radius (x y : ℝ) (rs : List Grid) : ∃ r, Covers ⟨x,y,r⟩ rs := by
  induction rs with
  | nil => exact ⟨0, by simp [Covers]⟩
  | cons q rs ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨max (far x y q) r,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact le_max_left _ _
    · exact le_max_of_le_right (hr w hw)

/-- If one obligation has slack, the other must already need the full
radius. Move a little toward the proposed smaller disk for that obligation. -/
private theorem strict_obligation (hd : IsMinimumDisk d (s ++ u))
    (he : Covers e s) (he' : e.r2 < d.r2)
    {c : ℝ} (hc : Covers ⟨d.x,d.y,c⟩ u) (hc' : c < d.r2) : False := by
  obtain ⟨v,hv⟩ := some_radius e.x e.y u
  let k := max (v-c) 0 + 1
  have hk : 0 < k := by unfold k; positivity
  let t := min 1 ((d.r2-c)/k)
  have ht : 0 < t := lt_min (by norm_num) (div_pos (by linarith) hk)
  have ht' : t ≤ 1 := min_le_left _ _
  have heps : t*(v-c) < d.r2-c := by
    have hm : v-c < k := by unfold k; linarith [le_max_left (v-c) (0:ℝ)]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hm ht) ((le_div_iff₀ hk).mp (min_le_right _ _))
  let r := max ((1-t)*d.r2 + t*e.r2) ((1-t)*c + t*v)
  have hsmall : r < d.r2 := by
    apply max_lt
    · linarith [mul_lt_mul_of_pos_left he' ht]
    · linarith
  have hds : Covers d s := fun q hq => hd.1 q (List.mem_append_left _ hq)
  apply hsmall.not_ge
  apply hd.2 (betweenDisks d e t r)
  have hpen := mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr ht')) (sqDist_nonneg d.center e.center)
  have h₁ : Covers (betweenDisks d e t r) s :=
    interpolate hds he ht.le ht' ((sub_le_self _ hpen).trans (le_max_left _ _))
  have h₂ : Covers (betweenDisks d e t r) u :=
    interpolate (d := ⟨d.x,d.y,c⟩) (e := ⟨e.x,e.y,v⟩) hc hv ht.le ht' ((sub_le_self _ hpen).trans (le_max_right _ _))
  exact fun q hq => (List.mem_append.mp hq).elim (h₁ q) (h₂ q)

/-- A genuine revision must put the arrived square on the new rim. -/
theorem IsMinimumDisk.new_contact (hd : IsMinimumDisk d s)
    (he : IsMinimumDisk e (s ++ [p])) (hr : d.r2 < e.r2) : Rim e p := by
  have hp := he.1 p (by simp)
  refine hp.eq_or_lt.elim id fun h => False.elim ?_
  exact strict_obligation he hd.1 hr
    (show Covers ⟨e.x,e.y,far e.x e.y p⟩ [p] by simp [Covers]) h

theorem IsMinimumDisk.revision_iff (hs : s ≠ []) (hd : IsMinimumDisk d s)
    (he : IsMinimumDisk e (s ++ [p])) : d.center ≠ e.center ↔ d.r2 < e.r2 := by
  have he' : Covers e s := fun q hq => he.1 q (List.mem_append_left _ hq)
  constructor
  · intro hc
    refine (hd.2 e he').eq_or_lt.resolve_left ?_
    intro eq
    apply hc
    exact congrArg Disk.center (hd.unique ⟨he',fun f hf => eq ▸ hd.2 f hf⟩)
  · intro hr eq
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil s hs
    have lower : 1/2 ≤ d.r2 := by
      apply le_trans _ (hd.1 q hq)
      unfold far
      nlinarith [abs_nonneg ((q.1:ℝ)-d.x), abs_nonneg ((q.2:ℝ)-d.y)]
    have h1 : IsMinimumDisk e ([p] ++ s) := by
      have aux (f : Disk) : Covers f ([p] ++ s) ↔ Covers f (s ++ [p]) := by
        simp [Covers,or_comm]
      exact ⟨(aux e).mpr he.1,fun f hf => he.2 f ((aux f).mp hf)⟩
    have h2 : Covers ⟨p.1,p.2,1/2⟩ [p] := by norm_num [Covers,far]
    have h3 : Covers ⟨e.x,e.y,d.r2⟩ s := by
      obtain ⟨ex,ey⟩ := Prod.mk.inj eq
      rw [← ex,← ey]
      exact hd.1
    exact strict_obligation h1 h2 (lower.trans_lt hr) h3 hr

/-- Once a complete report recurs at the end it holds at every intervening
prefix. This is a retrospective assertion about this continuation. -/
theorem IsMinimumDisk.permanent {t : List Grid} (h : IsMinimumDisk d s)
    (h' : IsMinimumDisk d (s ++ u ++ t)) : IsMinimumDisk d (s ++ u) :=
  h.redundant fun p hp => h'.1 p (List.mem_append_left _ (List.mem_append_right _ hp))

/-- Squared center movement beyond the prefix `s`, one arrival at a time. -/
def squaredMovement (s : List Grid) : List Grid → ℝ
  | [] => 0
  | q :: qs =>
    sqDist (minimumDisk s).center (minimumDisk (s ++ [q])).center +
      squaredMovement (s ++ [q]) qs

theorem squaredMovement_le (s t : List Grid) (hs : s ≠ []) :
    squaredMovement s t ≤ (minimumDisk (s ++ t)).r2 - (minimumDisk s).r2 := by
  induction t generalizing s with
  | nil => simp [squaredMovement]
  | cons q qs ih =>
    have hs' : s ++ [q] ≠ [] := by simp
    have he := (minimumDisk_spec (s ++ [q]) hs').1
    have step := (minimumDisk_spec s hs).step_sq_le
      (e := minimumDisk (s ++ [q])) (fun p hp => he p (List.mem_append_left _ hp))
    have tail := ih (s ++ [q]) hs'
    rw [List.append_assoc,List.singleton_append] at tail
    rw [squaredMovement]
    linarith

theorem squaredMovement_bound (p : Grid) (ps : List Grid) :
    squaredMovement [p] ps ≤ (minimumDisk (p :: ps)).r2 - 1/2 := by
  have h := (minimumDisk_spec [p] (by simp)).1 p (by simp)
  have h₂ : 1/2 ≤ (minimumDisk [p]).r2 := by
    apply le_trans _ h
    unfold far
    nlinarith [abs_nonneg ((p.1:ℝ)-(minimumDisk [p]).x),
      abs_nonneg ((p.2:ℝ)-(minimumDisk [p]).y)]
  exact le_trans (squaredMovement_le [p] ps (by simp)) (sub_le_sub le_rfl h₂)

end
end Doors
