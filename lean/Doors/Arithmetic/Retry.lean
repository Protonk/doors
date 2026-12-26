import Doors.Arithmetic.Corner

/-!
The retry theorem in the original entrance frame. Coordinates of the center c
are integral; x and y are doubled corners. Distances are in quarter units.
The central geometric hypothesis is that the disk contains the origin.
-/
namespace Doors.Arithmetic

private theorem abs_bound {x : ℤ} {b : ℕ} (h : x^2 ≤ (b : ℤ)^2) :
    x.natAbs ≤ b := by
  rw [← Int.natAbs_sq] at h
  by_contra ht
  have h₁ : (x.natAbs : ℤ) ≥ (b : ℤ) + 1 := by omega
  nlinarith

private theorem abs_small {x : ℤ} {b : ℕ} (h : x^2 < ((b : ℤ)+1)^2) :
    x.natAbs ≤ b := by
  rw [← Int.natAbs_sq] at h
  by_contra ht
  have h₁ : (x.natAbs : ℤ) ≥ (b : ℤ) + 1 := by omega
  nlinarith

/-- A sufficient bound for separately representing one coordinate of the
center, one corner coordinate, and their difference. -/
theorem axis_bounds {m b : ℕ} {c x : ℤ} (hc : c^2 ≤ (m : ℤ))
    (hd : (x-2*c)^2 ≤ 4*(m : ℤ)+2) (hb : 16*(m+1) ≤ b^2) :
    x.natAbs ≤ b ∧ (2*c).natAbs ≤ b ∧ (x-2*c).natAbs ≤ b := by
  have hb' : 16*((m : ℤ)+1) ≤ (b : ℤ)^2 := by exact_mod_cast hb
  refine ⟨abs_bound ?_, abs_bound ?_, abs_bound ?_⟩
  · nlinarith [sq_nonneg (x-4*c)]
  · nlinarith
  · nlinarith

theorem subtraction_exact {p : ℕ} {c x : ℤ} (hp : 1 ≤ p)
    (h : x.natAbs ≤ 2^p ∧ (2*c).natAbs ≤ 2^p ∧ (x-2*c).natAbs ≤ 2^p) :
    sub p (input p x) (input p (2*c)) = ⟨x-2*c,x-2*c⟩ := by
  rw [input_exact hp (fits_small hp h.1), input_exact hp (fits_small hp h.2.1),
    sub_single, input_exact hp (fits_small hp h.2.2)]

/-- At this precision every intermediate result in the distance calculation
is exact, including the original separate conversions. -/
theorem wide_exact {m p : ℕ} {cx cy x y : ℤ} (hp : 1 ≤ p) (hw : 4*(m+1) ≤ 2^p)
    (horigin : cx^2 + cy^2 ≤ (m : ℤ))
    (hd : dist4 cx cy x y ≤ 4*(m : ℤ)+2) :
    distanceBounds p cx cy x y = ⟨dist4 cx cy x y, dist4 cx cy x y⟩ := by
  have hsq : 16*(m+1) ≤ (2^p)^2 := by nlinarith
  have hcx : cx^2 ≤ (m : ℤ) := by nlinarith [sq_nonneg cy]
  have hcy : cy^2 ≤ (m : ℤ) := by nlinarith [sq_nonneg cx]
  have hdx := sq_nonneg (x-2*cx)
  have hdy := sq_nonneg (y-2*cy)
  unfold dist4 at hd
  have hx := subtraction_exact hp (axis_bounds hcx (x:=x) (by omega) hsq)
  have hy := subtraction_exact hp (axis_bounds hcy (x:=y) (by omega) hsq)
  simp only [distanceBounds, hx, hy, mul_single]
  rw [input_exact hp (fits_small hp (by omega)), input_exact hp (fits_small hp (by omega)),
    add_single, input_exact hp (fits_small hp (by omega))]
  rfl

theorem wide_less {m p : ℕ} {cx cy x y : ℤ} (hp : 1 ≤ p) (hw : 4*(m+1) ≤ 2^p)
    (horigin : cx^2 + cy^2 ≤ (m : ℤ))
    (hd : dist4 cx cy x y ≤ 4*(m : ℤ)+2) :
    attempt p m cx cy x y = .less := by
  rw [attempt_less_iff, wide_exact hp hw horigin hd, cutoff_exact hp (by omega)]
  dsimp only
  omega

theorem doubled_less {m : ℕ} {cx cy x y : ℤ} (horigin : cx^2 + cy^2 ≤ (m : ℤ))
    (hd : dist4 cx cy x y ≤ 4*(m : ℤ)+2) :
    attempt (2*precision m) m cx cy x y = .less := by
  have hp := precision_min m
  apply wide_less (by omega) _ horigin hd
  calc
    4*(m+1) ≤ 4*2^precision m := Nat.mul_le_mul_left _ (precision_upper m)
    _ = 2^(2+precision m) := by rw [pow_add]; rfl
    _ ≤ 2^(2*precision m) := Nat.pow_le_pow_right (by decide) (by omega)

theorem extra_two_less {m : ℕ} {cx cy x y : ℤ} (horigin : cx^2 + cy^2 ≤ (m : ℤ))
    (hd : dist4 cx cy x y ≤ 4*(m : ℤ)+2) :
    attempt (precision m + 2) m cx cy x y = .less := by
  apply wide_less (by omega) _ horigin hd
  rw [pow_add]
  have := precision_upper m
  omega

/-- For even m, the parity constraint leaves room to round two interior
component squares up by three quarter-units each. -/
theorem interior_gap {m : ℕ} {cx cy x y : ℤ} (hm : m % 2 = 0)
    (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hd : dist4 cx cy x y < 4*(m : ℤ)+2) :
    dist4 cx cy x y ≤ 4*(m : ℤ)-6 := by
  have := dist4_mod (cx := cx) (cy := cy) hx hy
  omega

private theorem interior_axis {m : ℕ} {c x : ℤ} (hm : m % 2 = 0)
    (hc : c^2 ≤ (m : ℤ)) (hd : (x-2*c)^2 ≤ 4*(m : ℤ)-6) :
    sub (precision m) (input (precision m) x) (input (precision m) (2*c)) =
    ⟨x-2*c,x-2*c⟩ := by
  have hp := precision_min m
  have hu := precision_upper m
  apply subtraction_exact (by omega)
  by_cases hbig : 4 ≤ precision m
  · have hb : 16 ≤ 2 ^ precision m := Nat.pow_le_pow_right (n := 2) (i := 4) (by decide) hbig
    apply axis_bounds hc (by omega)
    nlinarith
  have hs : 2 ^ precision m ≤ 8 := Nat.pow_le_pow_right (by decide) (show precision m ≤ 3 by omega)
  have hpos := sq_nonneg (x-2*c)
  by_cases ht : m = 2
  · have hc' := abs_small (x := c) (b := 1) (by norm_num; omega)
    have hd' := abs_small (x := x-2*c) (b := 1) (by norm_num; omega)
    have hb : 4 ≤ 2 ^ precision m := Nat.pow_le_pow_right (n := 2) (i := 2) (by decide) hp
    omega
  · have hc' := abs_small (x := c) (b := 2) (by norm_num; omega)
    have hd' := abs_small (x := x-2*c) (b := 4) (by norm_num; omega)
    have hsmall : precision m = 3 := by
      by_contra heq
      rw [show precision m = 2 by omega] at hu
      omega
    rw [hsmall]
    omega

theorem square_up {p m : ℕ} {d : ℤ} (hp : 1 ≤ p) (h : d % 2 = 1)
    (hu : m < 2^p) (hd : d^2 ≤ 4*(m : ℤ)+1) :
    up p (d^2) ≤ d^2 + 3 := by
  have := odd_square h
  have := sq_nonneg d
  apply up_le hp _ (by omega)
  rw [show d^2+3 = 4*((d^2+3)/4) by omega]
  exact fits_quad hp (by omega)

theorem interior_less {m : ℕ} {cx cy x y : ℤ} (hm : m % 2 = 0)
    (horigin : cx^2 + cy^2 ≤ (m : ℤ)) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hd : dist4 cx cy x y < 4*(m : ℤ)+2) :
    attempt (precision m) m cx cy x y = .less := by
  have hp : 1 ≤ precision m := le_trans (by decide) (precision_min m)
  have hu := precision_upper m
  have gap := interior_gap hm hx hy hd
  have hcx : cx^2 ≤ (m : ℤ) := by nlinarith [sq_nonneg cy]
  have hcy : cy^2 ≤ (m : ℤ) := by nlinarith [sq_nonneg cx]
  unfold dist4 at gap
  have := sq_nonneg (x-2*cx)
  have := sq_nonneg (y-2*cy)
  have hdx : (x-2*cx)^2 ≤ 4*(m : ℤ)-6 := by omega
  have hdy : (y-2*cy)^2 ≤ 4*(m : ℤ)-6 := by omega
  have sx := square_up hp (by omega) hu (by omega : (x-2*cx)^2 ≤ 4*(m : ℤ)+1)
  have sy := square_up hp (by omega) hu (by omega : (y-2*cy)^2 ≤ 4*(m : ℤ)+1)
  rw [attempt_less_iff, cutoff_exact hp hu]
  simp only [distanceBounds, interior_axis hm hcx hdx, interior_axis hm hcy hdy, mul_single]
  simp only [add, input]
  have cap : Fits (precision m) (4*(m : ℤ)) := fits_quad hp (by omega)
  exact lt_of_le_of_lt (up_le hp cap (by omega)) (by omega)

/-- In this binade no representable upper bound of a rim distance
can separate that distance from the tested cutoff. -/
theorem rim_obstruction {m : ℕ} {u : ℤ} (hm : 2 ≤ m)
    (hf : Fits (precision m) u) (hu : 4*(m : ℤ)+2 ≤ u) :
    4*((m : ℤ)+1) ≤ u := by
  obtain ⟨k,hd,hk⟩ := hf
  have hp := precision_lower hm
  have hk' : 2 ≤ k := by
    by_contra h
    have := Nat.pow_le_pow_right (n := 2) (by decide)
      (show precision m + k ≤ precision m + 1 by omega)
    rw [pow_succ] at this
    omega
  have hdiv : (4 : ℤ) ∣ u := dvd_trans (pow_dvd_pow (2 : ℤ) hk') hd
  omega

theorem rim_unresolved {m : ℕ} {cx cy x y : ℤ} (hm : 2 ≤ m)
    (hd : dist4 cx cy x y = 4*(m : ℤ)+2) :
    attempt (precision m) m cx cy x y = .unresolved := by
  have hp : 1 ≤ precision m := le_trans (by decide) (precision_min m)
  have hu := precision_upper m
  have bound := distanceBounds_holds (precision m) cx cy x y
  apply compareBounds_touch bound (input_holds _ _) (by omega)
  apply le_trans (down_le _ _)
  apply rim_obstruction hm (up_fits hp _)
  rw [← hd]
  exact bound.2

/-- The prescribed two passes certify every covered odd corner under the
origin constraint. Exactly noninitial rim contacts require a second attempt. -/
theorem verify_eq {m : ℕ} {cx cy x y : ℤ} (hm : m % 2 = 0)
    (horigin : cx^2 + cy^2 ≤ (m : ℤ)) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hd : dist4 cx cy x y ≤ 4*(m : ℤ)+2) :
    verify m cx cy x y = some (decide (0 < m ∧ dist4 cx cy x y = 4*(m : ℤ)+2)) := by
  unfold verify verifyAt
  by_cases hzero : m = 0
  · subst m
    have ha := wide_less (p := precision 0) (by decide) (by decide) horigin hd
    simp [ha]
  rcases lt_or_eq_of_le hd with hinside | hrim
  · have ha := interior_less hm horigin hx hy hinside
    simp [ha, hinside.ne]
  · have hpos : 0 < m := by omega
    have ha := rim_unresolved (by omega : 2 ≤ m) hrim
    have hb := doubled_less horigin hrim.le
    simp [ha, hb, hpos, hrim]

/-- Containment matters. Even m, the origin bound and odd corner coordinates
alone permit an unresolved comparison followed by a certified rejection.
The distance interval in physical units is [3,8], with cutoff 3. -/
theorem outside_rejected :
    (distanceBounds 2 0 1 (-3) 5).lo = 12 ∧
    (distanceBounds 2 0 1 (-3) 5).hi = 32 ∧
    attempt 2 2 0 1 (-3) 5 = .unresolved ∧
    attempt 4 2 0 1 (-3) 5 = .greater ∧
    verify 2 0 1 (-3) 5 = none := by decide

end Doors.Arithmetic
