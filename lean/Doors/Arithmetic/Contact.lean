import Doors.Arithmetic.Certificate

namespace Doors.Arithmetic

variable {m : ℕ} {cx cy x y : ℤ}

theorem once_closed (hd : dist4 cx cy x y ≤ 4*(m:ℤ)+2) :
    Rule.closed.read m (once m cx cy x y) = some false := by
  have hp : 1 ≤ precision m := by have := precision_min m; omega
  have hu := precision_upper m
  have fit : Fits (precision m) (4*((m:ℤ)+1)) := fits_quad hp (by omega)
  have h := up_le hp fit (show dist4 cx cy x y ≤ 4*((m:ℤ)+1) by omega)
  exact if_pos (decide_eq_true h)

theorem once_strict (hm : m % 2 = 0) (hc : cx^2 + cy^2 ≤ (m:ℤ))
    (hx : x % 2 = 1) (hy : y % 2 = 1) (hd : dist4 cx cy x y ≤ 4*(m:ℤ)+2) :
    Rule.strict.read m (once m cx cy x y) = verify m cx cy x y := by
  have hp : 1 ≤ precision m := by have := precision_min m; omega
  have hu := precision_upper m
  have hfit : Fits (precision m) (4*(m:ℤ)) := fits_quad hp (by omega)
  rw [verify_eq hm hc hx hy hd]
  by_cases zero : m = 0
  · subst m
    have h := up_le (show 1 ≤ precision 0 by decide)
      (show Fits (precision 0) 2 from fits_small (by decide) (by decide))
      (show dist4 cx cy x y ≤ 2 by omega)
    simp [Rule.read, Rule.accept, once]
    omega
  rcases hd.lt_or_eq with lt|eq
  · have := interior_gap hm hx hy lt
    have h := up_le hp hfit (show dist4 cx cy x y ≤ 4*(m:ℤ) by omega)
    rw [Rule.read,Rule.of_strict Rule.strict (show (once m cx cy x y).first < 4*((m:ℤ)+1)
      from lt_of_le_of_lt h (by omega))]
    simp [lt.ne]
  have h := rim_obstruction (m:=m) (by omega) (up_fits hp (dist4 cx cy x y))
    (eq ▸ le_up _ _ : 4*(m:ℤ)+2 ≤ up (precision m) (dist4 cx cy x y))
  have hq : 4*(m+1) ≤ 2^(2*precision m) := by
    have := Nat.pow_le_pow_right (n:=2) (i:=2+precision m)
      (by decide) (show 2+precision m ≤ 2*precision m by have := precision_min m; omega)
    rw [pow_add] at this
    omega
  have hpass := up_le (show 1 ≤ 2*precision m by omega)
    (fits_small (z:=4*(m:ℤ)+2) (by omega) (by omega)) hd
  have h₁ : ¬ up (precision m) (dist4 cx cy x y) < 4*((m:ℤ)+1) := by omega
  have h₂ : up (2*precision m) (dist4 cx cy x y) < 4*((m:ℤ)+1) := by omega
  have no : Rule.strict.accept m (once m cx cy x y).first ≠ true := mt decide_eq_true_iff.mp h₁
  have yes : Rule.strict.accept m (once m cx cy x y).second = true := decide_eq_true h₂
  rw [Rule.read,if_neg no,if_pos yes]
  simp [eq,show 0 < m by omega]

/-- A large component forces rounding to a multiple of four quarter units.
A smaller one costs at most one quarter unit. -/
private theorem low_square {p : ℕ} {d : ℤ} (hp : 1 ≤ p) (h : d % 2 = 1)
    (small : d^2 < 2*((2^p:ℕ):ℤ)) : up p (d^2) ≤ d^2+1 := by
  have := odd_square h
  have := sq_nonneg d
  apply up_le hp _ (by omega)
  apply fits_of_le (k:=1) hp (by norm_num; omega)
  rw [pow_succ (2:ℕ) p]
  omega

private theorem high_square {p : ℕ} {d : ℤ} (hp : 1 ≤ p) (h : d % 2 = 1)
    (large : 2*((2^p:ℕ):ℤ) ≤ d^2) : d^2+3 ≤ up p (d^2) := by
  have := odd_square h
  have hx := le_up p (d^2)
  have := fits_multiple_four (up_fits hp _) (large.trans hx)
  omega

def largeAxis (m : ℕ) (cx cy x y : ℤ) : Prop :=
  2*((2^precision m:ℕ):ℤ) ≤ max ((x-2*cx)^2) ((y-2*cy)^2)

instance (m : ℕ) (cx cy x y : ℤ) : Decidable (largeAxis m cx cy x y) :=
  by unfold largeAxis; infer_instance

private theorem component_form (big : 4 ≤ precision m)
    (hc : cx^2 + cy^2 ≤ (m:ℤ)) (hd : dist4 cx cy x y ≤ 4*(m:ℤ)+2) :
    (evidence m cx cy x y).first =
      up (precision m) (up (precision m) ((x-2*cx)^2) + up (precision m) ((y-2*cy)^2)) := by
  have hu := precision_upper m
  have hh : 16 ≤ 2^precision m := Nat.pow_le_pow_right (n:=2) (i:=4) (by decide) big
  have hb : 16*(m+1) ≤ (2^precision m)^2 := by nlinarith
  have hcx : cx^2 ≤ (m:ℤ) := by nlinarith [sq_nonneg cy]
  have hcy : cy^2 ≤ (m:ℤ) := by nlinarith [sq_nonneg cx]
  unfold dist4 at hd
  have := sq_nonneg (x-2*cx)
  have := sq_nonneg (y-2*cy)
  have ex := subtraction_exact (p:=precision m) (by omega) (axis_bounds hcx (x:=x) (by omega) hb)
  have ey := subtraction_exact (p:=precision m) (by omega) (axis_bounds hcy (x:=y) (by omega) hb)
  simp only [evidence,distanceBounds,ex,ey,mul_single]
  rfl

/-- No first-pass uncertainty survives the wide certificate at p ≥ 4. -/
theorem wide_first (big : 4 ≤ precision m) (hm : m % 2 = 0)
    (hc : cx^2 + cy^2 ≤ (m:ℤ)) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hd : dist4 cx cy x y ≤ 4*(m:ℤ)+2) :
    Rule.wide.read m (evidence m cx cy x y) = some false := by
  have hp : 1 ≤ precision m := by omega
  have hu := precision_upper m
  have he : 2 ∣ 2^precision m := dvd_pow_self _ (by omega)
  have hfit : Fits (precision m) (4*((m:ℤ)+2)) := fits_quad hp (by omega)
  apply if_pos
  rw [component_form big hc hd]
  apply decide_eq_true
  apply up_le hp hfit
  have dx := odd_square (show (x-2*cx)%2 = 1 by omega)
  have dy := odd_square (show (y-2*cy)%2 = 1 by omega)
  have := sq_nonneg (x-2*cx)
  have := sq_nonneg (y-2*cy)
  unfold dist4 at hd
  have := square_up (d:=x-2*cx) hp (by omega) hu (by omega)
  have := square_up (d:=y-2*cy) hp (by omega) hu (by omega)
  omega

/-- The closed test sees exactly contacts whose larger squared component
reaches the lower edge of the binade containing m. -/
theorem closed_contact (big : 4 ≤ precision m) (hm : m % 2 = 0)
    (hc : cx^2 + cy^2 ≤ (m:ℤ)) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hd : dist4 cx cy x y ≤ 4*(m:ℤ)+2) :
    Rule.closed.read m (evidence m cx cy x y) =
      some (decide (dist4 cx cy x y = 4*(m:ℤ)+2 ∧ largeAxis m cx cy x y)) := by
  rw [Rule.read,Rule.of_strict _ (fine_pass hc hd),if_pos rfl]
  rcases hd.lt_or_eq with lt|eq
  · have h := attempt_less_iff.mp (interior_less hm hc hx hy lt)
    have f : (evidence m cx cy x y).first < 4*((m:ℤ)+1) := lt_of_lt_of_le h (down_le _ _)
    rw [Rule.of_strict Rule.closed f]
    simp [lt.ne]
  rw [component_form big hc eq.le]
  have hp : 1 ≤ precision m := by omega
  have hu := precision_upper m
  have hx' : (x-2*cx)%2 = 1 := by omega
  have hy' : (y-2*cy)%2 = 1 := by omega
  have total := eq
  unfold dist4 at total
  by_cases h : largeAxis m cx cy x y
  · have bad : ¬ Rule.closed.accept m
        (up (precision m) (up (precision m) ((x-2*cx)^2) + up (precision m) ((y-2*cy)^2))) = true := by
      intro pass
      have hh := le_trans (le_up _ _) (of_decide_eq_true pass :
        up (precision m) (up (precision m) ((x-2*cx)^2) + up (precision m) ((y-2*cy)^2)) ≤
        4*((m:ℤ)+1))
      rcases le_max_iff.mp h with a|a
      · have := high_square hp hx' a
        have := le_up (precision m) ((y-2*cy)^2)
        omega
      · have := high_square hp hy' a
        have := le_up (precision m) ((x-2*cx)^2)
        omega
    rw [if_neg bad]
    simp [h,eq]
  · have hxy := max_lt_iff.mp (lt_of_not_ge h)
    have := low_square hp hx' hxy.1
    have := low_square hp hy' hxy.2
    have fit : Fits (precision m) (4*((m:ℤ)+1)) := fits_quad hp (by omega)
    have pass : Rule.closed.accept m
        (up (precision m) (up (precision m) ((x-2*cx)^2) + up (precision m) ((y-2*cy)^2))) = true :=
      decide_eq_true (up_le hp fit (by omega))
    rw [if_pos pass]
    simp [h]

end Doors.Arithmetic
