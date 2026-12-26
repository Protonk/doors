import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The inputs are dyadics on a known grid. Coordinates use half units; products,
sums and cutoffs use quarter units. A power-of-two rescaling shifts exponents
and leaves significands unchanged. No overflow, subnormals, or exponent limits.
-/

namespace Doors.Arithmetic

/-- The p-bit grid through an integer z, discarding low bits only if necessary. -/
def shift (p : ℕ) (z : ℤ) : ℕ := z.natAbs.log2 + 1 - p

def unit (p : ℕ) (z : ℤ) : ℤ := 2 ^ shift p z

/-- Finite binary significand with at most p significant bits in current units. -/
def Fits (p : ℕ) (z : ℤ) : Prop :=
  ∃ k : ℕ, (2 : ℤ) ^ k ∣ z ∧ z.natAbs < 2 ^ (p + k)

/-- Integer division by a positive divisor in Lean rounds toward minus infinity. -/
def down (p : ℕ) (z : ℤ) : ℤ := unit p z * (z / unit p z)
def up (p : ℕ) (z : ℤ) : ℤ := -down p (-z)

theorem unit_pos (p : ℕ) (z : ℤ) : 0 < unit p z := by
  exact Int.pow_pos (by decide)

theorem shift_le {z : ℤ} {p k : ℕ} (hp : 1 ≤ p)
    (h : z.natAbs < 2 ^ (p + k)) : shift p z ≤ k := by
  unfold shift
  by_cases hz : z.natAbs = 0
  · rw [hz, show Nat.log2 0 = 0 by decide]
    omega
  · have := (Nat.log2_lt hz).mpr h
    omega

theorem shift_bound (p : ℕ) (z : ℤ) :
    z.natAbs < 2 ^ (p + shift p z) := by
  by_cases h : z.natAbs = 0
  · rw [h]
    exact Nat.pow_pos (by decide)
  · apply (Nat.log2_lt h).mp
    unfold shift
    omega

theorem fits_of_le {p k : ℕ} {z : ℤ} (hp : 1 ≤ p)
    (hd : (2 : ℤ) ^ k ∣ z) (hz : z.natAbs ≤ 2 ^ (p + k)) : Fits p z := by
  rcases lt_or_eq_of_le hz with h | h
  · exact ⟨k, hd, h⟩
  refine ⟨p+k, ?_, ?_⟩
  · have he : (z.natAbs : ℤ) = 2^(p+k) := by exact_mod_cast h
    have : z = 2^(p+k) ∨ z = -(2^(p+k)) := by omega
    rcases this with rfl | rfl <;> simp [Int.dvd_neg]
  · rw [h]
    apply Nat.pow_lt_pow_right (by decide)
    omega

theorem fits_small {p : ℕ} {z : ℤ} (hp : 1 ≤ p)
    (hz : z.natAbs ≤ 2 ^ p) : Fits p z :=
  fits_of_le (k := 0) hp (by simp) hz

theorem Fits.neg {p : ℕ} {z : ℤ} (h : Fits p z) : Fits p (-z) := by
  obtain ⟨k, hd, hz⟩ := h
  exact ⟨k, Int.dvd_neg.mpr hd, by simpa⟩

theorem down_le (p : ℕ) (z : ℤ) : down p z ≤ z := by
  rw [down, Int.mul_comm]
  exact Int.ediv_mul_le _ (unit_pos p z).ne'

theorem le_up (p : ℕ) (z : ℤ) : z ≤ up p z := by
  have := down_le p (-z)
  unfold up
  omega

theorem down_ge_grid {p : ℕ} {y z : ℤ} (hd : unit p z ∣ y) (h : y ≤ z) :
    y ≤ down p z := by
  obtain ⟨k,rfl⟩ := hd
  unfold down
  apply Int.mul_le_mul_of_nonneg_left _ (unit_pos p z).le
  apply (Int.le_ediv_iff_mul_le (unit_pos p z)).mpr
  rwa [Int.mul_comm]

theorem down_ge {p : ℕ} {y z : ℤ} (hp : 1 ≤ p) (hy : Fits p y) (h : y ≤ z) :
    y ≤ down p z := by
  obtain ⟨k,hd,hy⟩ := hy
  by_cases hsmall : z.natAbs < 2 ^ (p+k)
  · exact down_ge_grid (dvd_trans (pow_dvd_pow 2 (shift_le hp hsmall)) hd) h
  · have hz : 0 < z := by omega
    have hlog := Nat.log2_self_le (n := z.natAbs) (by omega)
    have hk := (Nat.le_log2 (n := z.natAbs) (by omega)).mpr (le_of_not_gt hsmall)
    have ht := Nat.pow_le_pow_right (n := 2) (by decide) hk
    have hval : (2 : ℤ) ^ z.natAbs.log2 = ↑((2 : ℕ) ^ z.natAbs.log2) := by
      rw [Int.natCast_pow]
      rfl
    apply le_trans (b := (2 : ℤ)^z.natAbs.log2) (by omega)
    exact down_ge_grid (pow_dvd_pow 2 (by unfold shift; omega)) (by omega)

theorem up_le {p : ℕ} {y z : ℤ} (hp : 1 ≤ p) (hy : Fits p y) (h : z ≤ y) :
    up p z ≤ y := by
  have := down_ge (z := -z) hp hy.neg (by omega)
  unfold up
  omega

theorem down_fits {p : ℕ} (hp : 1 ≤ p) (z : ℤ) : Fits p (down p z) := by
  apply fits_of_le (z := down p z) (k := shift p z) hp (dvd_mul_right _ _)
  have hu := shift_bound p z
  have hval : (2 : ℤ) ^ (p + shift p z) = ↑((2 : ℕ) ^ (p + shift p z)) := by
    rw [Int.natCast_pow]
    rfl
  have hd : unit p z ∣ -((2 : ℤ) ^ (p + shift p z)) :=
    Int.dvd_neg.mpr (pow_dvd_pow _ (by omega))
  have := down_ge_grid hd (by omega)
  have := down_le p z
  omega

theorem up_fits {p : ℕ} (hp : 1 ≤ p) (z : ℤ) : Fits p (up p z) :=
  (down_fits hp (-z)).neg

/-- All dyadic competitors are allowed here, including those finer than the
chosen integer grid. The candidate n / 2^k lies at or below z. Clearing the
denominator avoids a rational-arithmetic implementation in the verifier. -/
theorem down_maximal_dyadic {p k : ℕ} {n z : ℤ} (hp : 1 ≤ p)
    (hn : Fits p n) (hz : n ≤ z*2^k) : n ≤ down p z * 2^k := by
  have hk : 0 < (2 : ℤ)^k := Int.pow_pos (by decide)
  by_cases hsmall : z.natAbs ≤ 2^p
  · exact hz.trans ((Int.mul_le_mul_right hk).mpr (down_ge hp (fits_small hp hsmall) le_rfl))
  obtain ⟨j, hd, hj⟩ := hn
  by_cases h : k ≤ j
  · obtain ⟨t, ht⟩ := dvd_trans (pow_dvd_pow (2 : ℤ) h) hd
    have hfit : Fits p t := by
      refine ⟨j-k, ?_, ?_⟩
      · obtain ⟨a, ha⟩ := hd
        rw [← Nat.add_sub_cancel' h, pow_add, mul_assoc, ht] at ha
        exact ⟨a, mul_left_cancel₀ hk.ne' ha⟩
      · rw [ht, Int.natAbs_mul, Int.natAbs_pow, show p+j=k+(p+(j-k)) by omega, pow_add] at hj
        exact (Nat.mul_lt_mul_left (Nat.pow_pos (by decide : 0 < 2))).mp hj
    rw [ht, mul_comm] at hz ⊢
    exact (Int.mul_le_mul_right hk).mpr (down_ge hp hfit ((Int.mul_le_mul_right hk).mp hz))
  · have hm : n.natAbs < 2^p * 2^k := by
      rw [← pow_add]
      exact hj.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    let b : ℤ := ↑((2 : ℕ)^p)
    have hn' : (n.natAbs : ℤ) < b*2^k := by unfold b; exact_mod_cast hm
    have hz' : -b ≤ z := by
      apply (Int.mul_le_mul_right hk).mp
      rw [neg_mul]
      omega
    have hb : b ≤ z := by unfold b at *; omega
    have hfit : Fits p b := fits_small hp (by unfold b; rw [Int.natAbs_natCast])
    exact le_trans (by omega) ((Int.mul_le_mul_right hk).mpr (down_ge hp hfit hb))

/-- Least outward upper bound among arbitrary finite p-significant-bit dyadics. -/
theorem up_minimal_dyadic {p k : ℕ} {n z : ℤ} (hp : 1 ≤ p)
    (hn : Fits p n) (hz : z*2^k ≤ n) : up p z * 2^k ≤ n := by
  have h := down_maximal_dyadic (z := -z) (k := k) hp hn.neg (by rw [neg_mul]; omega)
  rw [up, neg_mul]
  omega

end Doors.Arithmetic
