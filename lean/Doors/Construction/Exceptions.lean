import Doors.Construction.Write

namespace Doors.Certificate

open Arithmetic

/-- Small portion of Beukers, On the generalized Ramanujan–Nagell
equation I, Corollary 2, with D = -d. An explicit external hypothesis. -/
def BeukersBound : Prop :=
  ∀ x d n : ℕ, 0 < x → 0 < d → d < 64 → 0 < n → x^2+d = 2^n → n < 30

/-- There are only three offsets because u is 3 modulo 4. -/
theorem obstruction (j : ℕ) (h : visible j = false) :
    ∃ d : ℕ, (d = 15 ∨ d = 31 ∨ d = 47) ∧
      (2*u j+1)^2+d = 2^(precision (radius j)+1) := by
  have hm : 68 ≤ radius j := by
    unfold radius u
    nlinarith
  have hp : 3 ≤ precision (radius j) := by
    have hi := precision_upper (radius j)
    by_contra he
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show precision (radius j) ≤ 2 by omega)
    omega
  have div : 8 ∣ 2^precision (radius j) :=
    dvd_trans (by decide : 8 ∣ 2^3) (pow_dvd_pow 2 hp)
  have mul : 4 ∣ u j ^ 2 + u j := by
    rw [show u j ^ 2 + u j = u j * (u j + 1) by ring]
    exact dvd_mul_of_dvd_right (by unfold u; omega) _
  have lim := precision_lower (show 2 ≤ radius j by omega)
  have eq : radius j = u j ^ 2 + u j + 12 := rfl
  simp only [visible,decide_eq_false_iff_not] at h
  have id : (2*u j+1)^2 = 4*(u j ^ 2 + u j)+1 := by ring
  rw [pow_succ 2]
  have ha : 2 * 2^precision (radius j) = (2*u j+1)^2+15 ∨
      2 * 2^precision (radius j) = (2*u j+1)^2+31 ∨
      2 * 2^precision (radius j) = (2*u j+1)^2+47 := by omega
  rcases ha with h|h|h
  · exact ⟨15,.inl rfl,by omega⟩
  · exact ⟨31,.inr (.inl rfl),by omega⟩
  · exact ⟨47,.inr (.inr rfl),by omega⟩

private def misses (n d : ℕ) : Bool :=
  let x := Nat.sqrt (2^n-d)
  decide (x < 23 ∨ x^2+d ≠ 2^n)

private theorem checked :
    ∀ n : Fin 30, (misses n.val 15 && misses n.val 31 && misses n.val 47) = true := by
  decide +kernel

theorem large_exponent {j : ℕ} (hj : 0 < j) (he : visible j = false) :
    30 ≤ precision (radius j)+1 := by
  obtain ⟨d,hd,eq⟩ := obstruction j he
  by_contra! hn
  have test := checked ⟨_,hn⟩
  simp only [Bool.and_eq_true] at test
  have h : misses (precision (radius j)+1) d = true := by
    rcases hd with rfl|rfl|rfl
    · exact test.1.1
    · exact test.1.2
    · exact test.2
  have hx : 23 ≤ 2*u j+1 := by unfold u; omega
  simp [misses, ← eq, Nat.sqrt_eq', hx.not_gt] at h

theorem visible_iff (bound : BeukersBound) (j : ℕ) :
    visible j = true ↔ 0 < j := by
  by_cases hj : j = 0
  · subst j; decide
  refine iff_of_true ?_ (by omega)
  by_contra! hn
  have h := Bool.eq_false_iff.mpr hn
  obtain ⟨d,hd,eq⟩ := obstruction j h
  exact (large_exponent (by omega) h).not_gt (bound _ _ _ (by omega) (by omega)
    (by omega) (by omega) eq)

end Doors.Certificate
