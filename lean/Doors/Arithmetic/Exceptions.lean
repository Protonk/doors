import Doors.Arithmetic.Retry

/-!
One additional bit of precision in the older Cantor detours. The calculation
of the loss criterion is unconditional. Only the classification of all its
solutions uses the external number-theoretic hypothesis below.
-/

namespace Doors.Arithmetic.Exceptions

/-- For visit 13+4(i−1), the one-based index i corresponds to t=i+1. -/
def m (t : ℕ) := t^2+t+2
def floorBinade (u : ℕ) := 2 ^ (precision u - 1)
def erased (i : ℕ) : Prop := m (i+1) = floorBinade (m (i+1))

private theorem even_fits {p : ℕ} {z : ℤ}
    (hp : 1 ≤ p) (hz : z % 2 = 0) (hb : z.natAbs ≤ 2^p*2) : Fits p z :=
  fits_of_le (k:=1) hp (by norm_num; omega) (by rw [pow_succ]; exact hb)

private theorem even_large {p : ℕ} {z : ℤ} (hfit : Fits p z)
    (hz : ((2^p : ℕ) : ℤ) ≤ z) : z % 2 = 0 := by
  obtain ⟨k, hd, ht⟩ := hfit
  cases k with
  | zero => rw [Nat.add_zero] at ht; omega
  | succ k =>
    have : (2 : ℤ) ∣ z := dvd_trans (pow_dvd_pow (2 : ℤ) (show 1 ≤ k+1 by omega)) hd
    omega

private theorem binade {u : ℕ} (h : 8 ≤ u) :
    4 ≤ precision u ∧ 8 ≤ floorBinade u ∧ floorBinade u % 2 = 0 ∧
    floorBinade u ≤ u ∧ u < 2*floorBinade u ∧ 2^(precision u+1) = 4*floorBinade u := by
  have hp : 4 ≤ precision u := by
    have := (Nat.le_log2 (n:=u) (k:=3) (by omega)).mpr h
    unfold precision
    omega
  have hsize : 8 ≤ floorBinade u :=
    Nat.pow_le_pow_right (n:=2) (i:=3) (by decide) (by omega)
  have he : 2^precision u = floorBinade u * 2 := by
    unfold floorBinade
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hupper := precision_upper u
  have hlower := precision_lower (by omega : 2 ≤ u)
  have heven : floorBinade u % 2 = 0 := by
    have e : precision u - 1 = precision u - 2 + 1 := by omega
    unfold floorBinade
    rw [e, pow_succ]
    omega
  rw [pow_succ]
  omega

/-- An interior corner still passes after both directed roundings. -/
private theorem upper_test {p u : ℕ} {a b : ℤ} (hp : 1 ≤ p)
    (hwidth : 2*(u+1) ≤ 2^p)
    (ha : a % 2 = 1) (ha0 : 0 ≤ a) (hb : 0 < b)
    (hd : a+b ≤ 4*(u : ℤ)) :
    up p (up p a + b) < 4*((u : ℤ)+1) := by
  have hf := even_fits (p:=p) (z:=a+1) hp (by omega) (by omega)
  have hsum := up_le hp hf (by omega : a ≤ a+1)
  have hfinal := even_fits (p:=p) (z:=4*(u : ℤ)+2) hp (by omega) (by omega)
  exact lt_of_le_of_lt (up_le hp hfinal (by omega)) (by omega)

/-- At the outer east corner, whether the odd horizontal product loses
a bit at the first rounding determines the final comparison. -/
private theorem upper_rim {p u : ℕ} {a : ℤ} (hp : 1 ≤ p)
    (hwidth : 2*(u+1) ≤ 2^p) (hu : 8 ≤ u)
    (ha : a + 9 = 4*(u : ℤ)+2) :
    up p (up p a + 9) < 4*((u : ℤ)+1) ↔ a < ((2^p : ℕ) : ℤ) := by
  constructor
  · intro h
    by_contra he
    have ha' := le_up p a
    have hev := even_large (up_fits hp a) (by omega)
    have := le_up p (up p a + 9)
    have := even_large (up_fits hp (up p a + 9)) (by omega)
    omega
  · intro h
    have hf := fits_small (z:=a) hp (by omega)
    have hd := even_fits (p:=p) (z:=a+9) hp (by omega) (by omega)
    have hu' := up_le hp hf (le_refl a)
    exact lt_of_le_of_lt (up_le hp hd (by omega)) (by omega)

private theorem detour {t : ℕ} (ht : 2 ≤ t) {x y : ℤ}
    (hx : x = 4*(t : ℤ)-1 ∨ x = 4*(t : ℤ)+1)
    (hy : y = -1 ∨ y = 1 ∨ y = 3 ∨ y = 5) :
    (dist4 t 1 x y ≤ 4*(m t : ℤ) ∧ ¬ (x = 4*(t : ℤ)+1 ∧ (y = -1 ∨ y = 5))) ∨
    (dist4 t 1 x y = 4*(m t : ℤ)+2 ∧ x = 4*(t : ℤ)+1 ∧ (y = -1 ∨ y = 5)) := by
  have h := show (2 : ℤ) ≤ t by exact_mod_cast ht
  unfold dist4 m
  push_cast
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  all_goals first | (left; exact ⟨by nlinarith,by omega⟩) | (right; exact ⟨by ring,by omega⟩)

private theorem more_bits {t : ℕ} (ht : 2 ≤ t) :
    8 ≤ m t ∧ m t % 2 = 0 ∧ 4*t+1 ≤ 2*(m t+1) := by
  unfold m
  have h : t = 2*(t/2) ∨ t = 2*(t/2)+1 := by omega
  refine ⟨by nlinarith, ?_, by nlinarith⟩
  rcases h with h | h <;> rw [h] <;> ring_nf <;> omega

private theorem passes_iff {t : ℕ} (ht : 2 ≤ t) {x y : ℤ}
    (hx : x = 4*(t : ℤ)-1 ∨ x = 4*(t : ℤ)+1)
    (hy : y = -1 ∨ y = 1 ∨ y = 3 ∨ y = 5) :
    attempt (precision (m t)+1) (m t) t 1 x y = .less ↔
      ¬ (m t ≠ floorBinade (m t) ∧ x = 4*(t : ℤ)+1 ∧ (y = -1 ∨ y = 5)) := by
  obtain ⟨hm,hev,hx'⟩ := more_bits ht
  obtain ⟨hp,hb,hb2,hbu,hub,hq⟩ := binade hm
  let p := precision (m t)+1
  have hp' : 1 ≤ p := by unfold p; omega
  have hw : 2*(m t+1) ≤ 2^p := by unfold p; omega
  have hdx := subtraction_exact (x:=x) (c:=t) hp' (by omega)
  have hdy := subtraction_exact (x:=y) (c:=1) hp' (by omega)
  have hy' : (y-2*1)^2 = 1 ∨ (y-2*1)^2 = 9 := by
    rcases hy with rfl | rfl | rfl | rfl <;> decide
  have hyf := input_exact hp' (fits_small (z:=(y-2*1)^2) hp' (by omega))
  change attempt p (m t) t 1 x y = .less ↔ _
  rw [attempt_less_iff, cutoff_exact hp' (by omega)]
  simp only [distanceBounds, hdx, hdy, mul_single, hyf]
  change up p (up p ((x - 2*t)^2)+(y-2*1)^2) < 4*((m t : ℤ)+1) ↔ _
  rcases detour ht hx hy with ⟨h,hr⟩ | ⟨h,he,hf⟩
  · have ho := odd_square (z:=x-2*t) (by omega)
    have hs := upper_test hp' hw (a:=(x-2*t)^2) (b:=(y-2*1)^2)
      (by omega) (sq_nonneg _) (by omega) h
    exact iff_of_true hs (by omega)
  · have hn : (y-2*1)^2 = 9 := by rcases hf with rfl | rfl <;> decide
    unfold dist4 at h
    rw [hn] at h ⊢
    rw [upper_rim hp' hw hm h]
    unfold p
    omega

private theorem from_tests {p u : ℕ} {cx cy x y : ℤ} {P : Prop} [Decidable P]
    (hd : dist4 cx cy x y ≤ 4*(u : ℤ)+2)
    (second : attempt (2*p) u cx cy x y = .less)
    (passes : attempt p u cx cy x y = .less ↔ ¬P) :
    verifyAt p u cx cy x y = some (decide P) := by
  have retry (h : P) : attempt p u cx cy x y = .unresolved := by
    have ha := mt passes.mp (not_not_intro h)
    rw [attempt_less_iff] at ha
    exact compareBounds_touch (distanceBounds_holds p cx cy x y)
      (input_holds p (4*((u : ℤ)+1))) (by omega) (le_of_not_gt ha)
  unfold verifyAt
  rw [second]
  generalize attempt p u cx cy x y = a at passes retry ⊢
  by_cases h : P
  · rw [decide_eq_true h, retry h]
    rfl
  · rw [decide_eq_false h, passes.mpr h]

/-- The first check at one additional bit sees only the outer east
corner. Even that retry vanishes at a binade boundary. -/
theorem extra_bit {t : ℕ} (ht : 2 ≤ t) {x y : ℤ}
    (hx : x = 4*(t : ℤ)-1 ∨ x = 4*(t : ℤ)+1)
    (hy : y = -1 ∨ y = 1 ∨ y = 3 ∨ y = 5) :
    verifyAt (precision (m t)+1) (m t) t 1 x y =
      some (decide (m t ≠ floorBinade (m t) ∧ x = 4*(t : ℤ)+1 ∧ (y = -1 ∨ y = 5))) := by
  have hc : (t : ℤ)^2 + (1 : ℤ)^2 ≤ (m t : ℤ) := by unfold m; push_cast; nlinarith
  have hd : dist4 t 1 x y ≤ 4*(m t : ℤ)+2 := by
    rcases detour ht hx hy with h | h <;> omega
  have hp := precision_min (m t)
  have second : attempt (2*(precision (m t)+1)) (m t) t 1 x y = .less := by
    apply wide_less (by omega) _ hc hd
    have := precision_upper (m t)
    calc
      4*(m t+1) ≤ 4*2^precision (m t) := by omega
      _ = 2^(2+precision (m t)) := by rw [pow_add]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  exact from_tests hd second (passes_iff ht hx hy)

/-- Both detours give precisely four first-pass successes at the one-based
index i. Quantifying over these eight corners tests both bit values. -/
def silentAt (i : ℕ) : Prop :=
  let t := i+1
  ∀ x y : ℤ, (x = 4*(t : ℤ)-1 ∨ x = 4*(t : ℤ)+1) →
    (y = -1 ∨ y = 1 ∨ y = 3 ∨ y = 5) →
    verifyAt (precision (m t)+1) (m t) t 1 x y = some false

theorem silent_iff_erased {i : ℕ} (hi : 1 ≤ i) : silentAt i ↔ erased i := by
  have ht : 2 ≤ i+1 := by omega
  unfold silentAt erased
  dsimp only
  constructor
  · intro h
    have hx : 4*((i+1 : ℕ) : ℤ)+1 = 4*((i+1 : ℕ) : ℤ)-1 ∨
        4*((i+1 : ℕ) : ℤ)+1 = 4*((i+1 : ℕ) : ℤ)+1 := Or.inr rfl
    have hy : (-1 : ℤ) = -1 ∨ (-1 : ℤ) = 1 ∨ (-1 : ℤ) = 3 ∨ (-1 : ℤ) = 5 := Or.inl rfl
    have h' := h _ _ hx hy
    rw [extra_bit ht hx hy] at h'
    simpa using h'
  · intro h x y hx hy
    rw [extra_bit ht hx hy]
    rw [decide_eq_false (fun ⟨hn,_⟩ => hn h)]

/-- The independent number-theoretic input, stated as a hypothesis.
The primary arithmetic recovery theorem has no such dependency. -/
def RamanujanNagell : Prop :=
  ∀ x n : ℕ, x^2 + 7 = 2^n → x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 11 ∨ x = 181

theorem silent_classification (hr : RamanujanNagell) {i : ℕ} (hi : 1 ≤ i) :
    silentAt i ↔ i = 1 ∨ i = 4 ∨ i = 89 := by
  rw [silent_iff_erased hi]
  constructor
  · intro h
    let t := i+1
    have he : (2*t+1)^2 + 7 = 2^(2+(precision (m t)-1)) := by
      rw [pow_add]
      change (2*t+1)^2 + 7 = 4*floorBinade (m t)
      rw [← (show m t = floorBinade (m t) from h)]
      unfold m
      ring
    have := hr _ _ he
    unfold t at *
    omega
  · rintro (rfl | rfl | rfl)
    · unfold erased; decide
    · unfold erased; decide
    · unfold erased; decide

/-- When the reverse calculation first reflects in exact arithmetic,
detour i appears at n+1-i. These are precisely the lengths at which the
two *index sets* of erased positions can intersect. -/
theorem shared_erasure (hr : RamanujanNagell) (n : ℕ) :
    (∃ i, 1 ≤ i ∧ i ≤ n ∧ silentAt i ∧ silentAt (n+1-i)) ↔
    n = 1 ∨ n = 4 ∨ n = 7 ∨ n = 89 ∨ n = 92 ∨ n = 177 := by
  constructor
  · rintro ⟨i,hi,hn,h₁,h₂⟩
    have := (silent_classification hr hi).mp h₁
    have := (silent_classification hr (show 1 ≤ n+1-i by omega)).mp h₂
    omega
  · intro h
    have pair : ∃ i, 1 ≤ i ∧ i ≤ n ∧ (i = 1 ∨ i = 4 ∨ i = 89) ∧
        (n+1-i = 1 ∨ n+1-i = 4 ∨ n+1-i = 89) := by
      rcases h with h|h|h|h|h|h <;>
        first | exact ⟨1,by omega,by omega,by omega,by omega⟩
              | exact ⟨4,by omega,by omega,by omega,by omega⟩
              | exact ⟨89,by omega,by omega,by omega,by omega⟩
    obtain ⟨i,hi,hn,h₁,h₂⟩ := pair
    exact ⟨i, hi, hn, (silent_classification hr hi).mpr h₁,
      (silent_classification hr (by omega)).mpr h₂⟩

end Doors.Arithmetic.Exceptions
