import Doors.Arithmetic.Exceptions

/-! The older Cantor detours at the prescribed precision, one bit below it,
and one or two bits above it.
Here t is one more than the one-based detour index. -/

namespace Doors.Arithmetic.Exceptions

private theorem large_dvd {k q : ℕ} {u : ℤ} (hf : Fits q u)
    (hu : ((2^q : ℕ) : ℤ)*2^k ≤ u) : (2 : ℤ)^(k+1) ∣ u := by
  obtain ⟨l,hd,hl⟩ := hf
  apply dvd_trans _ hd
  apply pow_dvd_pow
  by_contra h
  have he := Nat.pow_le_pow_right (n:=2) (by decide) (show q+l ≤ q+k by omega)
  rw [pow_add 2 q k] at he
  have hi : (((2^q*2^k : ℕ)) : ℤ) ≤ u := by exact_mod_cast hu
  omega

private theorem coarse_fits {q : ℕ} {u : ℤ} (hq : 1 ≤ q)
    (hd : 8 ∣ u) (hu : u.natAbs ≤ 8*2^q) : Fits q u := by
  apply fits_of_le (k:=3) hq hd
  rw [pow_add]
  omega

/-- At q = p−1, m+1 rounds down to m in squared-distance units. -/
private theorem coarse_cutoff {q u : ℕ} (hq : 1 ≤ q) (he : u % 2 = 0)
    (hl : 2^q ≤ u) (hu : u < 2*2^q) : (cutoff q u).lo = 4*(u : ℤ) := by
  change down q (4*((u : ℤ)+1)) = _
  have hf := coarse_fits (u:=4*(u : ℤ)) hq (by omega) (by omega)
  have h1 := down_ge hq hf (show 4*(u : ℤ) ≤ 4*(u+1 : ℤ) by omega)
  have h2 := down_le q (4*((u : ℤ)+1))
  have h3 := large_dvd (k:=2) (down_fits hq (4*((u : ℤ)+1)))
    (by rw [show (2:ℤ)^2 = 4 by decide]; omega)
  norm_num at h3
  omega

/-- Two roundings with step at least one in physical units rule out
a strict comparison at the nearer east corner too. -/
private theorem east {q u : ℕ} {a b : ℤ} (hq : 1 ≤ q)
    (hl : 2^q ≤ u) (hu : 8 ≤ u) (ha : a = 4*(u : ℤ)-7) (hb : 0 < b) :
    4*(u : ℤ) ≤ up q (up q a+b) := by
  have h1 := le_up q a
  have d1 : 4 ∣ up q a := large_dvd (k:=1) (up_fits hq a) (by rw [pow_one]; omega)
  have h2 := le_up q (up q a+b)
  have d2 : 4 ∣ up q (up q a+b) :=
    large_dvd (k:=1) (up_fits hq (up q a+b)) (by rw [pow_one]; omega)
  omega

private theorem west {q u : ℕ} {a b : ℤ} (hq : 1 ≤ q) (he : u % 2 = 0)
    (hm : 8 ≤ u) (hu : u < 2*2^q) (ha : a ≤ 4*(u : ℤ)-24) (hb : b ≤ 9) :
    up q (up q a+b) < 4*(u : ℤ) := by
  have ha' := coarse_fits (u:=4*(u : ℤ)-24) hq (by omega) (by omega)
  have hh := up_le hq ha' ha
  have hf := coarse_fits (u:=4*(u : ℤ)-8) hq (by omega) (by omega)
  exact lt_of_le_of_lt (up_le hq hf (by omega)) (by omega)

private theorem size {t : ℕ} (ht : 2 ≤ t) :
    8 ≤ m t ∧ m t % 2 = 0 ∧ 4 ≤ precision (m t) ∧
    2^(precision (m t)-1) ≤ m t ∧ m t < 2*2^(precision (m t)-1) := by
  have hm : 8 ≤ m t := by unfold m; nlinarith
  have he : m t % 2 = 0 := by
    have : t = 2*(t/2) ∨ t = 2*(t/2)+1 := by omega
    unfold m
    rcases this with h | h <;> rw [h] <;> ring_nf <;> omega
  have hp : 4 ≤ precision (m t) := by
    have := (Nat.le_log2 (n:=m t) (k:=3) (by omega)).mpr hm
    unfold precision
    omega
  have h := precision_upper (m t)
  have h' := precision_lower (by omega : 2 ≤ m t)
  have : 2^(precision (m t)-1)*2 = 2^precision (m t) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  omega

private theorem coordinates_fit {t : ℕ} (ht : 5 ≤ t) : 4*t+1 ≤ 2^(precision (m t)-1) := by
  by_cases h : 8 ≤ t
  · have h1 : 2*(4*t+1) ≤ m t := by unfold m; nlinarith
    have := size (show 2 ≤ t by omega)
    omega
  have : t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases this with rfl | rfl | rfl <;> decide

private theorem coarse_passes {t : ℕ} (ht : 5 ≤ t) {x y : ℤ}
    (hx : x = 4*(t : ℤ)-1 ∨ x = 4*(t : ℤ)+1)
    (hy : y = -1 ∨ y = 1 ∨ y = 3 ∨ y = 5) :
    attempt (precision (m t)-1) (m t) t 1 x y = .less ↔ x ≠ 4*(t : ℤ)+1 := by
  obtain ⟨hm,he,hp,hl,hu⟩ := size (show 2 ≤ t by omega)
  let q := precision (m t)-1
  have hq : 1 ≤ q := by unfold q; omega
  have hw : 4*t+1 ≤ 2^q := coordinates_fit ht
  have hdx := subtraction_exact (x:=x) (c:=t) hq (by omega)
  have hdy := subtraction_exact (x:=y) (c:=1) hq (by omega)
  have hv : (y-2*1)^2 = 1 ∨ (y-2*1)^2 = 9 := by
    rcases hy with rfl | rfl | rfl | rfl <;> decide
  have hyf := input_exact hq (fits_small (z:=(y-2*1)^2) hq (by omega))
  change attempt q (m t) t 1 x y = .less ↔ _
  rw [attempt_less_iff, coarse_cutoff hq he hl hu]
  simp only [distanceBounds, hdx, hdy, mul_single, hyf]
  change up q (up q ((x - 2*t)^2)+(y-2*1)^2) < 4*(m t : ℤ) ↔ _
  rcases hx with rfl | rfl
  · refine iff_of_true (west hq he hm hu ?_ (by omega)) (by omega)
    unfold m
    push_cast
    nlinarith
  · refine iff_of_false (not_lt.mpr (east hq hl hm ?_ (by omega))) (by omega)
    unfold m
    push_cast
    ring

private theorem distance {t : ℕ} (ht : 2 ≤ t) {x y : ℤ}
    (hx : x = 4*(t : ℤ)-1 ∨ x = 4*(t : ℤ)+1)
    (hy : y = -1 ∨ y = 1 ∨ y = 3 ∨ y = 5) :
    (t : ℤ)^2 + (1 : ℤ)^2 ≤ (m t : ℤ) ∧ dist4 t 1 x y ≤ 4*(m t : ℤ)+2 ∧
    (dist4 t 1 x y = 4*(m t : ℤ)+2 ↔ x = 4*(t : ℤ)+1 ∧ (y = -1 ∨ y = 5)) := by
  have h : (2 : ℤ) ≤ t := by exact_mod_cast ht
  unfold dist4 m
  push_cast
  refine ⟨by nlinarith, ?_⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by nlinarith, ?_⟩
    first | exact iff_of_false (by nlinarith) (by omega) | exact iff_of_true (by ring) (by omega)

/-- At p−1 both east corners retry. The sole additional retry is the
far west corner at t = 3 (detour 2). All retries succeed. -/
theorem one_less_bit {t : ℕ} (ht : 2 ≤ t) {x y : ℤ}
    (hx : x = 4*(t : ℤ)-1 ∨ x = 4*(t : ℤ)+1)
    (hy : y = -1 ∨ y = 1 ∨ y = 3 ∨ y = 5) :
    verifyAt (precision (m t)-1) (m t) t 1 x y =
      some (decide (x = 4*(t : ℤ)+1 ∨ (t = 3 ∧ (y = -1 ∨ y = 5)))) := by
  by_cases h : 5 ≤ t
  · obtain ⟨hc,hd,_⟩ := distance ht hx hy
    have hp := (size ht).2.2.1
    have passes := coarse_passes h hx hy
    have second : attempt (2*(precision (m t)-1)) (m t) t 1 x y = .less := by
      apply wide_less (by omega) _ hc hd
      have := precision_upper (m t)
      calc
        4*(m t+1) ≤ 4*2^precision (m t) := by omega
        _ = 2^(2+precision (m t)) := by rw [pow_add]; rfl
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    unfold verifyAt
    rw [second]
    by_cases he : x = 4*(t : ℤ)+1
    · have ha := mt passes.mp (not_not_intro he)
      rw [attempt_less_iff] at ha
      have retry : attempt (precision (m t)-1) (m t) t 1 x y = .unresolved :=
        compareBounds_touch (distanceBounds_holds _ _ _ _ _)
          (input_holds _ (4*((m t : ℤ)+1))) (by omega) (le_of_not_gt ha)
      rw [retry, decide_eq_true (Or.inl he)]
      rfl
    · rw [passes.mpr he, decide_eq_false (by omega)]
  · have : t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases this with rfl | rfl | rfl <;> rcases hx with rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;> decide

/-- At p precisely the far east corner retries. -/
theorem prescribed_bit {t : ℕ} (ht : 2 ≤ t) {x y : ℤ}
    (hx : x = 4*(t : ℤ)-1 ∨ x = 4*(t : ℤ)+1)
    (hy : y = -1 ∨ y = 1 ∨ y = 3 ∨ y = 5) :
    verifyAt (precision (m t)) (m t) t 1 x y =
      some (decide (x = 4*(t : ℤ)+1 ∧ (y = -1 ∨ y = 5))) := by
  obtain ⟨hc,hd,hr⟩ := distance ht hx hy
  have ⟨hm,he,_⟩ := size ht
  change verify (m t) t 1 x y = _
  rw [verify_eq he hc (by omega) (by omega) hd]
  simp only [show 0 < m t by omega, true_and, hr]

/-- At p+2 all comparisons succeed immediately. -/
theorem two_extra_bits {t : ℕ} (ht : 2 ≤ t) {x y : ℤ}
    (hx : x = 4*(t : ℤ)-1 ∨ x = 4*(t : ℤ)+1)
    (hy : y = -1 ∨ y = 1 ∨ y = 3 ∨ y = 5) :
    verifyAt (precision (m t)+2) (m t) t 1 x y = some false := by
  obtain ⟨hc,hd,_⟩ := distance ht hx hy
  unfold verifyAt
  rw [extra_two_less hc hd]


/-- Cantor's older detour at a chosen precision, in SW, NW, SE, NE
order. A false flag means one attempt and true means two. -/
def detourFlags (t q : ℕ) (b : Bool) : Option (List Bool) := do
  let y : ℤ := if b then 3 else -1
  let corner := verifyAt q (m t) t 1
  let sw ← corner (4*t-1) y
  let nw ← corner (4*t-1) (y+2)
  let se ← corner (4*t+1) y
  let ne ← corner (4*t+1) (y+2)
  pure [sw,nw,se,ne]

/-- DIAGNOSTICS.md's four rows. The binade test in the third row is
unconditional, independent of the number-theoretic classification. -/
theorem detour_table {t : ℕ} (ht : 2 ≤ t) (b : Bool) :
    let p := precision (m t)
    let coarse := decide (t = 3)
    let visible := decide (m t ≠ floorBinade (m t))
    detourFlags t (p-1) b = some [coarse && !b,coarse && b,true,true] ∧
    detourFlags t p b = some [false,false,!b,b] ∧
    detourFlags t (p+1) b = some [false,false,visible && !b,visible && b] ∧
    detourFlags t (p+2) b = some [false,false,false,false] := by
  let y : ℤ := if b then 3 else -1
  have hy : y = -1 ∨ y = 1 ∨ y = 3 ∨ y = 5 := by unfold y; split <;> omega
  have hn : y+2 = -1 ∨ y+2 = 1 ∨ y+2 = 3 ∨ y+2 = 5 := by unfold y; split <;> omega
  have hw : 4*(t : ℤ)-1 = 4*(t : ℤ)-1 ∨ 4*(t : ℤ)-1 = 4*(t : ℤ)+1 := Or.inl rfl
  have he : 4*(t : ℤ)+1 = 4*(t : ℤ)-1 ∨ 4*(t : ℤ)+1 = 4*(t : ℤ)+1 := Or.inr rfl
  have hne : 4*(t : ℤ)-1 ≠ 4*(t : ℤ)+1 := by omega
  have hs : (y = -1 ∨ y = 5) ↔ (!b) = true := by unfold y; cases b <;> decide
  have hf : (y+2 = -1 ∨ y+2 = 5) ↔ b = true := by unfold y; cases b <;> decide
  dsimp only [detourFlags]
  refine ⟨?_,?_,?_,?_⟩
  · rw [one_less_bit ht hw hy, one_less_bit ht hw hn,
      one_less_bit ht he hy, one_less_bit ht he hn]
    simp only [hne, hs, hf, false_or,
      true_or, Bool.decide_and, decide_true, Bool.decide_eq_true]
    rfl
  · rw [prescribed_bit ht hw hy, prescribed_bit ht hw hn,
      prescribed_bit ht he hy, prescribed_bit ht he hn]
    simp only [hne, hs, hf,
      false_and, true_and, decide_false, Bool.decide_eq_true]
    rfl
  · rw [extra_bit ht hw hy, extra_bit ht hw hn, extra_bit ht he hy, extra_bit ht he hn]
    simp only [hne, hs, hf,
      false_and, true_and, and_false, Bool.decide_and, decide_false, Bool.decide_eq_true]
    rfl
  · rw [two_extra_bits ht hw hy, two_extra_bits ht hw hn,
      two_extra_bits ht he hy, two_extra_bits ht he hn]
    rfl

/-- Keeping only the number of retries discards the bit in every row. -/
theorem retry_count_independent {t q : ℕ} (ht : 2 ≤ t)
    (hq : precision (m t)-1 ≤ q ∧ q ≤ precision (m t)+2) :
    (detourFlags t q false).map (List.count true) =
    (detourFlags t q true).map (List.count true) := by
  obtain ⟨cl,pl,vl,fl⟩ := detour_table ht false
  obtain ⟨ch,ph,vh,fh⟩ := detour_table ht true
  have : q = precision (m t)-1 ∨ q = precision (m t) ∨ q = precision (m t)+1 ∨
      q = precision (m t)+2 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · rw [cl,ch]
    cases decide (t = 3) <;> rfl
  · rw [pl,ph]
    rfl
  · rw [vl,vh]
    cases decide (m t ≠ floorBinade (m t)) <;> rfl
  · rw [fl,fh]

end Doors.Arithmetic.Exceptions
