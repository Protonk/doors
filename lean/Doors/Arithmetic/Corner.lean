import Doors.Arithmetic.Outward

namespace Doors.Arithmetic

/-- Centers are ordinary integers. Corner coordinates are twice their physical values. -/
def dist4 (cx cy x y : ℤ) : ℤ := (x - 2*cx)^2 + (y - 2*cy)^2

/-- Independent input conversions, independent rounded subtractions, rounded
multiplications, then a rounded sum. The resulting unit is one quarter. -/
def distanceBounds (p : ℕ) (cx cy x y : ℤ) : Bounds :=
  let dx := sub p (input p x) (input p (2*cx))
  let dy := sub p (input p y) (input p (2*cy))
  add p (mul p dx dx) (mul p dy dy)

def cutoff (p m : ℕ) : Bounds := input p (4*((m : ℤ)+1))

def attempt (p m : ℕ) (cx cy x y : ℤ) : Verdict :=
  compareBounds (distanceBounds p cx cy x y) (cutoff p m)

def precision (m : ℕ) : ℕ := max 2 (m.log2 + 1)

/-- An unresolved first comparison triggers an independent calculation at 2p.
An unsuccessful final test supplies no bit. -/
def verifyAt (p m : ℕ) (cx cy x y : ℤ) : Option Bool :=
  match attempt p m cx cy x y with
  | .less => some false
  | .unresolved =>
    if attempt (2*p) m cx cy x y = .less then some true else none
  | _ => none

def verify (m : ℕ) (cx cy x y : ℤ) : Option Bool :=
  verifyAt (precision m) m cx cy x y

theorem odd_square {z : ℤ} (h : z % 2 = 1) : z^2 % 8 = 1 := by
  have e : z = 4*(z/4)+1 ∨ z = 4*(z/4)+3 := by omega
  rcases e with e | e <;> rw [e] <;> ring_nf <;> omega

theorem dist4_mod {cx cy x y : ℤ} (hx : x % 2 = 1) (hy : y % 2 = 1) :
    dist4 cx cy x y % 8 = 2 := by
  have := odd_square (z := x-2*cx) (by omega)
  have := odd_square (z := y-2*cy) (by omega)
  unfold dist4
  omega

theorem strict_test {m : ℕ} {cx cy x y : ℤ} (hx : x % 2 = 1) (hy : y % 2 = 1) :
    dist4 cx cy x y ≤ 4*(m : ℤ)+2 ↔ dist4 cx cy x y < 4*((m : ℤ)+1) := by
  have := dist4_mod (cx := cx) (cy := cy) hx hy
  omega

theorem precision_min (m : ℕ) : 2 ≤ precision m := le_max_left _ _

theorem precision_upper (m : ℕ) : m < 2 ^ precision m := by
  by_cases h : m = 0
  · rw [h]
    exact Nat.pow_pos (by decide)
  apply (Nat.log2_lt h).mp
  unfold precision
  omega

theorem precision_lower {m : ℕ} (hm : 2 ≤ m) : 2 ^ precision m ≤ 2*m := by
  have h : 1 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr hm
  rw [precision, max_eq_right (by omega), pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))

theorem fits_quad {p : ℕ} {z : ℤ} (hp : 1 ≤ p) (h : z.natAbs ≤ 2^p) :
    Fits p (4*z) := by
  apply fits_of_le (k := 2) hp (by norm_num)
  rw [Int.natAbs_mul, Nat.pow_add]
  change 4*z.natAbs ≤ 2^p * 4
  omega

theorem cutoff_exact {p m : ℕ} (hp : 1 ≤ p) (hm : m < 2^p) :
    cutoff p m = ⟨4*((m : ℤ)+1),4*((m : ℤ)+1)⟩ := by
  apply input_exact hp
  exact fits_quad hp (by omega)

theorem distanceBounds_holds (p : ℕ) (cx cy x y : ℤ) :
    (distanceBounds p cx cy x y).Holds (dist4 cx cy x y) := by
  have hx := sub_holds p (input_holds p x) (input_holds p (2*cx))
  have hy := sub_holds p (input_holds p y) (input_holds p (2*cy))
  simpa only [distanceBounds, dist4, sq] using add_holds p (mul_holds p hx hx) (mul_holds p hy hy)

theorem attempt_less_iff {p m : ℕ} {cx cy x y : ℤ} :
    attempt p m cx cy x y = .less ↔
      (distanceBounds p cx cy x y).hi < (cutoff p m).lo := by
  constructor
  · unfold attempt compareBounds
    split_ifs <;> simp_all
  · exact compareBounds_less (distanceBounds_holds p cx cy x y) (input_holds p _)

theorem verifyAt_sound {p m : ℕ} {cx cy x y : ℤ} {bit : Bool}
    (hx : x % 2 = 1) (hy : y % 2 = 1) (h : verifyAt p m cx cy x y = some bit) :
    dist4 cx cy x y ≤ 4*(m : ℤ)+2 := by
  apply (strict_test hx hy).mpr
  have step (q : ℕ) (ha : attempt q m cx cy x y = .less) :
      dist4 cx cy x y < 4*((m : ℤ)+1) :=
    lt_of_le_of_lt (distanceBounds_holds q cx cy x y).2
      (lt_of_lt_of_le (attempt_less_iff.mp ha) (input_holds q _).1)
  unfold verifyAt at h
  split at h
  · exact step p (by assumption)
  · split at h
    · exact step (2*p) (by assumption)
    · contradiction
  · contradiction

end Doors.Arithmetic
