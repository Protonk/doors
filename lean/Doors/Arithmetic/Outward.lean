import Doors.Arithmetic.Binary

namespace Doors.Arithmetic

structure Bounds where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

def Bounds.Holds (a : Bounds) (x : ℤ) : Prop := a.lo ≤ x ∧ x ≤ a.hi

def input (p : ℕ) (x : ℤ) : Bounds := ⟨down p x, up p x⟩

def sub (p : ℕ) (a b : Bounds) : Bounds :=
  ⟨down p (a.lo - b.hi), up p (a.hi - b.lo)⟩

def add (p : ℕ) (a b : Bounds) : Bounds :=
  ⟨down p (a.lo + b.lo), up p (a.hi + b.hi)⟩

/-- As in dx*dx, retain interval dependency loss when the two operands coincide. -/
def mul (p : ℕ) (a b : Bounds) : Bounds :=
  let l := min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
  let h := max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
  ⟨down p l, up p h⟩

inductive Verdict where
  | less | equal | greater | unresolved | failed
  deriving DecidableEq, Repr

def compareBounds (a b : Bounds) : Verdict :=
  if a.hi < a.lo ∨ b.hi < b.lo then .failed
  else if a.hi < b.lo then .less
  else if b.hi < a.lo then .greater
  else if a.lo = a.hi ∧ a.hi = b.lo ∧ b.lo = b.hi then .equal
  else .unresolved

theorem input_holds (p : ℕ) (x : ℤ) : (input p x).Holds x := ⟨down_le p x, le_up p x⟩

theorem input_exact {p : ℕ} {x : ℤ} (hp : 1 ≤ p) (h : Fits p x) :
    input p x = ⟨x,x⟩ := by
  have hd := le_antisymm (down_le p x) (down_ge hp h le_rfl)
  have hu := le_antisymm (up_le hp h le_rfl) (le_up p x)
  simp only [input, hd, hu]

theorem sub_holds {a b : Bounds} {x y : ℤ} (p : ℕ) (ha : a.Holds x) (hb : b.Holds y) :
    (sub p a b).Holds (x - y) := by
  unfold Bounds.Holds at ha hb
  exact ⟨le_trans (down_le _ _) (by omega), le_trans (by omega) (le_up _ _)⟩

theorem add_holds {a b : Bounds} {x y : ℤ} (p : ℕ) (ha : a.Holds x) (hb : b.Holds y) :
    (add p a b).Holds (x + y) := by
  unfold Bounds.Holds at ha hb
  exact ⟨le_trans (down_le _ _) (by omega), le_trans (by omega) (le_up _ _)⟩

private theorem product_bounds {a : Bounds} {x : ℤ} (ha : a.Holds x) (t : ℤ) :
    (a.lo*t ≤ x*t ∨ a.hi*t ≤ x*t) ∧ (x*t ≤ a.lo*t ∨ x*t ≤ a.hi*t) := by
  obtain ⟨l,h⟩ := ha
  rcases le_total 0 t with ht | ht
  · exact ⟨Or.inl (mul_le_mul_of_nonneg_right l ht), Or.inr (mul_le_mul_of_nonneg_right h ht)⟩
  · exact ⟨Or.inr (mul_le_mul_of_nonpos_right h ht), Or.inl (mul_le_mul_of_nonpos_right l ht)⟩

theorem mul_holds {a b : Bounds} {x y : ℤ} (p : ℕ) (ha : a.Holds x) (hb : b.Holds y) :
    (mul p a b).Holds (x * y) := by
  have ha' := product_bounds ha y
  have hl := product_bounds hb a.lo
  have hh := product_bounds hb a.hi
  rw [mul_comm b.lo, mul_comm b.hi, mul_comm y] at hl hh
  unfold mul Bounds.Holds
  dsimp only
  exact ⟨le_trans (down_le _ _) (by omega), le_trans (by omega) (le_up _ _)⟩

theorem mul_single (p : ℕ) (x : ℤ) :
    mul p ⟨x,x⟩ ⟨x,x⟩ = input p (x^2) := by
  simp [mul, input, pow_two]

theorem add_single (p : ℕ) (x y : ℤ) :
    add p ⟨x,x⟩ ⟨y,y⟩ = input p (x+y) := rfl

theorem sub_single (p : ℕ) (x y : ℤ) :
    sub p ⟨x,x⟩ ⟨y,y⟩ = input p (x-y) := rfl

/-- A successful comparison is true of every pair of enclosed values. -/
theorem compareBounds_sound {a b : Bounds} {x y : ℤ} (ha : a.Holds x) (hb : b.Holds y) :
    match compareBounds a b with
    | .less => x < y
    | .equal => x = y
    | .greater => x > y
    | .unresolved => True
    | .failed => False := by
  unfold Bounds.Holds at ha hb
  unfold compareBounds
  split_ifs <;> simp only <;> omega

theorem compareBounds_less {a b : Bounds} {x y : ℤ} (ha : a.Holds x) (hb : b.Holds y)
    (h : a.hi < b.lo) : compareBounds a b = .less := by
  unfold Bounds.Holds at ha hb
  unfold compareBounds
  rw [if_neg (by omega), if_pos h]

/-- For a true strict inequality, touching or overlapping enclosures
cannot certify equality or a strict inequality in the other direction. -/
theorem compareBounds_touch {a b : Bounds} {x y : ℤ} (ha : a.Holds x) (hb : b.Holds y)
    (hlt : x < y) (h : b.lo ≤ a.hi) : compareBounds a b = .unresolved := by
  unfold Bounds.Holds at ha hb
  unfold compareBounds
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

end Doors.Arithmetic
