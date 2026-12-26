import Doors.Arithmetic.Retry

/-! Three certificates for one lattice predicate. All upper bounds here
are in quarter units. The choice of rule does not enter the evidence. -/
namespace Doors.Arithmetic

inductive Rule where
  | strict | closed | wide
  deriving DecidableEq, Repr

def Rule.accept (r : Rule) (m : ℕ) (u : ℤ) : Bool :=
  match r with
  | .strict => decide (u < 4*((m:ℤ)+1))
  | .closed => decide (u ≤ 4*((m:ℤ)+1))
  | .wide => decide (u ≤ 4*((m:ℤ)+2))

theorem Rule.exact (r : Rule) {m : ℕ} (hm : m % 2 = 0)
    {d : ℤ} (hd : d % 8 = 2) :
    r.accept m d = true ↔ d ≤ 4*(m:ℤ)+2 := by
  cases r <;> simp [accept] <;> omega

theorem Rule.sound (r : Rule) {m : ℕ} (hm : m % 2 = 0)
    {d u : ℤ} (hd : d % 8 = 2) (hu : d ≤ u) (h : r.accept m u = true) :
    d ≤ 4*(m:ℤ)+2 := by
  apply (r.exact hm hd).mp
  cases r <;> simp [accept] at * <;> omega

theorem Rule.of_strict (r : Rule) {m : ℕ} {u : ℤ} (h : u < 4*((m:ℤ)+1)) :
    r.accept m u = true := by
  cases r <;> simp [accept] <;> omega

theorem fits_multiple_four {p : ℕ} {u : ℤ} (hf : Fits p u)
    (hu : 2*((2^p:ℕ):ℤ) ≤ u) : 4 ∣ u := by
  obtain ⟨k,hk,h⟩ := hf
  have ge : 2 ≤ k := by
    by_contra e
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show p+k ≤ p+1 by omega)
    rw [pow_succ] at this
    omega
  exact dvd_trans (pow_dvd_pow (2:ℤ) ge) hk

structure Evidence where
  first : ℤ
  second : ℤ
  deriving Repr, DecidableEq

def evidence (m : ℕ) (cx cy x y : ℤ) : Evidence :=
  let p := precision m
  let upper := fun q => (distanceBounds q cx cy x y).hi
  ⟨upper p, upper (2*p)⟩

def once (m : ℕ) (cx cy x y : ℤ) : Evidence :=
  let p := precision m
  let d := dist4 cx cy x y
  ⟨up p d, up (2*p) d⟩

/-- Record which pass first suffices. No bit is returned on failure. -/
def Rule.read (r : Rule) (m : ℕ) (e : Evidence) : Option Bool :=
  if r.accept m e.first then some false
  else if r.accept m e.second then some true else none

theorem read_sound (r : Rule) {m : ℕ} (hm : m % 2 = 0) {cx cy x y : ℤ}
    (hx : x % 2 = 1) (hy : y % 2 = 1) {bit : Bool}
    (h : r.read m (evidence m cx cy x y) = some bit) :
    dist4 cx cy x y ≤ 4*(m:ℤ)+2 := by
  unfold Rule.read evidence at h
  split at h
  · exact r.sound hm (dist4_mod hx hy) (distanceBounds_holds _ _ _ _ _).2 (by assumption)
  split at h
  · exact r.sound hm (dist4_mod hx hy) (distanceBounds_holds _ _ _ _ _).2 (by assumption)
  cases h

theorem fine_pass {m : ℕ} {cx cy x y : ℤ} (hc : cx^2 + cy^2 ≤ (m:ℤ))
    (hd : dist4 cx cy x y ≤ 4*(m:ℤ)+2) :
    (evidence m cx cy x y).second < 4*((m:ℤ)+1) := by
  have h := (attempt_less_iff.mp (doubled_less hc hd))
  exact lt_of_lt_of_le h (down_le _ _)

theorem strict_verify {m : ℕ} {cx cy x y : ℤ} (hm : m % 2 = 0)
    (hc : cx^2 + cy^2 ≤ (m:ℤ)) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hd : dist4 cx cy x y ≤ 4*(m:ℤ)+2) :
    Rule.strict.read m (evidence m cx cy x y) = verify m cx cy x y := by
  rw [Rule.read,Rule.of_strict _ (fine_pass hc hd),verify_eq hm hc hx hy hd]
  have hp : 1 ≤ precision m := by have := precision_min m; omega
  have test : Rule.strict.accept m (evidence m cx cy x y).first = true ↔
      attempt (precision m) m cx cy x y = .less := by
    rw [attempt_less_iff,cutoff_exact hp (precision_upper m)]
    exact decide_eq_true_iff
  simp only [test,if_true]
  by_cases h : m = 0
  · subst m
    simp [wide_less (p:=precision 0) (by decide) (by decide) hc hd]
  rcases hd.lt_or_eq with lt|eq
  · simp [interior_less hm hc hx hy lt, lt.ne]
  · simp [rim_unresolved (by omega) eq,eq,show 0 < m by omega]

/-- Any downward-closed upper-bound test accepting the last inside and
rejecting the first outside value agrees with one of the three rules
on the first-pass grid. -/
theorem classify {m : ℕ} (hm : 2 ≤ m)
    (a : ℤ → Bool) (mono : ∀ u v, u ≤ v → a v = true → a u = true)
    (inside : a (4*(m:ℤ)+2) = true) (outside : a (4*(m:ℤ)+10) = false) :
    ∃ r : Rule, ∀ u, Fits (precision m) u → a u = r.accept m u := by
  let b := 4*(m:ℤ)
  have casesU (u : ℤ) (hf : Fits (precision m) u) :
      (u ≤ b+2 ∧ a u = true) ∨ u = b+4 ∨ u = b+8 ∨ (b+10 ≤ u ∧ a u = false) := by
    by_cases lo : u ≤ b+2
    · exact .inl ⟨lo,mono _ _ lo inside⟩
    by_cases hi : b+10 ≤ u
    · exact .inr (.inr (.inr ⟨hi,Bool.eq_false_iff.mpr
        (fun h => Bool.false_ne_true (outside.symm.trans (mono _ _ hi h)))⟩))
    have := precision_lower hm
    have := fits_multiple_four hf (by unfold b at lo; omega)
    omega
  let r := if a (b+8) then Rule.wide else if a (b+4) then Rule.closed else Rule.strict
  have low : a (b+4) = r.accept m (b+4) := by
    have h : a (b+8) = true → a (b+4) = true := mono _ _ (by omega)
    unfold r
    split
    · rw [h (by assumption)]
      simp [Rule.accept,b]
      omega
    · split <;> rename_i ha <;> simp [ha,Rule.accept,b] <;> omega
  have high : a (b+8) = r.accept m (b+8) := by
    unfold r
    split
    · rename_i ha
      simp [ha,Rule.accept,b]
      omega
    · rename_i ha
      split <;> simp [ha,Rule.accept,b] <;> omega
  refine ⟨r,fun u hf => ?_⟩
  rcases casesU u hf with ⟨hu,ha⟩ | rfl | rfl | ⟨hu,ha⟩
  · rw [ha,eq_comm]; exact Rule.of_strict _ (by unfold b at hu; omega)
  · exact low
  · exact high
  · rw [ha]
    unfold b at hu
    cases r <;> simp [Rule.accept] <;> omega

end Doors.Arithmetic
