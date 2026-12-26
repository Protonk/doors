import Doors.Arithmetic.Corner
import Mathlib.Data.Finset.Powerset

/-!
The addition experiment from DIAGNOSTICS. All values and errors here are in
quarter units. The expression tree contains only numbers and plus nodes.
Neither the event test nor the evaluator has access to the schedule.
-/

namespace Doors.Arithmetic.Addition

/-- Compare the two adjacent candidates, resolving an exact tie by the
even multiple of their spacing. The additions below never face a tie. -/
def nearest (p : ℕ) (z : ℤ) : ℤ :=
  let a := down p z
  let b := up p z
  if a = b then a
  else if z - a < b - z then a
  else if b - z < z - a then b
  else if (a / (b-a)) % 2 = 0 then a else b

private theorem high_multiple {p : ℕ} {z : ℤ}
    (hf : Fits p z) (hz : 2*((2^p : ℕ) : ℤ) ≤ z) : 4 ∣ z := by
  obtain ⟨k,hd,hk⟩ := hf
  have hk' : 2 ≤ k := by
    by_contra h
    have := Nat.pow_le_pow_right (n := 2) (by decide)
      (show p + k ≤ p + 1 by omega)
    rw [pow_succ] at this
    omega
  exact dvd_trans (pow_dvd_pow (2 : ℤ) hk') hd

/-- The next rounding crosses a whole unit for a term of ¾, 1, or 5/4.
The next accumulator may be exactly the top of the binade. -/
theorem nearest_step {p a : ℕ} (hp : 3 ≤ p) (ha : 2^(p-1) ≤ a) (ht : a < 2^p)
    {t : ℤ} (ht' : t = 3 ∨ t = 4 ∨ t = 5) :
    nearest p (4*(a : ℤ)+t) = 4*((a : ℤ)+1) := by
  let z := 4*(a : ℤ)+t
  have hp' : 1 ≤ p := by omega
  have e : 2^p = 2^(p-1)*2 := by conv_lhs => rw [← Nat.sub_add_cancel hp', pow_succ]
  have h₁ : 4*(a : ℤ) ≤ down p z :=
    down_ge hp' (fits_quad hp' (by omega)) (by unfold z; omega)
  have h₂ : Fits p (4*((a : ℤ)+1)) := fits_quad hp' (by omega)
  have hd := down_le p z
  have hu := le_up p z
  have d := high_multiple (down_fits hp' z) (by omega)
  have u := high_multiple (up_fits hp' z) (by omega)
  have le : z ≤ 4*((a : ℤ)+1) → up p z ≤ 4*((a : ℤ)+1) := up_le hp' h₂
  have ge : 4*((a : ℤ)+1) ≤ z → 4*((a : ℤ)+1) ≤ down p z := down_ge hp' h₂
  change nearest p z = _
  unfold nearest
  dsimp only
  by_cases h : z ≤ 4*((a : ℤ)+1)
  · specialize le h
    split_ifs <;> omega
  · specialize ge (by omega)
    split_ifs <;> omega

inductive Tree where
  | leaf (x : ℤ)
  | plus (a b : Tree)
  deriving DecidableEq, Repr

def Tree.leaves : Tree → List ℤ
  | .leaf x => [x]
  | .plus a b => a.leaves ++ b.leaves

def Tree.value (p : ℕ) : Tree → ℤ
  | .leaf x => x
  | .plus a b => nearest p (a.value p + b.value p)

/-- Postorder trace of the rounded value and its error against the two
actual operands of each addition, excluding the input leaves. -/
def Tree.trace (p : ℕ) : Tree → List (ℤ × ℤ)
  | .leaf _ => []
  | .plus a b =>
    let localSum := a.value p + b.value p
    let y := nearest p localSum
    a.trace p ++ b.trace p ++ [(y, y-localSum)]

def Tree.values (p : ℕ) (t : Tree) := (t.trace p).map Prod.fst

def Tree.events (p : ℕ) (t : Tree) := (t.trace p).map fun e => decide (e.2 ≠ 0)

/-- true means take the next left leaf. Grow consumes the schedule from
last addition to first, so a left leaf sees the number previously used. -/
def grow (p : ℕ) : List Bool → Tree
  | [] => .leaf (4*↑((2 : ℕ)^(p-1)))
  | true::s =>
    .plus (.leaf (if s.count true % 2 = 0 then 5 else 3)) (grow p s)
  | false::s => .plus (grow p s) (.leaf 4)

def expression (p : ℕ) (s : List Bool) := grow p s.reverse

def leftTerms : ℕ → List ℤ
  | 0 => []
  | n+1 => (if n % 2 = 0 then 5 else 3)::leftTerms n

def inputs (p l r : ℕ) : List ℤ :=
  (List.replicate (l/2) [(3 : ℤ),5]).flatten ++
    [(4 : ℤ)*↑((2 : ℕ)^(p-1))] ++ List.replicate r (4 : ℤ)

def outputs (p n : ℕ) : List ℤ :=
  (List.range n).map fun i => 4*((↑((2 : ℕ)^(p-1)) : ℤ) + i + 1)

private theorem grow_leaves (p : ℕ) (s : List Bool) :
    (grow p s).leaves = leftTerms (s.count true) ++
      [(4 : ℤ)*↑((2 : ℕ)^(p-1))] ++ List.replicate (s.count false) (4 : ℤ) := by
  induction s with
  | nil => simp [grow, Tree.leaves, leftTerms]
  | cons b s ih =>
    cases b <;> simp [grow, Tree.leaves, ih, leftTerms,
      List.replicate_succ', List.append_assoc]

private theorem even_terms (k : ℕ) :
    leftTerms (2*k) = (List.replicate k [(3 : ℤ),5]).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, leftTerms, leftTerms, ih]
    simp [List.replicate_succ]

theorem expression_leaves {p l r : ℕ} {s : List Bool} (hl : s.count true = l)
    (hr : s.count false = r) (he : l % 2 = 0) :
    (expression p s).leaves = inputs p l r := by
  rw [expression, grow_leaves, List.count_reverse, List.count_reverse, hl, hr]
  have h := even_terms (l/2)
  rw [show 2*(l/2) = l by omega] at h
  rw [h]
  rfl

/-- Every leaf is exactly representable before summation. -/
theorem inputs_fit {p l r : ℕ} (hp : 3 ≤ p) {z : ℤ} (hz : z ∈ inputs p l r) :
    Fits p z := by
  have hp' : 1 ≤ p := by omega
  have hsize : 8 ≤ 2^p := Nat.pow_le_pow_right (n:=2) (i:=3) (by decide) hp
  rcases List.mem_append.mp hz with hl | hr
  · rcases List.mem_append.mp hl with h | h
    · obtain ⟨a, ha, he⟩ := List.mem_flatten.mp h
      rw [(List.mem_replicate.mp ha).2] at he
      simp at he
      exact fits_small hp' (by omega)
    · rw [List.mem_singleton.mp h]
      apply fits_quad hp'
      rw [Int.natAbs_natCast]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [(List.mem_replicate.mp hr).2]
    exact fits_small hp' (by omega)

theorem inputs_sum {p l r : ℕ} (he : l % 2 = 0) :
    (inputs p l r).sum = 4*((↑((2 : ℕ)^(p-1)) : ℤ) + l + r) := by
  simp [inputs, List.sum_replicate]
  omega

private theorem grow_trace {p : ℕ} (hp : 3 ≤ p) (s : List Bool)
    (hn : s.length ≤ 2^(p-1)) :
    (grow p s).value p = 4*((↑((2 : ℕ)^(p-1)) : ℤ) + s.length) ∧
    (grow p s).values p = outputs p s.length ∧
    (grow p s).events p = s.reverse := by
  induction s with
  | nil => simp [grow, Tree.value, Tree.values, Tree.events, Tree.trace, outputs]
  | cons b s ih =>
    simp only [List.length_cons] at hn
    obtain ⟨v,t,e⟩ := ih (by omega)
    have htop : 2^(p-1) + s.length < 2^p := by
      rw [show 2^p = 2^(p-1)*2 by conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ p by omega), pow_succ]]
      omega
    have step (k : ℤ) (hk : k = 3 ∨ k = 4 ∨ k = 5) :
        nearest p (4*((↑((2 : ℕ)^(p-1)) : ℤ) + s.length)+k) =
        4*((↑((2 : ℕ)^(p-1)) : ℤ) + s.length + 1) := by
      simpa only [Nat.cast_add] using nearest_step hp (by omega) htop hk
    unfold Tree.values outputs at t
    unfold Tree.events at e
    cases b
    · simp only [grow, Tree.value, Tree.trace, Tree.values, Tree.events, v, step 4 (by decide),
        List.length_cons, Nat.cast_add, Nat.cast_one, outputs, List.range_succ, List.map_append,
        t, e, List.append_nil, List.map_cons, List.map_nil, List.reverse_cons]
      constructor
      · ring
      simp; omega
    · by_cases hc : s.count true % 2 = 0 <;>
        simp only [grow, Tree.value, Tree.trace, Tree.values, Tree.events, v, hc, ↓reduceIte,
          add_comm (3 : ℤ) (4*_), add_comm (5 : ℤ) (4*_), step 3 (by decide), step 5 (by decide),
          List.length_cons, Nat.cast_add, Nat.cast_one, outputs, List.range_succ, List.map_append,
          t, e, List.nil_append, List.map_cons, List.map_nil, List.reverse_cons] <;>
        constructor
      all_goals first | ring1 | (simp; omega)

private theorem counts (s : List Bool) : s.count true + s.count false = s.length := by
  induction s with
  | nil => simp
  | cons b s ih =>
    cases b <;> simp <;> omega

/-- The ordered leaves, all rounded partial results and the exact final sum
are fixed. Still, computing the local inexactness history recovers the tree. -/
theorem expression_trace {p l r : ℕ} {s : List Bool} (hp : 3 ≤ p)
    (hl : s.count true = l) (hr : s.count false = r) (he : l % 2 = 0)
    (hn : l+r ≤ 2^(p-1)) :
    (expression p s).leaves = inputs p l r ∧
    (expression p s).values p = outputs p (l+r) ∧
    (expression p s).value p = (inputs p l r).sum ∧
    (expression p s).events p = s := by
  have hs : s.length = l+r := by have := counts s; omega
  refine ⟨expression_leaves hl hr he, ?_⟩
  obtain ⟨v,t,e⟩ := grow_trace hp s.reverse (by simpa [hs])
  rw [List.reverse_reverse] at e
  rw [List.length_reverse, hs, Nat.cast_add, ← add_assoc, ← inputs_sum he] at v
  rw [List.length_reverse, hs] at t
  exact ⟨t,v,e⟩

/-- Every Boolean list of length n with l left additions occurs exactly once. -/
def schedules : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | 0, _+1 => ∅
  | n+1, 0 => (schedules n 0).image (false :: ·)
  | n+1, l+1 => (schedules n (l+1)).image (false :: ·) ∪
      (schedules n l).image (true :: ·)

theorem mem_schedules {s : List Bool} {n l : ℕ} :
    s ∈ schedules n l ↔ s.length = n ∧ s.count true = l := by
  induction n generalizing s l with
  | zero => cases l <;> cases s <;> simp [schedules]
  | succ n ih =>
    cases s with
    | nil => cases l <;> simp [schedules]
    | cons b s => cases b <;> cases l <;> simp [schedules, ih]

private theorem cons_card (b : Bool) (s : Finset (List Bool)) :
    (s.image (b :: ·)).card = s.card :=
  Finset.card_image_of_injective s (by intro x y h; simpa using h)

theorem schedules_card (n l : ℕ) : (schedules n l).card = n.choose l := by
  induction n generalizing l with
  | zero => cases l <;> simp [schedules]
  | succ n ih =>
    cases l with
    | zero => simp [schedules, cons_card, ih]
    | succ l =>
      rw [schedules, Finset.card_union_of_disjoint, cons_card, cons_card, ih, ih,
        Nat.choose_succ_succ, Nat.add_comm]
      rw [Finset.disjoint_left]
      simp

/-- The number of distinct histories of local inexactness is exactly the
binomial coefficient, even at fixed leaf order and rounded trace. -/
theorem counting {p n l : ℕ} (hp : 3 ≤ p) (he : l % 2 = 0) (hl : l ≤ n)
    (hn : n ≤ 2^(p-1)) :
    (∀ s ∈ schedules n l, (expression p s).leaves = inputs p l (n-l) ∧
      (expression p s).values p = outputs p n ∧
      (expression p s).value p = (inputs p l (n-l)).sum ∧
      (expression p s).events p = s) ∧
    ((schedules n l).image (fun s => (expression p s).events p)).card = n.choose l := by
  have trace (s : List Bool) (hs : s ∈ schedules n l) :=
    expression_trace hp (mem_schedules.mp hs).2
      (show s.count false = n-l by
        have := counts s
        have := (mem_schedules.mp hs)
        omega) he (by omega)
  simp only [Nat.add_sub_cancel' hl] at trace
  refine ⟨trace, ?_⟩
  have hmap := Finset.image_congr (s := schedules n l)
    (f := fun s => (expression p s).events p) (g := id)
    (fun s hs => (trace s hs).2.2.2)
  rw [hmap, Finset.image_id, schedules_card]

end Doors.Arithmetic.Addition
