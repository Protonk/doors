import Doors.Walk.Alternation
import Mathlib.Data.Set.Card

namespace Doors.Lattice

/-- Vertices after the fixed entrance, including the exit. -/
def North (n : ℕ) := {rs : List Grid // rs.length = n + 1 ∧
    rs.head? = some (0,0) ∧ ((0,-1) :: rs).Nodup ∧ Along (0,-1) false rs}

def Words (n : ℕ) := {w : List Turn // w.length = n ∧ Valid w}

private theorem uniqueTrace {a b : Grid} {hor : Bool} (h : Edge a b hor)
    (u v : List Turn) (e : trace a b u = trace a b v) : u = v := by
  induction u generalizing a b hor v with
  | nil =>
    have := congrArg List.length e
    simp only [trace_length, List.length_nil] at this
    exact (List.eq_nil_of_length_eq_zero (by omega : v.length = 0)).symm
  | cons d u ih =>
    cases v with
    | nil =>
      have := congrArg List.length e
      simp only [trace_length, List.length_nil, List.length_cons] at this
      omega
    | cons f v =>
      simp only [trace, List.cons.injEq, true_and] at e
      have tail := e
      have same := congrArg List.head? tail
      rw [trace_head, trace_head] at same
      have eq : d = f := by
        cases d <;> cases f <;> cases hor <;> simp [Edge, step] at * <;> omega
      subst f
      exact congrArg (List.cons d) (ih (h.turn d) v tail)

def place (n : ℕ) (w : Words n) : North n :=
  ⟨trace (0,-1) (0,0) w.val, by rw [trace_length, w.property.1],
    trace_head _ _ _, w.property.2.2, trace_along entrance_edge _⟩

/-- The north half of OEIS A322419 at index n+1. -/
noncomputable def northEquiv (n : ℕ) (hn : 1 ≤ n) : Words n ≃ North n := by
  apply Equiv.ofBijective (place n)
  constructor
  · intro u v h
    exact Subtype.ext (uniqueTrace entrance_edge u.val v.val (congrArg Subtype.val h))
  · rintro ⟨rs,len,head,nd,along⟩
    cases rs with
    | nil => contradiction
    | cons b bs =>
      simp only [List.head?_cons, Option.some.injEq] at head
      subst b
      obtain ⟨w,hw⟩ := Along.exists_trace entrance_edge along.2
      have size := congrArg List.length hw
      rw [trace_length] at size
      refine ⟨⟨w, by omega, List.ne_nil_of_length_pos (by omega), ?_⟩, ?_⟩
      · rwa [path, hw]
      · exact Subtype.ext hw

/-- A path of m edges on the L-lattice, rooted at the entrance with
both vertical first steps allowed. The list omits the root. -/
def Walk (m : ℕ) := {rs : List Grid // rs.length = m ∧
    ((0,-1) :: rs).Nodup ∧ Along (0,-1) false rs}

def reflect (p : Grid) : Grid := (p.1,-2-p.2)

private theorem twice (p : Grid) : reflect (reflect p) = p := by
  simp [reflect]

private theorem along {s : List Grid} {p : Grid} {b : Bool} (h : Along p b s) :
    Along (reflect p) b (s.map reflect) := by
  induction s generalizing p b with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨e,t⟩ := h
    refine ⟨?_,ih t⟩
    cases b <;> simp [Edge,reflect] at * <;> omega

private theorem nodup {s : List Grid} (h : ((0,-1) :: s).Nodup) :
    ((0,-1) :: s.map reflect).Nodup :=
  h.map (Function.LeftInverse.injective (show Function.LeftInverse reflect reflect from twice))

def orient (n : ℕ) (a : Bool × North n) : Walk (n+1) :=
  if a.1 then
    ⟨a.2.val.map reflect, by simp [a.2.property.1], nodup a.2.property.2.2.1,
      along a.2.property.2.2.2⟩
  else ⟨a.2.val,a.2.property.1,a.2.property.2.2⟩

private theorem split_direction (n : ℕ) : Function.Bijective (orient n) := by
  have inv (s : List Grid) : (s.map reflect).map reflect = s := by
    simp [List.map_map,Function.comp_def,twice]
  constructor
  · rintro ⟨b,x⟩ ⟨c,y⟩ e
    have hh := congrArg (fun t => (Subtype.val t).head?) e
    have he := congrArg Subtype.val e
    cases b <;> cases c <;> simp [orient,x.property.2.1,y.property.2.1,reflect] at hh
    · exact Prod.ext rfl (Subtype.ext he)
    · refine Prod.ext rfl (Subtype.ext ?_)
      change x.val = y.val
      exact (inv x.val).symm.trans ((congrArg (List.map reflect) he).trans (inv y.val))
  · rintro ⟨rs,len,nd,a⟩
    cases rs with
    | nil => simp at len
    | cons p ps =>
      have e : p = (0,0) ∨ p = (0,-2) := by
        have hh := a.1
        simp [Edge] at hh
        simp [Prod.ext_iff]
        omega
      rcases e with rfl|rfl
      · exact ⟨(false,⟨_,len,rfl,nd,a⟩),rfl⟩
      · exact ⟨(true,⟨_,by rw [List.length_map,len],rfl,nodup nd,along a⟩),
          Subtype.ext (inv _)⟩

instance (n : ℕ) : Finite (Words n) := by
  let bit : Turn → Bool := fun d => match d with | .L => false | .R => true
  have inj : Function.Injective bit := by
    intro a b
    cases a <;> cases b <;> simp [bit]
  let code := fun (w : Words n) (i : Fin n) =>
    bit (w.val[i.val]'(by rw [w.property.1]; exact i.isLt))
  refine Finite.of_injective code ?_
  intro a b h
  refine Subtype.ext (List.ext_getElem (a.property.1.trans b.property.1.symm) ?_)
  intro i hi _
  exact inj (congrFun h ⟨i,hi.trans_eq a.property.1⟩)

theorem count (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (Walk (n+1)) = 2 * Nat.card (Words n) := by
  let e := Equiv.ofBijective (orient n) (split_direction n)
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_congr (northEquiv n hn)]

end Doors.Lattice
