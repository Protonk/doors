import Doors.Walk.Contacts
import Mathlib.Tactic.Linarith

/-! Reading the contact ledger directly from normalized words. -/

namespace Doors

def wordRooms (w : List Turn) : List Grid := (trace (0,-1) (0,0) w).dropLast

def wordExit (w : List Turn) : Grid :=
  (trace (0,-1) (0,0) w).getLast
    (List.ne_nil_of_length_pos (by rw [trace_length]; omega))

theorem trace_rooms (w : List Turn) :
    trace (0,-1) (0,0) w = wordRooms w ++ [wordExit w] :=
  (List.dropLast_append_getLast _).symm

@[simp] theorem wordRooms_length (w : List Turn) : (wordRooms w).length = w.length := by
  simp [wordRooms]

theorem Valid.legal {w : List Turn} (h : Valid w) : Legal (wordRooms w) (wordExit w) :=
  legal_iff_valid.mpr ⟨w,h,congrArg (List.cons _) (trace_rooms w)⟩

theorem register_injective {x y : Grid} {hor : Bool} (h : Edge x y hor) :
    Function.Injective (register x y) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  have hh := register_sqdist h (a,b) (c,d)
  rw [he] at hh
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero] at hh
  exact Prod.ext (by dsimp; nlinarith [sq_nonneg (b-d)])
                 (by dsimp; nlinarith [sq_nonneg (a-c)])

theorem register_rooms (w : List Turn) :
    ∃ x y axis, Edge x y axis ∧ x = wordExit w ∧
      (wordRooms (reversed w)).map (register x y) = (wordRooms w).reverse := by
  obtain ⟨x,y,axis,hxy,e⟩ := register_path w
  simp only [path,trace_rooms, List.map_cons, register_entrance, List.map_append,
    List.map_nil,List.reverse_cons,List.reverse_append,List.reverse_nil,List.nil_append,
    List.cons_append, List.cons.injEq] at e
  refine ⟨x,y,axis,hxy,e.1,?_⟩
  exact List.append_inj_left e.2 (by simp)

private theorem classify_register {x y : Grid} {hor : Bool} (h : Edge x y hor)
    (a b : Grid) (past : List Grid) :
    classify (register x y a) (register x y b) (past.map (register x y)) =
      classify a b past := by
  simp only [classify, ← register_step, List.mem_map_of_injective (register_injective h)]

theorem decisions_register {x y : Grid} {hor : Bool} (h : Edge x y hor)
    (a : Grid) (rs : List Grid) :
    decisions (register x y a) (rs.map (register x y)) = decisions a rs := by
  suffices ∀ past : List Grid, decisionsAux (register x y a) (past.map (register x y))
      (rs.map (register x y)) = decisionsAux a past rs from this [a]
  induction rs generalizing a with
  | nil => exact fun _ => rfl
  | cons b rs ih =>
    intro past
    rw [List.map_cons, decisionsAux, decisionsAux, classify_register h]
    exact congrArg (List.cons _) (by simpa using ih b (past ++ [b]))

theorem decisions_reversed (w : List Turn) :
    decisions (0,-1) (wordRooms (reversed w)) =
      decisions (wordExit w) (wordRooms w).reverse := by
  obtain ⟨x,y,axis,hxy,hx,hr⟩ := register_rooms w
  rw [← decisions_register hxy, register_entrance, hx] at *
  exact congrArg _ hr

def compulsionCount (w : List Turn) : ℕ := compulsions (0,-1) (wordRooms w)

theorem compulsion_discrepancy {w : List Turn} (h : Valid w) :
    |(compulsionCount w : ℤ) - compulsionCount (reversed w)| ≤ 2 := by
  unfold compulsionCount compulsions
  rw [decisions_reversed]
  exact compulsion_bound h.legal

/-- The sharp bound has a witness with eleven rooms. -/
theorem compulsion_sharp :
    ∃ w, Valid w ∧ w.length = 11 ∧ compulsionCount w = 4 ∧
      compulsionCount (reversed w) = 2 := by
  refine ⟨[.L,.L,.R,.L,.L,.R,.L,.L,.R,.L,.R],?_⟩
  unfold Valid
  decide

end Doors
