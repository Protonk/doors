import Doors.Walk.Basic

/-!
A geometric characterization of the executable walk. We start at the
reserved entrance with a vertical step to the origin. All subsequent
steps, including the last one to the gate, alternate axes.
-/

namespace Doors

/-- A unit horizontal (`true`) or vertical (`false`) edge. -/
def Edge (a b : Grid) (hor : Bool) : Prop :=
  if hor then a.2 = b.2 ∧ (a.1 = b.1 + 1 ∨ a.1 = b.1 - 1)
  else a.1 = b.1 ∧ (a.2 = b.2 + 1 ∨ a.2 = b.2 - 1)

instance (a b : Grid) (hor : Bool) : Decidable (Edge a b hor) := by
  unfold Edge
  infer_instance

def Along (a : Grid) (hor : Bool) : List Grid → Prop
  | [] => True
  | b :: bs => Edge a b hor ∧ Along b (!hor) bs

theorem Edge.symm {a b : Grid} {hor : Bool} (h : Edge a b hor) : Edge b a hor := by
  cases hor <;> simp [Edge] at * <;> omega

theorem Edge.turn {a b : Grid} {hor : Bool} (h : Edge a b hor) (d : Turn) :
    Edge b (step a b d) (!hor) := by
  cases hor <;> cases d <;> simp [step,Edge] at * <;> omega

theorem Edge.turn_exists {a b c : Grid} {hor : Bool} (h : Edge a b hor)
    (hc : Edge b c (!hor)) : ∃ d, step a b d = c := by
  suffices step a b .L = c ∨ step a b .R = c by
    rcases this with hL|hR
    · exact ⟨.L,hL⟩
    · exact ⟨.R,hR⟩
  rcases c with ⟨x,y⟩
  cases hor <;> simp [step,Edge] at * <;> omega

theorem entrance_edge : Edge (0,-1) (0,0) false := by decide

theorem trace_head (a b : Grid) (w : List Turn) :
    (trace a b w).head? = some b := by cases w <;> rfl

theorem trace_along {a b : Grid} {hor : Bool} (h : Edge a b hor) (w : List Turn) :
    Along a hor (trace a b w) := by
  induction w generalizing a b hor with
  | nil => exact ⟨h,trivial⟩
  | cons d w ih => exact ⟨h,ih (h.turn d)⟩

theorem Along.exists_trace {a b : Grid} {hor : Bool} {rs : List Grid}
    (h : Edge a b hor) (hr : Along b (!hor) rs) : ∃ w, trace a b w = b :: rs := by
  induction rs generalizing a b hor with
  | nil => exact ⟨[],rfl⟩
  | cons c rs ih =>
    obtain ⟨hc,tail⟩ := hr
    obtain ⟨d,rfl⟩ := h.turn_exists hc
    obtain ⟨w,hw⟩ := ih hc tail
    exact ⟨d::w,congrArg (List.cons b) hw⟩

theorem legal_iff {rooms : List Grid} {gate : Grid} :
    Legal rooms gate ↔ rooms.head? = some (0,0) ∧
    ((0,-1) :: (rooms ++ [gate])).Nodup ∧ Along (0,-1) false (rooms ++ [gate]) := by
  constructor
  · rintro ⟨hne,nd,w,hw⟩
    have hh := trace_head (0,-1) (0,0) w
    rw [hw] at hh
    refine ⟨?_,nd,hw ▸ trace_along entrance_edge w⟩
    cases rooms with
    | nil => contradiction
    | cons _ _ => exact hh
  · rintro ⟨hh,nd,ha⟩
    cases rooms with
    | nil => contradiction
    | cons q qs =>
      simp only [List.head?_cons,Option.some.injEq] at hh
      subst q
      exact ⟨List.cons_ne_nil _ _, nd, Along.exists_trace entrance_edge ha.2⟩

theorem legal_iff_valid {rooms : List Grid} {gate : Grid} :
    Legal rooms gate ↔ ∃ w, Valid w ∧ path w = (0,-1) :: (rooms ++ [gate]) := by
  constructor
  · rintro ⟨hne, nd, w, hw⟩
    have len := congrArg List.length hw
    simp only [trace_length,List.length_append,List.length_cons,List.length_nil] at len
    have := List.length_pos_of_ne_nil hne
    exact ⟨w,⟨List.ne_nil_of_length_pos (by omega),by rwa [path,hw]⟩,
      congrArg (List.cons (0,-1)) hw⟩
  · rintro ⟨w,⟨hne,nd⟩,hw⟩
    rw [hw] at nd
    have he := (List.cons.inj hw).2
    have len := congrArg List.length he
    simp only [trace_length,List.length_append,List.length_cons,List.length_nil] at len
    have := List.length_pos_of_ne_nil hne
    exact ⟨List.ne_nil_of_length_pos (by omega), nd, w, he⟩

end Doors
