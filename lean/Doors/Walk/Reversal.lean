import Doors.Walk.Alternation
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring

/-!
Both gates take part in the reversal. We first trace the word in the
opposite direction in the physical drawing, then compute the change of
frame from the normalized reversal to that physical trace.
-/

namespace Doors

def Turn.flip : Turn → Turn
  | .L => .R
  | .R => .L

@[simp] theorem Turn.flip_flip (d : Turn) : d.flip.flip = d := by cases d <;> rfl

def reversed (w : List Turn) : List Turn := w.reverse.map Turn.flip

@[simp] theorem reversed_length (w : List Turn) : (reversed w).length = w.length := by
  simp [reversed]

theorem reversed_cons (d : Turn) (w : List Turn) :
    reversed (d :: w) = reversed w ++ [d.flip] := by
  simp [reversed]

@[simp] theorem reversed_reversed (w : List Turn) : reversed (reversed w) = w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [reversed_cons]
    simpa [reversed] using ih

theorem flip_step (a b : Grid) (d : Turn) :
    step (step a b d) b d.flip = a := by
  rcases a with ⟨x,y⟩
  cases d <;> simp [step,Turn.flip]

/-- Physical reversal, retaining a continuation at the old entrance.
The two sites `x,y` are the old exit and its predecessor. -/
theorem reverse_trace {a b : Grid} {hor : Bool} (h : Edge a b hor) (w : List Turn) :
    ∃ x y axis, Edge x y axis ∧ ∀ z,
      x :: trace x y (reversed w ++ z) = (trace a b w).reverse ++ trace b a z := by
  induction w generalizing a b hor with
  | nil => exact ⟨b,a,hor,h.symm,fun _ => rfl⟩
  | cons d w ih =>
    obtain ⟨x,y,axis,hxy,tail⟩ := ih (h.turn d)
    refine ⟨x,y,axis,hxy,fun z => ?_⟩
    rw [reversed_cons,List.append_assoc,tail,trace,List.reverse_cons,List.append_assoc,
        List.singleton_append,List.singleton_append,trace,flip_step]

/-- Send the normalized entrance and first room to `x` and `y`.
When they are neighbors the linear part is a quarter-turn multiple. -/
def register (x y q : Grid) : Grid :=
  let a := y.1 - x.1
  let b := y.2 - x.2
  (y.1 + b*q.1 + a*q.2, y.2 - a*q.1 + b*q.2)

@[simp] theorem register_entrance (x y : Grid) : register x y (0,-1) = x := by
  rcases x with ⟨u,v⟩
  simp [register]

@[simp] theorem register_origin (x y : Grid) : register x y (0,0) = y := by
  simp [register]

theorem register_step (x y a b : Grid) (d : Turn) :
    register x y (step a b d) = step (register x y a) (register x y b) d := by
  cases d <;> simp only [register,step,Prod.mk.injEq] <;> constructor <;> ring

theorem register_sqdist {x y : Grid} {hor : Bool} (h : Edge x y hor) (p q : Grid) :
    ((register x y p).1 - (register x y q).1)^2 +
    ((register x y p).2 - (register x y q).2)^2 =
    (p.1-q.1)^2 + (p.2-q.2)^2 := by
  cases hor <;> simp [Edge] at h <;> rcases h with ⟨h₁,h₂|h₂⟩ <;>
    simp only [register,h₁,h₂] <;> ring

theorem register_trace (x y a b : Grid) (w : List Turn) :
    (trace a b w).map (register x y) =
      trace (register x y a) (register x y b) w := by
  induction w generalizing a b with
  | nil => rfl
  | cons d w ih => simp only [trace,List.map_cons,ih,register_step]

/-- Including both gates, registration reverses the entire list. -/
theorem register_path (w : List Turn) :
    ∃ x y axis, Edge x y axis ∧
      (path (reversed w)).map (register x y) = (path w).reverse := by
  obtain ⟨x,y,axis,hxy,h⟩ := reverse_trace entrance_edge w
  refine ⟨x,y,axis,hxy,?_⟩
  simpa only [path,List.map_cons,register_trace,register_entrance,register_origin,
    List.reverse_cons,List.append_nil,trace] using h []

theorem Valid.reversed {w : List Turn} (h : Valid w) : Valid (Doors.reversed w) := by
  obtain ⟨x,y,axis,_,hw⟩ := register_path w
  refine ⟨List.ne_nil_of_length_pos (by rw [reversed_length]; exact List.length_pos_of_ne_nil h.1),?_⟩
  have hn := List.nodup_reverse.mpr h.2
  rw [← hw] at hn
  exact List.Nodup.of_map _ hn

theorem valid_reversed_iff {w : List Turn} : Valid (reversed w) ↔ Valid w := by
  refine ⟨fun h => ?_, Valid.reversed⟩
  simpa using h.reversed

end Doors
