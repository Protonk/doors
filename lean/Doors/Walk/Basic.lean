import Doors.Geometry.Grid

/-!
A word describes the entire trajectory from its first room through its
exit. The entrance is the preceding site, so it does not occur in `trace`.
The empty word is useful for recursion but cannot describe a legal walk.
-/

namespace Doors

inductive Turn where
  | L | R
deriving DecidableEq, Repr

/-- Rotate the incoming step one quarter turn and step from the current room. -/
def step (a b : Grid) : Turn → Grid
  | .L => (b.1 - (b.2 - a.2), b.2 + (b.1 - a.1))
  | .R => (b.1 + (b.2 - a.2), b.2 - (b.1 - a.1))

/-- All rooms followed by the exit. One turn is read at each room. -/
def trace (a b : Grid) : List Turn → List Grid
  | [] => [b]
  | d :: w => b :: trace b (step a b d) w

/-- The path of a normalized word, gates included, before collision checking. -/
def path (w : List Turn) : List Grid := (0,-1) :: trace (0,-1) (0,0) w

def Valid (w : List Turn) : Prop := w ≠ [] ∧ (path w).Nodup

/-- A list of actual rooms with a specified exit. The reserved entrance,
every room and the exit are pairwise distinct. -/
def Legal (rooms : List Grid) (gate : Grid) : Prop :=
  rooms ≠ [] ∧ ((0,-1) :: (rooms ++ [gate])).Nodup ∧
    ∃ w, trace (0,-1) (0,0) w = rooms ++ [gate]

@[simp] theorem trace_length (w : List Turn) (a b : Grid) :
    (trace a b w).length = w.length + 1 := by
  induction w generalizing a b with
  | nil => rfl
  | cons d w ih => simp [trace, ih]

end Doors
