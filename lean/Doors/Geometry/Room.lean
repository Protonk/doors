import Doors.Geometry.Grid
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Doors
noncomputable section

/-- Squared Euclidean distance in ordinary physical units. -/
def sqDist (u v : ℝ × ℝ) : ℝ := (u.1 - v.1)^2 + (u.2 - v.2)^2

def InRoom (p : Grid) (z : ℝ × ℝ) : Prop :=
  |z.1 - p.1| ≤ 1/2 ∧ |z.2 - p.2| ≤ 1/2

def Corner (p : Grid) (z : ℝ × ℝ) : Prop :=
  |z.1 - p.1| = 1/2 ∧ |z.2 - p.2| = 1/2

@[ext] structure Disk where
  x : ℝ
  y : ℝ
  r2 : ℝ

def Disk.center (d : Disk) : ℝ × ℝ := (d.x, d.y)

def far (x y : ℝ) (p : Grid) : ℝ :=
  (|(p.1 : ℝ) - x| + 1/2)^2 + (|(p.2 : ℝ) - y| + 1/2)^2

def Covers (d : Disk) (s : List Grid) : Prop :=
  ∀ p ∈ s, far d.x d.y p ≤ d.r2

def IsMinimumDisk (d : Disk) (s : List Grid) : Prop :=
  Covers d s ∧ ∀ e, Covers e s → d.r2 ≤ e.r2

def Rim (d : Disk) (p : Grid) : Prop := far d.x d.y p = d.r2

end
end Doors
