/-! A reader has only the specified observation. Recovery uses truthful
inputs. For review the proposed answer is an additional, untrusted input. -/
namespace Doors.Review

universe u v w
variable {X : Type u} {E : Type v} {Y : Type w}

def Recovers (read : X → E) : Prop :=
  ∃ decode : E → X, ∀ x, decode (read x) = x

/-- The observation depends only on x. One test must work for every proposal. -/
def Reviews (read : X → E) (valid : X → Y → Prop) : Prop :=
  ∃ test : E → Y → Bool, ∀ x y, test (read x) y = true ↔ valid x y

/-- Fix the proposal first, but require a decision on every input. -/
def Reviewable (read : X → E) (valid : X → Y → Prop) (y : Y) : Prop :=
  ∃ test : E → Bool, ∀ x, test (read x) = true ↔ valid x y

end Doors.Review
