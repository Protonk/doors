import Doors.Observation.Certificate
import Mathlib.Data.Nat.Sqrt

namespace Doors.Certificate

open Arithmetic Doors.Flag

/-- At bit j, the center in the entrance frame is (u−1,3). -/
def u (j : ℕ) := 7+4*j
def radius (j : ℕ) := u j ^ 2 + u j + 12

/-- A closed comparison retains the bit exactly when the horizontal
component square lies in the same binade as m. No logarithms are evaluated. -/
def visible (j : ℕ) : Bool :=
  decide (2 ^ precision (radius j) ≤ 2*(u j ^ 2 + u j))

def passes (f : Policy) (j : ℕ) : Bool :=
  match f (radius j) with
  | .strict => true
  | .closed => visible j
  | .wide => false

theorem radius_even (j : ℕ) : radius j % 2 = 0 := by
  unfold radius u
  ring_nf
  omega

theorem focus_disk (j : ℕ) :
    focus (column j) = eligibleDisk ((u j:ℤ)-1,3,radius j) := by
  ext <;> norm_num [focus,column,eligibleDisk,radius,u] <;> ring

private theorem inner (r : Rule) {cx cy x y : ℤ} {m : ℕ} (hm : m % 2 = 0)
    (hc : cx^2+cy^2 ≤ (m:ℤ)) (hx : x%2 = 1) (hy : y%2 = 1)
    (hd : dist4 cx cy x y < 4*(m:ℤ)+2) :
    corner r m cx cy x y = some false := by
  have h := attempt_less_iff.mp (interior_less hm hc hx hy hd)
  exact if_pos (r.of_strict (lt_of_lt_of_le h (down_le _ _)))

/-- The only optional contact is the southeast corner at height zero. -/
theorem write (f : Policy) (j : ℕ) (b : Bool) :
    report f (focus (column j)) (column j-1,height b) = some (b && passes f j) := by
  rw [focus_disk,report_eligible]
  let a := (u j:ℤ)
  have hu : 7 ≤ a := by unfold a u; omega
  have m : (radius j:ℤ) = a^2+a+12 := by simp [radius,a]
  have c : column j = 2*a := by unfold column a u; omega
  have hm := radius_even j
  have hc : (a-1)^2 + 3^2 ≤ (radius j:ℤ) := by nlinarith
  have big : 4 ≤ precision (radius j) := by
    have ht := precision_upper (radius j)
    by_contra h
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show precision (radius j) ≤ 3 by omega)
    nlinarith
  let r := f (radius j)
  have hs : corner r (radius j) (a-1) 3 (2*(column j-1)+1) (-1) =
      some (passes f j) := by
    have he : dist4 (a-1) 3 (2*(column j-1)+1) (-1) = 4*(radius j:ℤ)+2 := by
      rw [m,c]; unfold dist4; ring
    have large : decide (largeAxis (radius j) (a-1) 3 (2*(column j-1)+1) (-1)) =
        visible j := by
      apply Bool.eq_iff_iff.mpr
      rw [visible, decide_eq_true_eq, decide_eq_true_eq]
      unfold largeAxis
      rw [c,show 2*(2*a-1)+1-2*(a-1) = 2*a+1 by ring,
        max_eq_left (by nlinarith : (-1-2*(3:ℤ))^2 ≤ (2*a+1)^2),
        show (2*a+1)^2 = 4*((↑(u j ^ 2 + u j : ℕ)):ℤ)+1 by push_cast; unfold a; ring]
      omega
    unfold corner passes r
    cases f (radius j) with
    | strict =>
      rw [strict_verify hm hc (by omega) (by decide) he.le,
        verify_eq hm hc (by omega) (by decide) he.le]
      simp [he, show 0 < radius j by nlinarith]
    | closed =>
      rw [closed_contact big hm hc (by omega) (by decide) he.le]
      simp only [he, true_and, large]
    | wide => exact wide_first big hm hc (by omega) (by decide) he.le
  cases b
  · simp only [room, height, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    rw [inner _ hm hc (by omega) (by decide) (by unfold dist4; rw [c,m]; nlinarith),
        inner _ hm hc (by omega) (by decide) (by unfold dist4; rw [c,m]; nlinarith),
        inner _ hm hc (by omega) (by decide) (by unfold dist4; rw [c,m]; nlinarith),
        inner _ hm hc (by omega) (by decide) (by unfold dist4; rw [c,m]; nlinarith)]
    rfl
  · simp only [room,height,↓reduceIte,Bool.true_and]
    simp only [mul_zero,zero_sub,zero_add]
    rw [hs,inner _ hm hc (by omega) (by decide) (by unfold dist4; rw [c,m]; nlinarith),
        inner _ hm hc (by omega) (by decide) (by unfold dist4; rw [c,m]; nlinarith),
        inner _ hm hc (by omega) (by decide) (by unfold dist4; rw [c,m]; nlinarith)]
    simp

end Doors.Certificate
