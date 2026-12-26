import Doors.Geometry.Rational
import Doors.Observation.Diagnostic

namespace Doors.Rational

/-- Recover possible integral parameters, then check all three equalities.
Ineligible reports produce the ordinary skip, not a retry. -/
def parameters (d : Report) : Option (ℤ × ℤ × ℕ) :=
  let x := ⌊q d.x⌋
  let y := ⌊q d.y⌋
  let m := ⌊q d.r2 - 1/2⌋₊
  if q d.x = x ∧ q d.y = y ∧ q d.r2 = m + 1/2 then some (x,y,m) else none

theorem parameters_iff (d : Report) (v : ℤ × ℤ × ℕ) :
    parameters d = some v ↔ d.disk = eligibleDisk v := by
  rcases v with ⟨x,y,m⟩
  have equ : d.disk = eligibleDisk (x,y,m) ↔
      q d.x = x ∧ q d.y = y ∧ q d.r2 = m + 1/2 := by
    simp only [Report.disk,eligibleDisk,Disk.mk.injEq]
    have cast : (m:ℝ) + 1/2 = (((m:ℚ) + 1/2 : ℚ) : ℝ) := by push_cast; rfl
    rw [cast]
    norm_cast
  rw [equ]
  constructor
  · intro h
    simp only [parameters] at h
    split at h
    · rename_i eq
      cases h
      exact eq
    · cases h
  · rintro ⟨hx,hy,hm⟩
    simp [parameters,hx,hy,hm]

def checkRoom (d : Report) (p : Grid) : Option Bool :=
  match parameters d with
  | some (x,y,m) => verifyRoom m x y p
  | none => some false

theorem checkRoom_eq (d : Report) (p : Grid) : checkRoom d p = retryRoom d.disk p := by
  unfold retryRoom
  split
  · rename_i h
    rw [checkRoom, (parameters_iff d h.choose).mpr h.choose_spec]
  · rename_i h
    have skip : parameters d = none := by
      cases he : parameters d with
      | none => rfl
      | some v => exact False.elim (h ⟨v, (parameters_iff d v).mp he⟩)
    rw [checkRoom, skip]

/-- Reject a malformed certificate or an unsuccessful verification. -/
def checkedFlags (rs : List Grid) (ds : List Report) : Option (List Bool) :=
  if certificates rs ds then (rs.zip ds).mapM (fun (p,d) => checkRoom d p) else none

theorem checkedFlags_eq {rs : List Grid} {ds : List Report}
    (ok : certificates rs ds = true) : checkedFlags rs ds = retryFlags rs := by
  rw [checkedFlags, if_pos ok, retryFlags, ← certificates_sound ok, List.zip_map_right,
    List.mapM_map]
  congr 1
  funext ⟨p,d⟩
  exact checkRoom_eq d p

end Doors.Rational
