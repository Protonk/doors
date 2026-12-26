import Doors.Observation.Sticky
import Doors.Observation.Certified

theorem Doors.Flag.read_clear (bs : List Bool) (k : ℕ) :
    (retryFlags (flagPadded bs k)).map (decodeN bs.length) = some bs := by
  rw [retryFlags_eq (start bs k),Option.map_some,decoded]

/-! Statements for readers. All indexing inside Lean is zero based.
Two histories agree across messages, separately for each direction.
A failed verification has no Boolean transcript. -/
namespace Doors.Results

open Doors.Flag

variable {bs cs : List Bool}

theorem recovery_length (h : bs ≠ []) : (flagWalk bs).length = 44 * bs.length + 30 :=
  flagWalk_length h

theorem recovery_legal (h : bs ≠ []) : Legal (flagWalk bs) (1,-3) :=
  flagWalk_legal h

private theorem unpadded (bs : List Bool) : flagPadded bs 0 = flagWalk bs := by
  simp [flagPadded,flagPad]

theorem recovery_injective : Function.Injective flagWalk := by
  simpa only [unpadded] using padded_injective 0

theorem recovery_forward (len : bs.length = cs.length) :
    diskHistory (flagWalk bs) = diskHistory (flagWalk cs) := by
  simpa only [unpadded] using (histories (k := 0) len (.inl rfl)).1

theorem recovery_reverse (len : bs.length = cs.length) :
    reverseDiskHistory (flagWalk bs) = reverseDiskHistory (flagWalk cs) := by
  simpa only [unpadded] using (histories (k := 0) len (.inl rfl)).2

/-- Independent of how rim contact is discovered. -/
theorem recovery_geometric (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (geometricFlags (flagWalk bs))[41 + 28*j]? = some bs[j] := by
  simpa only [unpadded] using sample bs 0 j hj

theorem recovery_success (bs : List Bool) :
    retryFlags (flagWalk bs) = some (geometricFlags (flagWalk bs)) :=
  retryFlags_eq (by simpa only [unpadded] using start bs 0)

theorem recovery_bit (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (retryFlags (flagWalk bs)).bind (fun f => f[41 + 28*j]?) = some bs[j] := by
  rw [recovery_success]
  exact recovery_geometric bs j hj

theorem recovery_elsewhere (len : bs.length = cs.length) (i : ℕ)
    (off : ∀ j < bs.length, i ≠ 41 + 28*j) :
    (retryFlags (flagWalk bs)).bind (fun f => f[i]?) =
    (retryFlags (flagWalk cs)).bind (fun f => f[i]?) := by
  rw [recovery_success,recovery_success]
  simpa only [unpadded,Option.bind_some] using elsewhere len 0 i off

/-- An arbitrary observation meeting the geometric contract is sufficient.
The decoder only sees the list, including its length. -/
theorem decode_of_geometric (h : bs ≠ []) {flags : List Bool}
    (agree : flags = geometricFlags (flagWalk bs)) : decodeFlags flags = bs := by
  rw [agree,decodeFlags,geometric_length,recovery_length h,
    show (44*bs.length+30-30)/44=bs.length by omega]
  simpa only [unpadded] using decoded bs 0

theorem recovery_read_clear (h : bs ≠ []) :
    (retryFlags (flagWalk bs)).map decodeFlags = some bs := by
  rw [recovery_success,Option.map_some,decode_of_geometric h rfl]

/-- An executable check given arbitrary candidate rational reports with support.
It suffices that the checker accepts. No trust in the report producer is needed. -/
theorem recovery_certified (h : bs ≠ []) {ds : List Rational.Report}
    (ok : Rational.certificates (flagWalk bs) ds = true) :
    (Rational.checkedFlags (flagWalk bs) ds).map decodeFlags = some bs := by
  rw [Rational.checkedFlags_eq ok, recovery_read_clear h]

theorem recovery_first (bs : List Bool) :
    (retryFlags (flagWalk bs)).map (List.take 6) =
      some [false,false,false,false,false,true] := by
  rw [recovery_success,Option.map_some]
  exact congrArg some (by simpa only [unpadded] using first_six bs 0)

theorem recovery_sticky (h : bs ≠ []) (len : bs.length = cs.length) :
    (retryFlags (flagWalk bs)).map stickyHistory =
    (retryFlags (flagWalk cs)).map stickyHistory := by
  have h' : cs ≠ [] := List.ne_nil_of_length_pos (len ▸ List.length_pos_of_ne_nil h)
  have initial (a : List Bool) : (geometricFlags (flagWalk a)).take 6 =
      [false,false,false,false,false,true] := by simpa only [unpadded] using first_six a 0
  rw [recovery_success,recovery_success,Option.map_some,Option.map_some]
  apply congrArg some
  apply sticky_eq (by rw [geometric_length,geometric_length,recovery_length h,recovery_length h',len])
    ((initial bs).trans (initial cs).symm)
  rw [← List.getElem?_take_of_lt (show 5 < 6 by decide),initial]
  rfl

end Doors.Results
