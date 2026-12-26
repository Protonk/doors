import Doors.Construction.FlagWord
import Mathlib.Data.List.Nodup

/-!
The turn-word encoder and its coordinate specification. Each piece of the
proof below consumes exactly the turns at the rooms of that piece. Its
continuation starts with the correct two sites even when it is empty.
-/

namespace Doors
open Turn

def flagEntryWord : List Turn :=
  [L,R,R,L,R,L,R,L,R,L,R,L,R,R,L,L,R,R,L,L,R,R,L,L,R,L,R,R,L]

def flagBlockWord (b : Bool) : List Turn :=
  [R,R,L,R,L,R,L,L,R,L] ++ if b then [R,L,L,R] else [L,R,R,L]

def flagBridgeWord : List Turn := [L,R,L,R,L,R,L,R,L,R,L,R,R,L]

def flagBodyWord : List Bool → List Turn
  | [] => []
  | [b] => flagBlockWord b
  | b :: c :: bs => flagBlockWord b ++ flagBridgeWord ++ flagBodyWord (c :: bs)

/-- `n` copies of RRLL, then RL including the last turn through the gate. -/
def flagWestWord : ℕ → List Turn
  | 0 => [R,L]
  | n+1 => [R,R,L,L] ++ flagWestWord n

def flagReturnWord (n : ℕ) : List Turn := [R,L,R,R,L] ++ flagWestWord (4*n+2)

def flagWord (bs : List Bool) : List Turn :=
  flagEntryWord ++ flagBodyWord bs ++ flagReturnWord bs.length

private def east (x : ℤ) (r : Grid) : Grid := (r.1+x,r.2)

private theorem step_east (x : ℤ) (a b : Grid) (d : Turn) :
    east x (step a b d) = step (east x a) (east x b) d := by
  cases d <;> simp only [east,step,Prod.mk.injEq] <;> omega

private theorem trace_east (x : ℤ) (a b : Grid) (w : List Turn) :
    (trace a b w).map (east x) = trace (east x a) (east x b) w := by
  induction w generalizing a b with
  | nil => rfl
  | cons d w ih => simp only [trace, List.map_cons, ih, step_east]

private theorem trace_entry (w : List Turn) :
    trace (0,-1) (0,0) (flagEntryWord ++ w) = flagApproach ++ trace (12,6) (13,6) w := by
  rfl

private theorem trace_block_zero (b : Bool) (w : List Turn) :
    trace (-2,6) (-1,6) (flagBlockWord b ++ w) =
      flagBlock 0 b ++ trace (-1,1) (0,1) w := by
  cases b <;> rfl

private theorem trace_block (h : ℤ) (b : Bool) (w : List Turn) :
    trace (h-2,6) (h-1,6) (flagBlockWord b ++ w) =
      flagBlock h b ++ trace (h-1,1) (h,1) w := by
  have e := congrArg (List.map (east h)) (trace_block_zero b w)
  rw [trace_east, List.map_append, trace_east] at e
  have hs : (flagBlock 0 b).map (east h) = flagBlock h b := by
    simp only [flagBlock, east, List.map_cons, List.map_nil, List.cons.injEq,
      Prod.mk.injEq, and_true]
    omega
  rw [hs] at e
  simp only [east, Int.zero_add] at e
  rw [show -2+h = h-2 by omega, show -1+h = h-1 by omega] at e
  exact e

private theorem trace_bridge_zero (w : List Turn) :
    trace (-1,1) (0,1) (flagBridgeWord ++ w) =
      flagBridge 0 ++ trace (6,6) (7,6) w := by
  rfl

private theorem trace_bridge (h : ℤ) (w : List Turn) :
    trace (h-1,1) (h,1) (flagBridgeWord ++ w) =
      flagBridge h ++ trace (h+8-2,6) (h+8-1,6) w := by
  have e := congrArg (List.map (east h)) (trace_bridge_zero w)
  rw [trace_east, List.map_append, trace_east] at e
  have hs : (flagBridge 0).map (east h) = flagBridge h := by
    simp only [flagBridge, east, List.map_cons, List.map_nil, List.cons.injEq,
      Prod.mk.injEq, and_true]
    omega
  rw [hs] at e
  simp only [east, Int.zero_add] at e
  rw [show -1+h = h-1 by omega, show 6+h = h+8-2 by omega, show 7+h = h+8-1 by omega] at e
  exact e

private theorem trace_body (h : ℤ) {bs : List Bool} (hne : bs ≠ []) (w : List Turn) :
    let z := h + 8 * ((bs.length:ℤ) - 1)
    trace (h-2,6) (h-1,6) (flagBodyWord bs ++ w) =
      flagBody h bs ++ trace (z-1,1) (z,1) w := by
  induction bs generalizing h with
  | nil => contradiction
  | cons b bs ih =>
    cases bs with
    | nil =>
      have hz : h + 8 * ((([b].length):ℤ) - 1) = h := by simp
      rw [hz]
      exact trace_block h b w
    | cons c cs =>
      have hz : h + 8 * (((b :: c :: cs).length:ℤ) - 1) =
          h+8 + 8 * (((c :: cs).length:ℤ) - 1) := by simp only [List.length_cons]; omega
      rw [hz]
      simp only [flagBodyWord,flagBody,List.append_assoc,trace_block,trace_bridge]
      rw [ih (h+8) (by simp)]

private theorem trace_startReturn (h : ℤ) (w : List Turn) :
    trace (h-1,1) (h,1) ([R,L,R,R,L] ++ w) =
      [(h,1),(h,0),(h+1,0),(h+1,-1),(h,-1)] ++ trace (h,-1) (h,-2) w := by
  have h0 : trace (-1,1) (0,1) ([R,L,R,R,L] ++ w) =
      [(0,1),(0,0),(1,0),(1,-1),(0,-1)] ++ trace (0,-1) (0,-2) w := rfl
  have e := congrArg (List.map (east h)) h0
  rw [trace_east, List.map_append, trace_east] at e
  simp only [List.map_cons,List.map_nil,east,Int.zero_add] at e
  rw [show -1+h = h-1 by omega,show 1+h = h+1 by omega] at e
  exact e

private theorem trace_west_step (x : ℤ) (w : List Turn) :
    trace (x+2,-1) (x+2,-2) ([R,R,L,L] ++ w) =
      [(x+2,-2),(x+1,-2),(x+1,-1),(x,-1)] ++ trace (x,-1) (x,-2) w := by
  have h0 : trace (2,-1) (2,-2) ([R,R,L,L] ++ w) =
      [(2,-2),(1,-2),(1,-1),(0,-1)] ++ trace (0,-1) (0,-2) w := rfl
  have e := congrArg (List.map (east x)) h0
  rw [trace_east, List.map_append, trace_east] at e
  simp only [List.map_cons,List.map_nil,east,Int.zero_add] at e
  rw [show 2+x = x+2 by omega, show 1+x = x+1 by omega] at e
  exact e

private theorem trace_west (n : ℕ) (w : List Turn) :
    trace (2*((n:ℤ)+1),-1) (2*((n:ℤ)+1),-2) (flagWestWord n ++ w) =
      flagWest n ++ trace (1,-2) (1,-3) w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*((n.succ:ℤ)+1) = 2*((n:ℤ)+1)+2 by omega]
    rw [flagWestWord, List.append_assoc, trace_west_step, ih, flagWest, List.append_assoc]

private theorem trace_return (n : ℕ) (w : List Turn) :
    let h := 6 + 8*(n:ℤ)
    trace (h-1,1) (h,1) (flagReturnWord n ++ w) =
      flagReturn n ++ trace (1,-2) (1,-3) w := by
  dsimp only
  have he : 2*(((4*n+2 : ℕ):ℤ)+1) = 6 + 8*(n:ℤ) := by omega
  have hh := trace_west (4*n+2) w
  rw [he] at hh
  rw [flagReturnWord,List.append_assoc,trace_startReturn,hh,flagReturn,List.append_assoc]

/-- A following word is interpreted from the old exit, with the last
room as its incoming neighbor. -/
theorem trace_flagWord_append {bs : List Bool} (h : bs ≠ []) (w : List Turn) :
    trace (0,-1) (0,0) (flagWord bs ++ w) = flagWalk bs ++ trace (1,-2) (1,-3) w := by
  have e := trace_body 14 h (flagReturnWord bs.length ++ w)
  dsimp only at e
  rw [show 14+8*((bs.length:ℤ)-1) = 6 + 8*(bs.length:ℤ) by omega, trace_return] at e
  rw [flagWord, List.append_assoc,List.append_assoc,trace_entry]
  change _ ++ trace (14-2,6) (14-1,6) _ = _
  rw [e,flagWalk,List.append_assoc,List.append_assoc]

theorem trace_flagWord {bs : List Bool} (h : bs ≠ []) :
    trace (0,-1) (0,0) (flagWord bs) = flagWalk bs ++ [(1,-3)] := by
  simpa [trace] using trace_flagWord_append h []

end Doors
