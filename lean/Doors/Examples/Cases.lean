import Doors.Observation.Certificate
import Doors.Observation.Certified
import Doors.Construction.CantorBlocks
import Doors.Walk.Flag
import Doors.Geometry.Rational
import Lean.Data.Json

/-!
Executable correspondence checks. Doors.Rational.certificates_sound proves
that accepted report sequences give the exact mathematical disk history.
The file parser and comparisons with external implementations are tests.
-/
namespace Doors.Examples
open Lean Arithmetic Rational

deriving instance FromJson for Report

abbrev Attempts := List (List (List ℤ))

structure Example where
  word : String
  family : String
  points : List Grid
  forward : List Report
  backward : List Report
  omitted : List Report
  attempts : List Attempts
  flags : List Bool
  sticky : List Bool
  wide : List Bool
  decoded : List Bool
  deriving FromJson

def diagnostics (p : Grid) (d : Report) : Option (Attempts × Bool × Bool) := do
  let some (cx,cy,m) := parameters d | return ([], false, false)
  let bits := precision m
  let read ← verifyRoom m cx cy p
  let mut steps := []
  let mut wide := false
  for (x,y) in corners2 p do
    let retry ← verify m cx cy x y
    let retries ← verifyAt (max 2 (m.log2+1+2)) m cx cy x y
    wide := wide || retries
    let passes := if retry then [bits, 2*bits] else [bits]
    steps := steps ++ [passes.map fun k =>
      let bounds := distanceBounds k cx cy x y
      [(k:ℤ), bounds.lo, bounds.hi]]
  return (steps, read, wide)

-- The existing portable file already contains the first upper endpoint
-- of every corner in quarter units. Its field "wide" means p+2 precision.
def replay (p : Grid) (d : Report) (attempts : Attempts) (flag : Bool) : Bool := Id.run do
  let some (cx,cy,m) := parameters d | return attempts.isEmpty && !flag
  let upper := attempts.map fun a => (a[0]?.getD [])[2]?.getD 0
  let expected := fun cut => upper.any fun u => decide (4*((m:ℤ)+cut) < u)
  let controls := (corners2 p).all fun (x,y) =>
    Rule.strict.read m (once m cx cy x y) == verify m cx cy x y &&
    Rule.closed.read m (once m cx cy x y) == some false
  return controls && Certificate.room .strict m cx cy p == some flag &&
    Certificate.room .closed m cx cy p == some (expected 1) &&
    Certificate.room .wide m cx cy p == some (expected 2)

def run (c : Example) : Except String Unit := do
  let turns ← c.word.toList.mapM fun letter => match letter with
    | 'L' => .ok Turn.L
    | 'R' => .ok Turn.R
    | _ => .error "bad turn"
  let points := path turns
  if c.points.isEmpty then
    if points.Nodup then throw "expected collision"
    return
  unless points == c.points && decide points.Nodup do throw "path"
  let rooms := points.tail.dropLast
  unless certificates rooms c.forward && certificates rooms.reverse c.backward do
    throw "disk certificate"
  let some rows := (rooms.zip c.forward).mapM (fun (p,d) => diagnostics p d)
    | throw "uncertified corner"
  unless rows.map Prod.fst == c.attempts do throw "attempts"
  let flags := rows.map (·.2.1)
  unless checkedFlags rooms c.forward == some c.flags && flags == c.flags &&
      rows.map (·.2.2) == c.wide do throw "retry"
  for p in rooms, d in c.forward, steps in c.attempts, b in c.flags do
    unless replay p d steps b do throw "certificate replay"
  unless stickyHistory flags == c.sticky do throw "sticky"
  match c.family with
  | "flag" =>
    let bits := decodeFlags flags
    unless bits == c.decoded && flagWalk bits == rooms && path (flagWord bits) == points do
      throw "flag decoder"
  | "cantor" =>
    unless certificates rooms.tail c.omitted do throw "omit first"
    let bits := (List.range ((rooms.length-22)/4)).map fun j =>
      c.omitted[11+4*j]?.any fun d => decide (5/4 < q d.y)
    unless bits == c.decoded && Cantor.walk bits == rooms && path (Cantor.word bits) == points do
      throw "height decoder"
  | "ordinary" => pure ()
  | _ => throw "unknown family"

end Doors.Examples

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "expected path to lean-cases.json"
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let rows ← IO.ofExcept (Lean.fromJson? (α := List Doors.Examples.Example) json)
  for c in rows do
    match Doors.Examples.run c with
    | .error why => throw <| IO.userError s!"{c.word}: {why}"
    | .ok () => pure ()
  IO.println s!"Lean checked {rows.length} examples"
