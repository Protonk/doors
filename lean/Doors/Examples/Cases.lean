import Doors.Observation.Recovery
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
  let cx := q d.x
  let cy := q d.y
  let r := q d.r2
  if cx.den != 1 || cy.den != 1 || r.den != 2 then
    return ([], false, false)
  let m := r.num.toNat / 2
  let bits := precision m
  let read ← verifyRoom m cx.num cy.num p
  let mut steps := []
  let mut wide := false
  for (x,y) in corners2 p do
    let retry ← verify m cx.num cy.num x y
    let retries ← verifyAt (max 2 (m.log2+1+2)) m cx.num cy.num x y
    wide := wide || retries
    let passes := if retry then [bits, 2*bits] else [bits]
    steps := steps ++ [passes.map fun k =>
      let bounds := distanceBounds k cx.num cy.num x y
      [(k:ℤ), bounds.lo, bounds.hi]]
  return (steps, read, wide)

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
  unless flags == c.flags && rows.map (·.2.2) == c.wide do throw "retry"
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
