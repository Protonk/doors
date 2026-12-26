import Doors
import Lean

/- Read-only tooling. This file is not imported by the proof library. -/
open Lean Elab Command

run_cmd liftTermElabM do
  let env ← getEnv
  let localName := fun (n : Name) => match env.getModuleIdxFor? n with
    | some i => (`Doors).isPrefixOf env.header.moduleNames[i.toNat]!
    | none => false
  for mod in env.header.moduleNames, md in env.header.moduleData do
    unless (`Doors).isPrefixOf mod do continue
    for ci in md.constants do
      let n := ci.name
      let deps := ci.getUsedConstantsAsSet.toList.filter localName
      let refs := ci.type.getUsedConstants.toList.filter localName
      let loc ← findDeclarationRanges? n
      let line := (loc.map (·.selectionRange.pos.line)).getD 0
      let ty ← if line > 0 && !n.isInternal then do
        pure (toString (← Meta.ppExpr ci.type))
        else pure ""
      let ax ← collectAxioms n
      let j := Json.mkObj [
        ("name", toJson n.toString), ("module", toJson mod.toString),
        ("line", toJson line), ("statement", toJson ty),
        ("start", toJson ((loc.map (·.range.pos.line)).getD 0)),
        ("end", toJson ((loc.map (·.range.endPos.line)).getD 0)),
        ("references", toJson (refs.map toString)),
        ("theorem", toJson (ci matches .thmInfo _)),
        ("deps", toJson (deps.map toString)), ("axioms", toJson (ax.toList.map toString))]
      IO.println ("DOORS " ++ j.compress)
