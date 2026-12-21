import FPW

/-!
Emit JSON lines for every compiled declaration in the FPW modules.
This file imports the compiled proof. No proof module imports this tool.
-/

open Lean Elab Command

set_option maxHeartbeats 0 in
set_option pp.proofs false in
set_option pp.maxSteps 100000 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if m.getRoot != `FPW then continue
    for ci in data.constants do
      let lookup := (env.getModuleIdxFor? ci.name).map (fun i => env.header.moduleNames[i.toNat]!.toString)
      let rn ← findDeclarationRanges? ci.name
      let line := rn.map (fun r => r.selectionRange.pos.line) |>.getD 0
      let kind := if ci.isTheorem then "theorem" else "other"
      let mut deps : Array String := #[]
      for n in ci.getUsedConstantsAsSet do
        if let some j := env.getModuleIdxFor? n then
          if env.header.moduleNames[j.toNat]!.getRoot == `FPW then
            deps := deps.push n.toString
      let ty ← liftTermElabM do
        let fmt ← Meta.ppExpr ci.type
        return fmt.pretty 146
      let obj := Json.mkObj [("module",toJson m.toString),("name",toJson ci.name.toString),
        ("kind",toJson kind),("line",toJson line),("type",toJson ty),("lookup",toJson lookup),
        ("uses",toJson (deps.qsort (· < ·)))]
      IO.println ("FPW_DECL " ++ obj.compress)
