import FPW

/-!
Machine checks on the compiled package. The proof modules do not import
this file. This command only inspects declarations after compilation.
-/

open Lean Elab Command

#check FPW.real_plane_counterexamples
#print axioms FPW.real_plane_counterexamples
#check FPW.explicit_counterexamples
#check FPW.physical_counterexamples
#check FPW.nonunique_at
#check FPW.refutation
#print axioms FPW.explicit_counterexamples
#print axioms FPW.physical_counterexamples
#print axioms FPW.counterexamples
#print axioms FPW.nonunique_at
#print axioms FPW.refutation
#check FPW.Solution.sameData
#check FPW.robust_counterexamples
#check FPW.farFieldMap_not_injective
#print axioms FPW.Solution.sameData
#print axioms FPW.robust_counterexamples
#print axioms FPW.farFieldMap_eq
#print axioms FPW.farFieldMap_not_injective
#check FPW.no_injective_solver
#print axioms FPW.no_injective_solver

run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut nModules := 0
  let mut nDecls := 0
  let mut nThms := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if m.getRoot != `FPW then continue
    nModules := nModules + 1
    logInfo m!"FPW_MODULE {m}"
    for ci in data.constants do
      nDecls := nDecls + 1
      if ci.isAxiom then throwError "project axiom {ci.name}"
      if ci.isUnsafe then throwError "unsafe declaration {ci.name}"
      if ci.isTheorem then nThms := nThms + 1
      let ax ← collectAxioms ci.name
      for a in ax do
        unless allowed.contains a do throwError "{ci.name} depends on {a}"
  if nModules == 0 || nThms == 0 then throwError "empty audit"
  for n in #[``FPW.physical_counterexamples, ``FPW.explicit_counterexamples,
      ``FPW.counterexamples, ``FPW.nonunique_at, ``FPW.refutation, ``FPW.Solution.sameData,
      ``FPW.robust_counterexamples, ``FPW.farFieldMap_eq, ``FPW.farFieldMap_not_injective,
      ``FPW.no_injective_solver, ``FPW.real_plane_counterexamples] do
    unless (env.find? n).any (·.isTheorem) do throwError "missing theorem {n}"
    let ax ← collectAxioms n
    unless ax.size == allowed.size && allowed.all (ax.contains ·) do
      throwError "unexpected axiom set on {n}: {ax}"
  logInfo m!"FPW_AXIOM_CHECK_PASS modules={nModules} declarations={nDecls} theorems={nThms}"
