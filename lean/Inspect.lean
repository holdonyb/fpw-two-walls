import FPW

/-!
Inspect the type of the ℝ² endpoint as a Lean expression. The statement
must depend only on constants declared outside this package. For each
endpoint record the modules used by its proof term, following project
declarations until their library dependencies.
-/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let moduleOf (n : Name) : Name := Id.run do
    let some i := env.getModuleIdxFor? n | return .anonymous
    return env.header.moduleNames[i.toNat]!
  for n in #[``FPW.real_plane_counterexamples, ``FPW.explicit_counterexamples] do
    let some ci := env.find? n | throwError "missing {n}"
    for c in ci.type.getUsedConstants do
      let m := moduleOf c
      if m == .anonymous || m.getRoot == `FPW then
        throwError "local or unidentified symbol {c} from {m} in type of {n}"
    logInfo m!"FPW_TYPE_PASS {n} symbols={ci.type.getUsedConstants.size} project_symbols=0"
  for n in #[``FPW.real_plane_counterexamples, ``FPW.refutation,
      ``FPW.Solution.sameData, ``FPW.robust_counterexamples,
      ``FPW.farFieldMap_not_injective] do
    let mut pending := [n]
    let mut seen : NameSet := {}
    let mut used : NameSet := {}
    let mut count := 0
    let mut total := 0
    while !pending.isEmpty do
      let some c := pending.head? | throwError "missing declaration"
      pending := pending.tail!
      if seen.contains c then continue
      seen := seen.insert c
      let m := moduleOf c
      if m.getRoot != `FPW then continue
      let some ci := env.find? c | throwError "unresolved {c}"
      total := total + 1
      unless used.contains m do
        count := count + 1
        used := used.insert m
      for d in ci.getUsedConstantsAsSet do
        unless seen.contains d do pending := d :: pending
    for m in env.header.moduleNames do
      if used.contains m then logInfo m!"FPW_USED {n} {m}"
    logInfo m!"FPW_CLOSURE {n} modules={count} declarations={total}"
