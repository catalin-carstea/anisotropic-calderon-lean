import Lean
open Lean

def main (args : List String) : IO Unit := do
  let [mod, path, closurePath] := args | throw (IO.userError "module, signature path, closure path required")
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := mod.toName }] {}
  let out ← IO.FS.Handle.mk path .write
  let names := ["R3", "MatrixField", "B", "d", "D", "vol", "energy", "minimalEnergy",
    "IsAdmissibleMetric", "IsAdmissibleMetric.mk", "IsIsometryFixingExterior", "IsIsometryFixingExterior.mk", "main"]
  for s in names do
    let n := ("OAI.AnisotropicCalderon." ++ s).toName
    let some c := env.find? n | throw (IO.userError s!"missing {n}")
    out.putStrLn s!"{n}\n{repr c.type}"
    if let .defnInfo info := c then out.putStrLn s!"{repr info.value}"
  out.flush
  if closurePath == "-" then return
  let log ← IO.FS.Handle.mk closurePath .write
  let mods := env.header.moduleNames
  let mut seen : NameHashSet := {}
  let mut todo := #[`OAI.AnisotropicCalderon.main]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some i := env.getModuleIdxFor? n | continue
    let m := mods[i.toNat]!
    unless [`OAI, `Calderon, `TauCeti].any (·.isPrefixOf m) do continue
    let some ci := env.find? n | throw (IO.userError s!"missing {n}")
    log.putStrLn s!"{m}\t{n}"
    for d in ci.getUsedConstantsAsSet do
      if !seen.contains d then todo := todo.push d
  log.flush
