import Lean.CoreM
import Lean.Replay

/-! Memory-bounded kernel replay for the entire project. Load the external
dependencies once. Then replay declarations from the most private olean data
of each project module, in import order, using the same Environment.replay
as Lean's leanchecker executable. This utility is not imported by the proofs. -/
open Lean

private def isProject (n : Name) : Bool :=
  (`Clustered).isPrefixOf n || (`ClusterAnalysis).isPrefixOf n

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if args.isEmpty then throw <| IO.userError "Supply project modules in import order"
  let mut modules : Array (Name × ModuleData) := #[]
  let mut external : Array Import := #[]
  let mut seen : NameSet := {}
  for arg in args do
    let name := arg.toName
    unless isProject name do throw <| IO.userError s!"Unexpected module {name}"
    let file ← findOLean name
    let mut paths := #[file]
    let server := OLeanLevel.server.adjustFileName file
    if ← server.pathExists then
      paths := paths.push server
      let priv := OLeanLevel.private.adjustFileName file
      if ← priv.pathExists then paths := paths.push priv
    let parts ← readModuleDataParts paths
    let some (data, _) := parts.back? | throw <| IO.userError s!"No data for {name}"
    let some (publicData, _) := parts[0]? | throw <| IO.userError s!"No public data for {name}"
    for imp in publicData.imports do
      if isProject imp.module then
        unless seen.contains imp.module do
          throw <| IO.userError s!"{name} was listed before its import {imp.module}"
      else if !external.contains imp then
        external := external.push imp
    modules := modules.push (name,data)
    seen := seen.insert name
  let (_, importState) ← importModulesCore external |>.run
  let mut env ← finalizeImport importState external {} 0 false false (isModule := true)
  for m in env.header.moduleNames do
    if isProject m then throw <| IO.userError s!"Unexpected preloaded project module {m}"
  let out ← IO.getStdout
  for (name, data) in modules do
    let mut declarations : Std.HashMap Name ConstantInfo := {}
    for n in data.constNames, ci in data.constants do
      if (env.find? n).isSome then throw <| IO.userError s!"Already present before replay: {n}"
      declarations := declarations.insert n ci
    env ← env.replay declarations
    out.putStrLn s!"replaying {name}"
    out.flush
  env.freeRegions
