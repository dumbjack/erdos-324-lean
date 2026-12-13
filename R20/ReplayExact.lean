/-
Exact-module driver for the Lean 4.34.1 bundled LeanChecker kernel replay.
The two replay routines below are adapted from src/lean/LeanChecker.lean
(Apache-2.0, Kim Morrison and Sebastian Ullrich). The sole change is direct
module selection instead of recursively enumerating every olean on LEAN_PATH.
This is a same-kernel replay, not an independent third-party kernel.
-/
import Lean.CoreM
import Lean.Replay
open Lean

unsafe def replayExactFromImports (module : Name) : IO Unit := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' does not exist"
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
  let (mod, _) := parts[0]
  let (_, s) ← importModulesCore mod.imports |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (isModule := true)
  let mut newConstants := {}
  for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
    newConstants := newConstants.insert name ci
  discard <| env.toKernelEnv.replay newConstants
  env.freeRegions

unsafe def replayExactFromFresh (module : Name) : IO Unit := do
  Lean.withImportModules #[{module}] {} fun env => do
    discard <| (← mkEmptyEnvironment).toKernelEnv.replay env.constants.map₁

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let (flags, args) := args.partition fun s => s.startsWith "-"
  let fresh : Bool := flags.contains "--fresh"
  for arg in args do
    let m := arg.toName
    IO.println s!"replay {m}; fresh={fresh}"
    if fresh then replayExactFromFresh m else replayExactFromImports m
    IO.println s!"PASS {m}"
  return 0
