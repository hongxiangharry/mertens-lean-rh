import Lean.Replay
import Lean.Setup

/-!
Standalone Lean 4.36 kernel `.olean` replayer with `ModuleSetup.importArts` support.
Runs the exact same `Lean.Kernel.Environment.replay` pass as `leanchecker`, while
honoring `setup.json` `importArts` for single-file `.olean` dependencies that do not
ship `.olean.server` / `.olean.private` sidecar files.

Usage:
  lean -j1 --run KernelReplayModule.lean <setup.json> <ModuleName>
-/

open Lean

def main (args : List String) : IO Unit := do
  let [setupPath, modStr] := args
    | throw <| IO.userError "Usage: lean --run KernelReplayModule.lean <setup.json> <ModuleName>"
  initSearchPath (← findSysroot)
  let setup ← ModuleSetup.load setupPath
  let modName := modStr.toName
  let olean ← findOLean modName
  let mut partPaths : Array System.FilePath := #[olean]
  for lvl in #[OLeanLevel.server, OLeanLevel.private] do
    let p := lvl.adjustFileName olean
    if ← p.pathExists then
      partPaths := partPaths.push p
  let parts ← readModuleDataParts partPaths
  let mut imports : Array Import := #[]
  let mut newConsts : Std.HashMap Name ConstantInfo := {}
  let mut partSizes : Array Nat := #[]
  for (mdata, _region) in parts do
    imports := imports ++ mdata.imports
    partSizes := partSizes.push mdata.constNames.size
    for h : i in [0:mdata.constNames.size] do
      let cname := mdata.constNames[i]
      let cinfo := mdata.constants[i]!
      newConsts := newConsts.insert cname cinfo
  let env ← importModules imports {} (trustLevel := 0) (loadExts := false)
    (level := .exported) (arts := setup.importArts)
  let _ ← env.toKernelEnv.replay newConsts
  IO.println s!"KERNEL_REPLAY_OK {modName} | parts={partPaths.size} | part_consts={partSizes.toList} | replayed_unique_consts={newConsts.size}"
