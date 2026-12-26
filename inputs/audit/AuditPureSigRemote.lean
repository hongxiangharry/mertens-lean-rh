module
import PureMathlibMertensLower
public meta import Lean.Util.CollectAxioms
public meta import Lean.Util.FoldConsts
public meta import Lean.Elab.Command

run_cmd do
  let env := ← Lean.getEnv
  -- Check that ONLY Mathlib/Init/Std/Lean/Batteries/Qq/Aesop/ProofWidgets/Plausible/ImportGraph/LeanSearchClient
  -- plus PureMathlibMertensLower itself are loaded in public-only import mode!
  let mut nonLib : Array Lean.Name := #[]
  for m in env.header.moduleNames do
    let r := m.getRoot.toString
    if !(r ∈ ["Init", "Std", "Lean", "Mathlib", "Batteries", "Qq", "Aesop",
              "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient", "Lake",
              "PureMathlibMertensLower"]) then
      nonLib := nonLib.push m
  if !nonLib.isEmpty then
    throwError "NON-MATHLIB PUBLIC IMPORTS LEAKED: {nonLib}"
  Lean.logInfo s!"PUBLIC_IMPORT_CLOSURE_OK | non_mathlib_public_modules=0 (excluding self)"

  for t in [`MertensFullGrid.PureMathlib.globalMertensStrictLower,
            `MertensFullGrid.PureMathlib.frozenWindowMertensLower,
            `MertensFullGrid.PureMathlib.globalChebyshevGap] do
    let some info := env.find? t | throwError "missing {t}"
    let mut bad : Array (Lean.Name × Option Lean.Name) := #[]
    for c in info.type.getUsedConstantsAsSet do
      let m? := (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i]!
      let ok := match m? with
        | some m => m.getRoot.toString ∈ ["Init", "Std", "Mathlib", "Batteries", "Qq", "Aesop"]
        | none => false
      if !ok then bad := bad.push (c, m?)
    if !bad.isEmpty then
      throwError "NON-MATHLIB CONSTANTS IN PUBLIC SIGNATURE OF {t}: {bad}"
    let axs := (← Lean.collectAxioms t).toList.mergeSort (fun a b => a.toString < b.toString)
    Lean.logInfo s!"PURE_SIG_OK {t} | type_consts={info.type.getUsedConstantsAsSet.size} | non_mathlib_in_type=0 | axioms={axs}"
