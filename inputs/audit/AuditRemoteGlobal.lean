module
import all GlobalMertensLower
import all LeftCertified
import all MiddleCertified
import all Band256
import all Conjectures.Goldbach.RHFourWheelMertensLower
public meta import Lean.Util.FoldConsts
public meta import Lean.Util.CollectAxioms
public meta import Lean.Elab.Command

/-!
End-to-end pure-Mathlib constant-graph & axiom audit for the compiled full-window
`GlobalMertensLower.olean` from an isolated build (`x > 10^12`, including `10^12 < x ≤ 10^15`).

Uses Lean 4.36 `module` + `import all` + `isModule: true` setup JSON so it reads both
private proof bodies AND single-`.olean` FFT data artifacts (`FFTMatrixData.olean` etc.),
executed with all external project build directories excluded from `LEAN_PATH`.
-/

meta def isLibraryPrefix (m : Lean.Name) : Bool :=
  let root := m.getRoot.toString
  root ∈ ["Init", "Std", "Lean", "Mathlib", "Batteries", "Qq", "Aesop",
          "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient", "Lake"]

meta def isForbiddenName (n : Lean.Name) : Bool :=
  let s := n.toString
  s == "New.grh" || s == "riemannHypothesis" || s == "sorryAx" ||
  (s.splitOn "GRHSource").length > 1 ||
  (s.splitOn "Task647").length > 1 ||
  (s.splitOn "Taskafbf").length > 1 ||
  (s.splitOn "New.grh").length > 1 ||
  (s.splitOn "ResearchSupport").length > 1

meta def auditNonLibraryClosure (env : Lean.Environment) (start : Lean.Name) :
    List Lean.Name × List Lean.Name × Nat := Id.run do
  let mut queue := #[start]
  let mut visited : Std.HashSet Lean.Name := ({} : Std.HashSet Lean.Name).insert start
  let mut forbidden : Std.HashSet Lean.Name := {}
  let mut localMods : Std.HashSet Lean.Name := {}
  let mut cursor := 0
  while cursor < queue.size do
    let n := queue[cursor]!
    cursor := cursor + 1
    if isForbiddenName n then
      forbidden := forbidden.insert n
    let mut isLib := false
    if let some ix := env.getModuleIdxFor? n then
      let modName := env.header.moduleNames[ix]!
      if isForbiddenName modName then
        forbidden := forbidden.insert modName
      if isLibraryPrefix modName then
        isLib := true
      else
        localMods := localMods.insert modName
    if isLib then
      continue
    let some info := env.find? n | continue
    for d in info.getUsedConstantsAsSet do
      if isForbiddenName d then
        forbidden := forbidden.insert d
      if !visited.contains d then
        visited := visited.insert d
        queue := queue.push d
  let sortNames (s : Std.HashSet Lean.Name) :=
    s.toList.mergeSort (fun a b => a.toString < b.toString)
  return (sortNames localMods, sortNames forbidden, visited.size)

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← Lean.getEnv).setExporting false
  let mut headerNonLib := 0
  let mut headerConjectures : Array Lean.Name := #[]
  for m in env.header.moduleNames do
    if isForbiddenName m then
      throwError "FORBIDDEN MODULE IN ENVIRONMENT HEADER: {m}"
    if !isLibraryPrefix m then
      headerNonLib := headerNonLib + 1
      if m.getRoot == `Conjectures then
        headerConjectures := headerConjectures.push m
  let sortedConj := headerConjectures.toList.mergeSort (fun a b => a.toString < b.toString)
  Lean.logInfo s!"HEADER_TOTAL_MODULES={env.header.moduleNames.size} HEADER_NON_LIB_MODULES={headerNonLib}"
  Lean.logInfo s!"HEADER_CONJECTURES_MODULES ({sortedConj.length}): {sortedConj}"

  let targets : List Lean.Name := [
    `MertensFullGrid.Global.globalChebyshevGap,
    `MertensFullGrid.Global.globalMertensStrictLower,
    `MertensFullGrid.Global.frozenWindowMertensLower,
    `MertensFullGrid.LeftCert.leftCertified,
    `MertensFullGrid.Fast.middleCertified,
    `MertensAdaptive.Band256.fourRoots,
    `MertensAdaptive.Band256.budget,
    `MertensAdaptive.Band256.lower,
    `Conjectures.Goldbach.RHFourWheelMertensLowerFrom
  ]
  let allowedAxioms : List Lean.Name := [`propext, `Classical.choice, `Quot.sound]
  for t in targets do
    if (env.find? t).isNone then
      throwError "MISSING TARGET CONSTANT: {t}"
    let axsArr ← Lean.collectAxioms t
    let axs := axsArr.toList.mergeSort (fun a b => a.toString < b.toString)
    for ax in axs do
      if !(ax ∈ allowedAxioms) then
        throwError "DISALLOWED AXIOM REACHABLE FROM {t}: {ax}"
    let (mods, forb, visited) := auditNonLibraryClosure env t
    if !forb.isEmpty then
      throwError "FORBIDDEN CONSTANTS REACHABLE FROM {t}: {forb}"
    let conjMods := mods.filter (fun m => m.getRoot == `Conjectures)
    Lean.logInfo s!"AUDIT_OK {t} | axioms={axs} | local_closure={visited} | non_lib_mods={mods.length} | conjectures_mods({conjMods.length})={conjMods}"
