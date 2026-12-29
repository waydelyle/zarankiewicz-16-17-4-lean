/-
Kernel replay, type equality, and direct axiom-walk auditor for Zarankiewicz1617.
Uses the exact same verification primitives as daniel-munro/leaps-in-bounds
`scripts/check_lean.lean`:
1. Replays EVERY declaration in every `Zarankiewicz1617.*` module through the
   Lean 4.36.0 kernel (`Environment.replay`) on top of an environment importing
   only the trusted modules (Mathlib + `LeapsInBounds.Statements.Zarankiewicz`).
2. Checks `Zarankiewicz1617.upper163_of_upper145` and `Zarankiewicz1617.upper181_of_upper145`
   against expressions built directly from the trusted constant
   `LeapsInBounds.Zarankiewicz.UpperBound` (both syntactic equality and `Kernel.isDefEqGuarded`),
   plus negative controls with wrong numerals.
3. Directly traverses every constant reachable from both theorems (without trusting
   cached axiom lists) and verifies that all axioms lie in
   `[propext, Classical.choice, Quot.sound]`.
-/
import Lean

open Lean

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def directDeps (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.axiomInfo v) => v.type.getUsedConstants
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.thmInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.ctorInfo v) => v.type.getUsedConstants
  | some (.recInfo v) => v.type.getUsedConstants
  | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
  | some (.quotInfo _) | none => #[]

def collectUsedAxioms (env : Environment) (root : Name) : List Name := Id.run do
  let mut seen : NameSet := NameSet.empty.insert root
  let mut stack : List Name := [root]
  let mut axioms : List Name := []
  while true do
    let c :: rest := stack | break
    stack := rest
    if let some (.axiomInfo _) := env.find? c then
      axioms := c :: axioms
    for d in directDeps env c do
      unless seen.contains d do
        seen := seen.insert d
        stack := d :: stack
  return axioms.mergeSort (fun a b => a.toString < b.toString)

def isProofModule (module : Name) : Bool :=
  (`Zarankiewicz1617).isPrefixOf module || module == `Official

def replayAllProofModules (env : Environment) : IO Nat := do
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  let mut modCount : Nat := 0
  for module in env.header.moduleNames, data in env.header.moduleData do
    if isProofModule module then
      modCount := modCount + 1
      for name in data.constNames, info in data.constants do
        newConstants := newConstants.insert name info
  let trusted := env.header.moduleNames.filter (!isProofModule ·)
  let base ← importModules (trusted.map ({ module := · })) {}
  IO.println s!"Replaying {newConstants.size} declarations across {modCount} proof modules through the Lean 4 kernel..."
  discard <| base.toKernelEnv.replay newConstants
  return newConstants.size

def mkUpperBound (n t k : Nat) : Expr :=
  mkAppN (mkConst `LeapsInBounds.Zarankiewicz.UpperBound) #[mkNatLit n, mkNatLit t, mkNatLit k]

def mkImp (a b : Expr) : Expr :=
  mkForall `_ BinderInfo.default a b

def checkTheorem (env : Environment) (thmName proofMod : Name) (expected : Expr)
    (negTargets : List (String × Expr)) : IO Unit := do
  let stmtName := `LeapsInBounds.Zarankiewicz.UpperBound
  let stmtMod := `LeapsInBounds.Statements.Zarankiewicz
  unless (env.getModuleIdxFor? stmtName).isSome &&
      env.getModuleIdxFor? stmtName == env.getModuleIdx? stmtMod do
    throw <| .userError s!"Trusted statement {stmtName} is not declared in {stmtMod}"
  let some info := env.find? thmName
    | throw <| .userError s!"Unknown theorem {thmName}"
  unless env.getModuleIdxFor? thmName == env.getModuleIdx? proofMod do
    throw <| .userError s!"{thmName} is not declared in {proofMod}"
  let .thmInfo val := info
    | throw <| .userError s!"{thmName} is not a theorem"
  unless val.levelParams.isEmpty do
    throw <| .userError s!"{thmName} has universe parameters"
  let synEq := val.type == expected
  let defEq := Kernel.isDefEqGuarded env {} val.type expected
  unless defEq do
    throw <| .userError s!"Type mismatch for {thmName}: got `{val.type}`, expected `{expected}`"
  let axioms := collectUsedAxioms env thmName
  let bad := axioms.filter fun ax => !(ax ∈ allowedAxioms)
  unless bad.isEmpty do
    throw <| .userError s!"Disallowed axioms in {thmName}: {bad}"
  IO.println s!"PASS theorem {thmName}"
  IO.println s!"  module={proofMod} syntacticEq={synEq} kernelDefEq={defEq}"
  IO.println s!"  axioms={axioms}"
  for (label, badExpr) in negTargets do
    if Kernel.isDefEqGuarded env {} val.type badExpr then
      throw <| .userError s!"Negative control failed: {thmName} matched {label}"
    IO.println s!"  negative control rejected: {label}"

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let checkOfficial := args.contains "--official"
  let modules : Array Import :=
    if checkOfficial then
      #[{ module := `LeapsInBounds.Statements.Zarankiewicz },
        { module := `Zarankiewicz1617.Main },
        { module := `Official }]
    else
      #[{ module := `LeapsInBounds.Statements.Zarankiewicz },
        { module := `Zarankiewicz1617.Main }]
  let env ← importModules modules {}
  let declCount ← replayAllProofModules env
  IO.println s!"PASS kernel replay ({declCount} declarations accepted by Lean 4.36.0 kernel)"
  checkTheorem env `Zarankiewicz1617.upper163_of_upper145 `Zarankiewicz1617.Main
    (mkImp (mkUpperBound 15 4 145) (mkUpperBound 16 4 163))
    [("UpperBound 16 4 162", mkImp (mkUpperBound 15 4 145) (mkUpperBound 16 4 162)),
     ("UpperBound 16 4 164", mkImp (mkUpperBound 15 4 145) (mkUpperBound 16 4 164))]
  checkTheorem env `Zarankiewicz1617.upper181_of_upper145 `Zarankiewicz1617.Main
    (mkImp (mkUpperBound 15 4 145) (mkUpperBound 17 4 181))
    [("UpperBound 17 4 180", mkImp (mkUpperBound 15 4 145) (mkUpperBound 17 4 180)),
     ("UpperBound 17 4 182", mkImp (mkUpperBound 15 4 145) (mkUpperBound 17 4 182))]
  if checkOfficial then
    checkTheorem env `Zarankiewicz1617.official_upper163 `Official
      (mkUpperBound 16 4 163)
      [("UpperBound 16 4 162", mkUpperBound 16 4 162)]
    checkTheorem env `Zarankiewicz1617.official_upper181 `Official
      (mkUpperBound 17 4 181)
      [("UpperBound 17 4 180", mkUpperBound 17 4 180)]
  IO.println "ALL KERNEL REPLAY, TYPE, AND AXIOM CHECKS PASSED."
  return 0
