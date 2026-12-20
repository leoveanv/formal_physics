/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

import Lean

/-!
# Check the compiled swap-sampler library

The library does not import this program. Run it from the Lake package with
`lake env lean --run Verify.lean` after the warning-free build.

The source inventory must agree with the modules reached from `CombinatorialSoundness`.
The root itself must be declaration-free. For each library declaration, including private
helpers, `Lean.collectAxioms` checks the transitive assumptions. The four named results are
also required to exist as theorems. Finally `leanchecker` replays each submodule separately
against its imports. Replay alone cannot rule out an added assumption.
-/

public section

open Lean

private def results : Array Name := #[
  `CombinatorialSoundness.combinatorialSoundness,
  `CombinatorialSoundness.violated_weight_amplification,
  `CombinatorialSoundness.combinatorialSoundnessH,
  `CombinatorialSoundness.Expanders.AffineSquare.hlwAffineExpander]

private def checked (cmd : String) (args : Array String) : IO Unit := do
  let child ← IO.Process.spawn { cmd, args }
  let status ← child.wait
  unless status == 0 do
    let command := String.intercalate " " (cmd :: args.toList)
    throw <| IO.userError (command ++ " exited with " ++ toString status)

-- A second installation must not supply a module missing from this build.
private def localArtifacts (mod : Name) : IO Unit := do
  let file := modToFilePath ".lake/build/lib/lean" mod "olean"
  unless (← IO.FS.realPath (← findOLean mod)) == (← IO.FS.realPath file) do
    throw <| IO.userError (toString mod ++ " did not resolve to " ++ file.toString)
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let part := level.adjustFileName file
    unless ← part.pathExists do
      throw <| IO.userError ("Missing compiled module part: " ++ part.toString)

private def sources : IO (Array Name) := do
  let files ← System.FilePath.walkDir "CombinatorialSoundness"
  let modules ← (files.filter (·.extension == some "lean")).mapM (moduleNameOfFileName · none)
  unless modules.size == 74 do
    throw <| IO.userError ("Expected 74 library submodules, found " ++ toString modules.size)
  for mod in modules.push `CombinatorialSoundness do
    localArtifacts mod
  return modules.qsort Name.lt

-- Use the defining module, not a declaration's namespace, to identify project constants.
private def declarations (env : Environment) (sources : Array Name) : IO (Array Name) := do
  let mut modules := #[]
  let mut names := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `CombinatorialSoundness then
      unless data.constNames.isEmpty do
        throw <| IO.userError "CombinatorialSoundness.lean must only re-export modules"
    else if mod.getRoot == `CombinatorialSoundness then
      modules := modules.push mod
      names := names ++ data.constNames
  unless modules.qsort Name.lt == sources do
    throw <| IO.userError "The compiled import graph does not match the library sources"
  for name in results do
    unless names.contains name && (env.find? name matches some (.thmInfo _)) do
      throw <| IO.userError ("Missing theorem: " ++ toString name)
  return names

private def audit (names : Array Name) : CoreM Unit := do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let used ← collectAxioms name
    for ax in used do
      unless allowed.contains ax do
        throwError (toString name ++ " depends on an unexpected axiom: " ++ toString ax)
    if results.contains name then
      IO.println (toString name ++ ": " ++ String.intercalate ", " (used.toList.map toString))
  IO.println ("Axiom audit: PASS (" ++ toString names.size ++ " declarations)")
  (← IO.getStdout).flush

private def replay (modules : Array Name) : IO Unit := do
  for mod in modules do
    checked "leanchecker" #["--verbose", mod.toString]
  IO.println ("Kernel replay: PASS (" ++ toString modules.size ++ " modules)")

/-- Require current artifacts before inspecting their assumptions and replaying their proofs. -/
def main : IO Unit := do
  checked "lake" #["--wfail", "build", "--no-build", "CombinatorialSoundness"]
  initSearchPath (← findSysroot)
  let modules ← sources
  let env ← importModules #[{ module := `CombinatorialSoundness }] {} (loadExts := false)
  let names ← declarations env modules
  discard <| (audit names).toIO { fileName := "Verify.lean", fileMap := default } { env }
  replay modules

end
