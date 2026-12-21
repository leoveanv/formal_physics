/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

import Lean
import Lean.Replay

/-!
# Verify the standalone spectral amplification library

Run this program from the Lake root after building SpectralSoundness. Lake must
recognize a current build. Check the source inventory against the local artifacts
and the modules imported by the declaration-free root. For every declaration in
those modules, including generated and private ones, check the transitive axioms.
Require each advertised theorem to exist.

Replay each submodule against its imports in the Lean kernel. The command-line
checker treats a module name as a prefix. For a module that has children, use the
same kernel replay API directly on just that module. Check every other module
in its own process. Neither replay nor the axiom audit verifies the interpretation
of the statement or the mathematical exposition.
-/

public section

open Lean

private def results : Array Name := #[
  `SpectralSoundness.uniform_hard_source,
  `SpectralSoundness.numerical_access,
  `SpectralSoundness.promoted_reader,
  `SpectralSoundness.Access.endpoint_machine,
  `SpectralSoundness.Access.endpoint_value,
  `SpectralSoundness.Access.weighted_error,
  `SpectralSoundness.Access.protocol,
  `SpectralSoundness.Compute.Feasible.compile,
  `SpectralSoundness.Compute.Feasible.of_machine,
  `SpectralSoundness.Compute.Feasible.postfix_machine,
  `SpectralSoundness.PolyTime.composition,
  `SpectralSoundness.History.Timeline.form_identity,
  `SpectralSoundness.History.history_reader,
  `SpectralSoundness.Verifier.Vote.compress,
  `SpectralSoundness.Verifier.majority_exp,
  `SpectralSoundness.Verifier.Routing.clean_equiv,
  `SpectralSoundness.Verifier.Routing.route_uses,
  `SpectralSoundness.Verifier.Scheduled.yes_bound,
  `SpectralSoundness.Verifier.Scheduled.no_bound,
  `SpectralSoundness.Verifier.compiled_history,
  `SpectralSoundness.Verifier.reduce_of_printer,
  `SpectralSoundness.legal_history_bound,
  `SpectralSoundness.majority_wrong_bound,
  `SpectralSoundness.clocked_scalar_promotion,
  `SpectralSoundness.stack_access,
  `SpectralSoundness.Generator.taggedStream_clock,
  `SpectralSoundness.Reduction.Postfix.execute_dense,
  `SpectralSoundness.Generator.scalar_dispatch,
  `SpectralSoundness.Generator.scalar_matrices,
  `SpectralSoundness.History.Clock.guarded_update,
  `SpectralSoundness.History.mass_le_raw,
  `SpectralSoundness.History.density_lower,
  `SpectralSoundness.History.raw_trial,
  `SpectralSoundness.History.trial_mass,
  `SpectralSoundness.History.density_upper,
  `SpectralSoundness.History.odd_stopping_bound,
  `SpectralSoundness.general_spectral_amplification,
  `SpectralSoundness.positive_packet_amplification,
  `SpectralSoundness.fixed_factor_amplification,
  `SpectralSoundness.Input.promoted_packet_bounds,
  `SpectralSoundness.Input.normalizedEnergy_promoteScalars,
  `SpectralSoundness.Physical.Plan.activatedReject_mul_encoded_eq_chargedCopy,
  `SpectralSoundness.Physical.Plan.word_active_unique,
  `SpectralSoundness.Physical.Plan.sum_color_mass_le,
  `SpectralSoundness.Repetition.groundEnergy_repeatedEnsemble_le,
  `SpectralSoundness.packet_deletion,
  `SpectralSoundness.packet_completeness,
  `SpectralSoundness.Reserve.common_reserve,
  `SpectralSoundness.Packets.affine_erasure,
  `SpectralSoundness.Walk.square_gap,
  `SpectralSoundness.Expanders.AffineSquare.hlwAffineExpander,
  `SpectralSoundness.Generator.compiled_output,
  `SpectralSoundness.Generator.generated_count_le,
  `SpectralSoundness.Generator.generated_weight,
  `SpectralSoundness.Generator.indexedRun_cached,
  `SpectralSoundness.Generator.local_access,
  `SpectralSoundness.Schedule.threshold_order,
  `SpectralSoundness.Schedule.binaryThreshold_value,
  `SpectralSoundness.Schedule.binaryThreshold_cost]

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
  let files ← System.FilePath.walkDir "SpectralSoundness"
  let modules ← (files.filter (·.extension == some "lean")).mapM (moduleNameOfFileName · none)
  unless modules.size == 450 do
    throw <| IO.userError ("Expected 450 library submodules, found " ++ toString modules.size)
  for mod in modules.push `SpectralSoundness do
    localArtifacts mod
  return modules.qsort Name.lt

-- Use the defining module, not a declaration's namespace, to identify project constants.
private def declarations (env : Environment) (sources : Array Name) : IO (Array Name) := do
  let mut modules := #[]
  let mut names := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `SpectralSoundness then
      unless data.constNames.isEmpty do
        throw <| IO.userError "SpectralSoundness.lean must only re-export modules"
    else if mod.getRoot == `SpectralSoundness then
      modules := modules.push mod
      names := names ++ data.constNames
  unless modules.qsort Name.lt == sources do
    throw <| IO.userError "The compiled import graph does not match the library sources"
  for name in results do
    unless names.contains name && (env.find? name matches some (.thmInfo _)) do
      throw <| IO.userError ("Missing theorem: " ++ toString name)
  return names

-- The union of the dependency closures is allowed exactly when every closure is.
-- Start with every project declaration, including those unused by the main proof.
private def auditUnion (env : Environment) (names allowed : Array Name) : IO Unit := do
  let mut seen := ({} : NameSet)
  let mut todo := names.toList
  while !todo.isEmpty do
    let name :: rest := todo | throw <| IO.userError "Empty dependency queue"
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some c := env.find? name | throw <| IO.userError ("Missing constant: " ++ toString name)
    if c matches .axiomInfo _ then
      unless allowed.contains name do
        throw <| IO.userError ("Unexpected axiom: " ++ toString name)
    todo := c.getUsedConstantsAsSet.toList ++ todo
    if let .recInfo r := c then
      for rule in r.rules do
        todo := rule.rhs.getUsedConstants.toList ++ todo

-- Report each named result separately with Lean's own transitive axiom collector.
private def audit (names : Array Name) : CoreM Unit := do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  auditUnion (← getEnv) names allowed
  for name in results do
    let used ← collectAxioms name
    for ax in used do
      unless allowed.contains ax do
        throwError (toString name ++ " depends on an unexpected axiom: " ++ toString ax)
    IO.println (toString name ++ ": " ++ String.intercalate ", " (used.toList.map toString))
  IO.println ("Axiom audit: PASS (" ++ toString names.size ++ " declarations)")
  (← IO.getStdout).flush

-- Match the pinned LeanChecker's replay from imports without its prefix search.
-- The private part subsumes the public and server parts, including hidden proofs.
private def replayExact (mod : Name) : IO Unit := do
  let file ← findOLean mod
  let parts ← readModuleDataParts #[file, OLeanLevel.server.adjustFileName file,
    OLeanLevel.private.adjustFileName file]
  let #[(base, _), _, (data, _)] := parts
    | throw <| IO.userError ("Incomplete module: " ++ toString mod)
  let imports := base.imports
  let (_, state) ← (importModulesCore imports).run
  let env ← finalizeImport state imports {} 0 false false (isModule := true)
  let mut entries := {}
  for name in data.constNames, info in data.constants do
    entries := entries.insert name info
  discard <| env.toKernelEnv.replay entries

-- A CLI invocation must confirm exactly one name. An empty successful run is not evidence.
private def replayLeaf (mod : Name) : IO Unit := do
  let result ← IO.Process.output {
    cmd := "leanchecker", args := #["--verbose", mod.toString]
    env := #[("LEAN_NUM_THREADS", some "1")] }
  let expected := "replaying " ++ toString mod
  unless result.exitCode == 0 && result.stdout.trimAscii.toString == expected &&
      result.stderr.isEmpty do
    throw <| IO.userError ("Replay failed: " ++ toString mod ++ " (" ++
      toString result.exitCode ++ ")\n" ++ result.stdout ++ result.stderr)

-- Bounded groups limit the number of simultaneous independent Mathlib imports.
private def replay (modules : Array Name) (jobs : Nat) : IO Unit := do
  for start in [:modules.size] do
    if start % jobs != 0 then continue
    let mut group := #[]
    for mod in modules.extract start (start + jobs) do
      let action := if modules.any (fun m => m != mod && mod.isPrefixOf m) then
          replayExact mod
        else
          replayLeaf mod
      group := group.push (mod, ← IO.asTask action)
    for (mod, task) in group do
      if let .error e := task.get then throw e
      IO.println ("replayed " ++ toString mod)
      (← IO.getStdout).flush
  IO.println ("Kernel replay: PASS (" ++ toString modules.size ++ " modules)")

/-- Check the build, inputs and assumptions before replaying every library module.
The optional integer sets the maximum number of concurrent checks, not their scope. -/
def main (args : List String) : IO Unit := do
  let jobs := match args with
    | [] => 1
    | [s] => s.toNat?.getD 0
    | _ => 0
  unless 1 ≤ jobs && jobs ≤ 6 do
    throw <| IO.userError "Usage: lake env lean --run Verify.lean [jobs: 1 to 6]"
  checked "lake" #["--wfail", "build", "--no-build", "SpectralSoundness"]
  initSearchPath (← findSysroot)
  let modules ← sources
  let env ← importModules #[{ module := `SpectralSoundness }] {} (loadExts := false)
  let names ← declarations env modules
  discard <| (audit names).toIO { fileName := "Verify.lean", fileMap := default } { env }
  replay modules jobs

end
