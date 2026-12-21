/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Schedule
import SpectralSoundness.Verifier.Printer
import SpectralSoundness.Verifier.CompileRoute
import SpectralSoundness.Verifier.Expand
import SpectralSoundness.Verifier.EmitEvent
import SpectralSoundness.Verifier.HistoryTape

/-!
# Uniform construction of the history instance

For fixed padding and repetition offset, the input to the framed
computation is just the printed verifier. First duplicate that circuit
and synthesize the threshold gates. Next compile the routing by processing
every event in order. The routing subroutine receives neither the final
permutation nor a list of computed locations. Finally prepend the initial
idle time to the schedule and print the ordered history checks.

All intermediate arguments are the exact frames produced by the previous
stage. The bit-RAM compiler can now implement the entire transformation
including termination on malformed verifier tapes.

* `compiled_history` constructs the serialized history from the supplied verifier tape.
-/

public section

namespace SpectralSoundness.Verifier

open Compute

/-- On every actual routing trace the same procedure computes the full
gamma-coded output from the unamplified circuit description. -/
theorem compiled_history (B K : ℕ) :
    Feasible (fun s : Scheduled B ↦ s.circuit.encode) (fun s ↦ s.routed.tape K) := by
  let d := fun s : Scheduled B ↦ Vote.size (repetitions B s.circuit) s.circuit.wires
  let logical := fun s : Scheduled B ↦ amplified B s.circuit
  let physical := fun s : Scheduled B ↦ s.routed
  have copies := (amplify_bits B).reindex (fun s : Scheduled B ↦ s.circuit)
  have swaps := Routing.route_bits_of_steps Routing.emit_bits
    Routing.expand_bits Routing.start_bits (d := d) logical physical (fun s ↦ s.route)
  exact (copies.trans swaps).trans (Plan.tape_feasible physical K)

end SpectralSoundness.Verifier

end
