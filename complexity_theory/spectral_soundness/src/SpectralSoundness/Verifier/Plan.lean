/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Action
public import SpectralSoundness.History.Timeline

/-!
# Work circuits with a list of initialized wires

The source verifier uses an initial witness segment. Once several
copies share the work register, their witness wires need not be
consecutive. A layout therefore names exactly the distinct wires
initialized to zero and the wire to be measured at the end. No bound
on the performance of a verifier is part of this layout.

* `Plan` fixes the work and clean positions, circuit and readout.
* `outcome` gives the measured mass; `uses` records the wire incidences.
-/

@[expose] public section

namespace SpectralSoundness.Verifier

open History

/-- A circuit whose ancillary positions are allowed to be interleaved with
arbitrary witness positions. -/
structure Plan (d : ℕ) where
  /-- All elementary or physical work steps in chronological order. -/
  steps : List (Step d)
  /-- The wires initialized to zero, in test order. -/
  zeros : List (Fin d)
  /-- There is at most one initialization test per work wire. -/
  distinct : zeros.Nodup
  /-- The wire whose value one means acceptance. -/
  output : Fin d

/-- Number of operand occurrences, not the number of distinct operands. -/
def operands {d : ℕ} (gs : List (Step d)) : ℕ :=
  (gs.map fun g ↦ g.gate.arity).sum

namespace Plan

variable {d : ℕ} (P : Plan d)

/-- An initialized vector may have arbitrary amplitudes on the remaining wires. -/
def clean (y : Work d → ℂ) : Prop :=
  ∀ z, (∃ i ∈ P.zeros, z i = 1) → y z = 0

/-- Mass with the final bit set to the specified result, without normalization. -/
noncomputable def outcome (b : Fin 2) (y : Work d → ℂ) : ℝ :=
  ∑ z : Work d, if z P.output = b then ‖execute P.steps y z‖ ^ 2 else 0

/-- Elementary gate incidence counts occurrences, including routing operations. -/
def uses (i : Fin d) : ℕ :=
  (P.steps.filter fun g ↦ i.val ∈ Timeline.workPorts g).length

end Plan

end SpectralSoundness.Verifier

end
