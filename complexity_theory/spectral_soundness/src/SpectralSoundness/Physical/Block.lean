/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Checks
public import SpectralSoundness.Physical.Transfer
public import SpectralSoundness.Physical.DecodeCost
public import SpectralSoundness.Physical.Sum
public import SpectralSoundness.Physical.Connectivity

/-!
# One deterministic packet block and its common decoder

The physical list depends on the input and the fixed exponent. The comparison map
also takes a deleted set, but the original list has no such argument. In particular
the definition of the output does not consult the energy, a solution or the result
of a probe measurement.

* `packetCheck` instantiates the local projectors with the actual scheduled plan.
* `packetOutput` groups the prescribed number of copies at each physical site.
* `repairedState` is one state of the entire padded input. Its reference contains
  the common seed, the reset records and all unused degrees of freedom.
-/

public section

namespace SpectralSoundness.Input

open Schedule Walk

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n)
    {j : ℕ} (hj : 0 < j)

/-- The one-block projector at a named outcome. Tag zero is symmetry and the g other
vertex tags are the logical colors. Every supported pair has a symmetry test. -/
@[expose] noncomputable def packetCheck (r : Check H j) :
    RowProjector (plan H j).dimension r := by
  classical
  exact (plan H j).localCheck (gain_ge_two hj) (plan_proper H j) r

/-- The nontrivial branch of the reduction. Both the bit width and the number of copies
are fixed independently of the size and ground energy of the input. -/
@[expose] noncomputable def packetOutput : Output := amplify H j (packetCheck H hj)

/-- Actual one-block costs before repetition, with the original reference retained. -/
@[expose] noncomputable def packetCost {β : Type} [Fintype β]
    (ψ : Matrix (Fin (activeSide H ^ 2) → Fin (plan H j).dimension) β ℂ) (r : Check H j) : ℝ :=
  checkCost H j (packetCheck H hj) ψ r

open Classical in
/-- The numerical cost is the rejected squared mass of this very physical check. -/
theorem packetCost_eq {β : Type} [Fintype β]
    (ψ : Matrix (Fin (activeSide H ^ 2) → Fin (plan H j).dimension) β ℂ) (r : Check H j) :
    packetCost H hj ψ r =
      mass ((plan H j).globalCheck (gain_ge_two hj) (plan_proper H j) r * ψ) := rfl

variable (D : Finset (Check H j)) {β : Type} [Fintype β]
    (ψ : Matrix (Fin (activeSide H ^ 2) → Fin (plan H j).dimension) β ℂ)

/-- The reference of the repaired state contains every measurement outcome, not just
a branch selected using the input term. -/
abbrev RepairReference (β : Type) :=
  (alphabet k Δ j × alphabet k Δ j) × (plan H j).DecodeReference (walkComponent H D) β

/-- The decoder records only finitely many labels and spectator coordinates. -/
noncomputable instance : Fintype (RepairReference H D β) := by
  classical
  unfold RepairReference
  infer_instance

/-- Decode every wire with one common pair of field symbols, keeping the seed in
an orthogonal register. The state depends on D but not on a logical occurrence. -/
@[expose] noncomputable def repairedState :
    Matrix (Fin (activeSide H ^ 2) → Fin 2) (RepairReference H D β) ℂ := by
  classical
  exact (plan H j).uniformDecode (gain_ge_two hj) (heavyWires H D) (walkComponent H D)
    ((plan H j).regroupState ψ)

/-- Resetting failures, ignoring unused variables and retaining the seed preserve
the entire probability mass. No postselection is needed. -/
theorem mass_repairedState : mass (repairedState H hj D ψ) = mass ψ := by
  classical
  rw [repairedState, Physical.Plan.mass_uniformDecode, Physical.Plan.mass_regroupState]

end SpectralSoundness.Input

end
