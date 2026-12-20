/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Plan
public import SpectralSoundness.State.Energy

/-!
# Logical energy of a packet plan

The logical register has one qubit per padded wire, before sharing or after decoding.
Each occurrence contributes its own rejection projector, even when two rows coincide.
There is no division by the number of retained rows.

* `logicalProjector` places one test in port order; `logical` sums these tests.
* `jointExpectation_logical` adds the `logicalCost` of each row on the same joint state.
* `groundEnergy_mul_mass_le_sum_logicalCost` applies even to a branch of mass zero.
* `logical_groundEnergy_zero_iff` supplies the common witness needed before sharing.
-/

public section

namespace SpectralSoundness.Physical.Plan

open Hamiltonian
open scoped Matrix

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I)

/-- The qubit rejection test on the declared ports, acting by identity elsewhere. -/
@[expose] noncomputable def logicalProjector (i : I) :
    {A : QuditOperator 2 (Fin N) // IsOrthogonalProjector A} :=
  embedProjector (p.row i).ports (p.row i).reject

/-- Rejected mass of one occurrence, retaining every column of the reference. -/
@[expose] noncomputable def logicalCost (i : I) {β : Type*} [Fintype β]
    (ψ : Matrix (Fin N → Fin 2) β ℂ) : ℝ :=
  mass ((p.logicalProjector i).1 * ψ)

variable [Fintype I]

/-- Every occurrence has coefficient one, including repetitions of a local test. -/
@[expose] noncomputable def logical : {A : QuditOperator 2 (Fin N) // A.IsHermitian} :=
  weightedProjectors p.logicalProjector (fun _ ↦ 1)

/-- The cost sum is an expectation on a single state, without a commutation hypothesis. -/
theorem jointExpectation_logical {β : Type*} [Fintype β] (ψ : Matrix (Fin N → Fin 2) β ℂ) :
    jointExpectation p.logical.1 ψ = ∑ i, p.logicalCost i ψ := by
  simp only [logical, jointExpectation_weightedProjectors, one_mul, logicalCost]

/-- Rayleigh bound with the branch probability on the left, so no branch is discarded. -/
theorem groundEnergy_mul_mass_le_sum_logicalCost {β : Type*} [Fintype β]
    (ψ : Matrix (Fin N → Fin 2) β ℂ) :
    groundEnergy p.logical * mass ψ ≤ ∑ i, p.logicalCost i ψ := by
  rw [← p.jointExpectation_logical]
  exact groundEnergy_mul_mass_le_jointExpectation p.logical ψ

/-- A finite reference cannot lower the energy of a normalized logical state. -/
theorem groundEnergy_le_sum_logicalCost {β : Type*} [Fintype β]
    (ψ : Matrix (Fin N → Fin 2) β ℂ) (hψ : mass ψ = 1) :
    groundEnergy p.logical ≤ ∑ i, p.logicalCost i ψ := by
  simpa only [hψ, mul_one] using p.groundEnergy_mul_mass_le_sum_logicalCost ψ

/-- Zero energy is equivalent to one nonzero vector passing every logical test. -/
theorem logical_groundEnergy_zero_iff :
    groundEnergy p.logical = 0 ↔
      ∃ v ≠ (0 : (Fin N → Fin 2) → ℂ), ∀ i, (p.logicalProjector i).1 *ᵥ v = 0 := by
  -- Unit weights keep every occurrence in the common kernel condition.
  rw [logical, weightedProjectors_groundEnergy_zero_iff _ _ (fun _ ↦ zero_le_one)]
  simp only [zero_lt_one, forall_const]

end SpectralSoundness.Physical.Plan

end
