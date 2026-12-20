/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Input
public import SpectralSoundness.Physical.Logical

/-!
# Logical energy on the padded square

The plan places the active wire table on the square and then numbers the vertices
in row-major order. Composing these two embeddings adds only idle qubits. Without a
scalar identity, the original register and the padded one therefore have identical
ground energy, even when no positive-arity occurrences remain.

* `logical_eq_embed_activeHamiltonian` identifies the actual plan operator row by row.
* `groundEnergy_logical_eq` and `input_groundEnergy_zero_iff_logical` transport the
  minimum and the common-kernel criterion across both choices of idle register.
* `input_density_le_sum_logicalCost_div` compares a single joint state to the input
  energy density, keeping the original denominator.
-/

public section

namespace SpectralSoundness.Input

open Hamiltonian
open scoped Matrix

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n) (j : ℕ)

/-- Embedding a dense row into the numbered square preserves the order of its ports. -/
theorem logicalProjector_eq_embed_activeProjector (i : Fin (nonemptyIndices H).length) :
    ((plan H j).logicalProjector i).1 =
      embedOperator ((squareWire H).trans (squareIndex H).toEmbedding) (activeProjector H i).1 :=
  (embedOperator_trans (reindexedPlace H ((nonemptyIndices H).get i)) (retainedLiteral H i).1
    ((squareWire H).trans (squareIndex H).toEmbedding)).symm

/-- Padding acts on the entire unweighted sum by tensoring with the idle identity. -/
theorem logical_eq_embed_activeHamiltonian :
    (plan H j).logical.1 =
      embedOperator ((squareWire H).trans (squareIndex H).toEmbedding) (activeHamiltonian H).1 := by
  simp only [Physical.Plan.logical, activeHamiltonian, weightedProjectors, one_smul,
    embedOperator_sum, logicalProjector_eq_embed_activeProjector]

/-- In the absence of a scalar rejection, padding and compression preserve the minimum. -/
theorem groundEnergy_logical_eq (h : hasScalarOne H = false) :
    groundEnergy (plan H j).logical = groundEnergy (inputHamiltonian H) := by
  -- The two registers need not have comparable sizes; both extend the active register.
  rw [groundEnergy_active_eq H h]
  exact groundEnergy_embed _ _ _ (logical_eq_embed_activeHamiltonian H j)

/-- Exact completeness starts with a single common zero on the numbered logical wires. -/
theorem input_groundEnergy_zero_iff_logical (h : hasScalarOne H = false) :
    groundEnergy (inputHamiltonian H) = 0 ↔
      ∃ v ≠ (0 : (Fin (activeSide H ^ 2) → Fin 2) → ℂ),
        ∀ i, ((plan H j).logicalProjector i).1 *ᵥ v = 0 := by
  rw [← groundEnergy_logical_eq H j h]
  exact (plan H j).logical_groundEnergy_zero_iff

/-- The input minimum bounds the sum of logical rejections on any normalized joint state. -/
theorem input_groundEnergy_le_sum_logicalCost (h : hasScalarOne H = false)
    {β : Type*} [Fintype β] (ψ : Matrix (Fin (activeSide H ^ 2) → Fin 2) β ℂ)
    (hψ : mass ψ = 1) :
    groundEnergy (inputHamiltonian H) ≤ ∑ i, (plan H j).logicalCost i ψ := by
  rw [← groundEnergy_logical_eq H j h]
  exact (plan H j).groundEnergy_le_sum_logicalCost ψ hψ

/-- Scalar zeros contribute nothing to the numerator but still count in the denominator. -/
theorem input_density_le_sum_logicalCost_div (h : hasScalarOne H = false)
    {β : Type*} [Fintype β] (ψ : Matrix (Fin (activeSide H ^ 2) → Fin 2) β ℂ)
    (hψ : mass ψ = 1) :
    groundEnergy (inputHamiltonian H) / H.M ≤ (∑ i, (plan H j).logicalCost i ψ) / H.M :=
  div_le_div_of_nonneg_right (input_groundEnergy_le_sum_logicalCost H j h ψ hψ)
    (Nat.cast_nonneg _)

end SpectralSoundness.Input

end
