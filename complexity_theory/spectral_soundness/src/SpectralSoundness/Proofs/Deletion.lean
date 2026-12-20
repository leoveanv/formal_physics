/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Block
public import SpectralSoundness.Physical.Padding
import SpectralSoundness.Physical.Repair.Light
import SpectralSoundness.Physical.Target

/-!
# One-block deletion bound for the joint decoder

The repaired state retains every reset outcome. Its normalization bounds each
heavy occurrence by one and makes the variational lower bound applicable to the
same state. For light occurrences, sum the wire damage and local physical charges
at their original prices. The deletion cutoff is needed only for this summation.

* `packet_deletion` compares the input minimum with the decoded energy and then
  bounds that energy by deleted weight and unnormalized surviving rejection.
-/

public section

namespace SpectralSoundness.Proofs

open Input Schedule Walk

/-- Repair one normalized packet state with any finite reference. Both comparisons
retain the original number of occurrences, including the discarded scalar zeros. -/
theorem packet_deletion {Γ : LocalLiteralLanguage} {k Δ n j : ℕ}
    (H : InputHamiltonianSpec Γ k Δ n) (hk : 2 ≤ k) (hj : 0 < j)
    (hclear : hasScalarOne H = false) (ha : 0 < (nonemptyIndices H).length)
    (D : Finset (Check H j)) {β : Type} [Fintype β]
    (ψ : Matrix (Fin (activeSide H ^ 2) → Fin (plan H j).dimension) β ℂ) (hψ : mass ψ = 1)
    (hδ : deletedWeight D ≤ 1 / (deletionDenominator k Δ : ℝ)) :
    let φ := repairedState H hj D ψ
    let u := groundEnergy (inputHamiltonian H) / H.M
    let decoded := (∑ i, (plan H j).logicalCost i φ) / H.M
    let ε := ∑ r ∈ Dᶜ, rowPrice (walkLaw H j) (Δ + 2) r * packetCost H hj ψ r
    mass φ = 1 ∧ u ≤ decoded ∧
      decoded ≤ (hardPrice k Δ : ℝ) * deletedWeight D / (↑(2 ^ j : ℕ) : ℝ) +
        (softPrice k Δ j : ℝ) * ε := by
  have hφ := (mass_repairedState H hj D ψ).trans hψ
  refine ⟨hφ, input_density_le_sum_logicalCost_div H j hclear _ hφ, ?_⟩
  refine cost_sum_of_row_bounds H D hk hj ha hδ
    (fun i ↦ (plan H j).logicalCost i (repairedState H hj D ψ))
    (packetCost H hj ψ) (packetCost_nonneg H hj ψ) ?_
    (fun i ↦ logicalCost_repairedState_le_of_light H D hk hj i ψ hψ)
  -- A row touching a heavy wire needs no successful decoding event.
  intro i _
  exact (State.mass_project_le ((State.isOrthogonalProjector_iff_isStarProjection _).mp
    ((plan H j).logicalProjector i).property) (repairedState H hj D ψ)).trans_eq hφ

end SpectralSoundness.Proofs

end
