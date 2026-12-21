/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Positive.Prices
import SpectralSoundness.Positive.Mass
import SpectralSoundness.Positive.Sectors
import SpectralSoundness.Positive.Repetition

/-!
# A quantitative witness for the packet output

Choose one ground vector on the padded square. The same vector is used at every
seed. Charging a rejected row in just one of these copies gives a vector of mass
equal to that row's logical cost. Within the charge the different placements are
orthogonal, and summing over active sites and colors can count a placement only
once. Thus each row contributes at most the field size squared times its cost.

* `exists_encoded_trial` includes the prices of the original physical list.
* `packet_upper` accounts for aligned repetition at the original supports.
  The logical sum is unnormalized until the last estimate.
-/

public section

namespace SpectralSoundness

open Hamiltonian Walk

namespace Physical.Plan

variable {N G B g : ℕ} {F I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I]
    (p : Plan N G B g F I)

/-- There is a unit column whose full one-block energy is charged to one logical
ground vector. Neither an independent choice per row nor postselection is needed. -/
theorem exists_encoded_trial (hG : 2 ≤ G) (hp : p.Proper) (Q : Matrix (Fin N) (Fin N) ℝ) :
    ∃ Φ : Matrix (Fin N → Fin p.dimension) Unit ℂ, mass Φ = 1 ∧
      (∑ r : PacketRow Q (g + 1), rowPrice Q (g + 1) r * mass (p.globalCheck hG hp r * Φ)) ≤
        1 / (2 * (N : ℝ) * ((g + 1 : ℕ) : ℝ)) * ((B : ℝ) ^ 2 * groundEnergy p.logical) := by
  obtain ⟨ψ, _, _, hψ, energy⟩ :=
    exists_ground_weighted_rejection p.logicalProjector (fun _ ↦ 1) Unit
  simp only [one_mul] at energy
  refine ⟨_, p.mass_encoded hG ψ hψ, ?_⟩
  rw [p.weighted_encoded_cost]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hc : Fintype.card F = B := (Fintype.card_congr p.index).trans (Fintype.card_fin _)
  apply (p.sum_color_mass_le hG ψ).trans_eq
  simp only [p.mass_chargedCopy hG ψ hψ, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, hc, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_mul, sq,
    logicalCost, logical, energy]

end Physical.Plan

namespace Input

open Schedule

variable {Γ : LocalLiteralLanguage} {k Δ n j : ℕ} (H : InputHamiltonianSpec Γ k Δ n)
    (hj : 0 < j)

-- The semantic output uses the packed alphabet; this change of indexing acts by
-- a permutation on the entire tensor product, not just on the chosen trial.
private theorem repeated_upper {N q g M t : ℕ} [NeZero q]
    (A : ProjectorEnsemble N q 2 g M) (ht : 0 < t) :
    (repeatedOutput A ht).energy ≤ (t : ℝ) * groundEnergy (sampledHamiltonian A) :=
  Repetition.groundEnergy_repeatedEnsemble_le A ht

open Classical in
/-- An upper bound for the repeated output, retaining the original normalization
and the actual field size. This is the branch with all rows of positive arity. -/
theorem packet_upper (ports : ∀ i, 0 < (H.arity i).val) (clear : hasScalarOne H = false) :
    (packetOutput H hj).energy ≤
      (copies k Δ j : ℝ) * (fieldSize k Δ j : ℝ) ^ 2 / 2 *
        (groundEnergy (inputHamiltonian H) / H.M) := by
  let _ : NeZero (plan H j).dimension :=
    ⟨(lt_of_lt_of_le (by decide : 0 < 2) (plan_dimension_ge_two H j)).ne'⟩
  have hn := groundEnergy_nonneg_of_posSemidef (plan H j).logical
    (weightedProjectors_posSemidef (plan H j).logicalProjector (fun _ ↦ 1)
      fun _ ↦ zero_le_one)
  obtain ⟨Φ, hΦ, cost⟩ := (plan H j).exists_encoded_trial (gain_ge_two hj)
    (plan_proper H j) (walkLaw H j)
  rw [groundEnergy_logical_eq H j clear] at cost hn
  refine (repeated_upper (package H j (packetCheck H hj)) (copies_pos k Δ j)).trans ?_
  apply le_trans _ (trial_price_le H.M_pos (row_count_le_tags H ports) hn)
  exact mul_le_mul_of_nonneg_left ((package_energy_le H j (packetCheck H hj) Φ hΦ).trans cost)
    (Nat.cast_nonneg _)

end Input

end SpectralSoundness

end
