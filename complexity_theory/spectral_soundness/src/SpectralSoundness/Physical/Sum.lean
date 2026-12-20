/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Uses
public import SpectralSoundness.Physical.Packaging
public import SpectralSoundness.Physical.Padding
import SpectralSoundness.Packets.Accounting

/-!
# Summing occurrence costs on the scheduled square

Both uses of an input wire, in the hard deletion price and in the soft symmetry
price, must be charged using its actual incidence count. In particular the
denominator remains the original number of occurrences, not the number of active
wires. This module specializes the finite charging inequality to the constructed
walk, prices, common sites and surviving symmetry rows.

* `cost_sum_of_row_bounds` takes the two local row inequalities and sums them. It
  does not posit a global repair estimate, or supply the local decoding argument.
-/

public section

namespace SpectralSoundness.Input

open Schedule Walk

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n)
  {j : ℕ} (D : Finset (Check H j))

-- The area per original row controls both the damage sum and the conversion from prices.
private theorem pad_le (ha : 0 < (nonemptyIndices H).length) :
    activeSide H ^ 2 ≤ 4 * k * H.M := by
  rw [mul_assoc]
  exact (activeSide_sq_le H (activeWires_pos H ha)).trans
    (Nat.mul_le_mul_left _ (min_le_right _ _))

-- Turning the inverse square of the light threshold into an integer does not round it.
private theorem hardPrice_real (k Δ : ℕ) :
    (hardPrice k Δ : ℝ) =
      4 * (k : ℝ) * (↑(Δ + 1 : ℕ) : ℝ) * (2 + 4 * (↑(Δ + 2 : ℕ) : ℝ)) *
        (4 * (varianceFactor k Δ : ℝ) / lightCutoff k Δ ^ 2 + 8) := by
  simp only [hardPrice, damageFactor, lightCutoff, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one, one_div, inv_pow, div_inv_eq_mul]

-- The factor on soft costs is the one used to size the probe blocks.
private theorem softPrice_real (k Δ j : ℕ) :
    (softPrice k Δ j : ℝ) =
      10 ^ 6 * (k : ℝ) ^ 2 * roles j * (↑(Δ + 1 : ℕ) : ℝ) * (↑(Δ + 2 : ℕ) : ℝ) *
        (fieldSize k Δ j : ℝ) ^ (k * 2 ^ j + 10) := by
  simp only [softPrice, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Scalar summation for the actual incidence and component tables. The local bounds
must concern the same decoded costs and the same payment function for all input rows.
The soft term includes each surviving check at its original probability. -/
theorem cost_sum_of_row_bounds (hk : 2 ≤ k) (hj : 0 < j) (ha : 0 < (nonemptyIndices H).length)
    (hδ : deletedWeight D ≤ 1 / (deletionDenominator k Δ : ℝ))
    (decoded : Fin (nonemptyIndices H).length → ℝ) (cost : Check H j → ℝ)
    (hcost : ∀ r, 0 ≤ cost r)
    (hheavy : ∀ i, ¬Disjoint (retainedWires H i) (heavyWires H D) → decoded i ≤ 1)
    (hlight : ∀ i : LightRow H D,
      decoded i ≤ 8 / (↑(2 ^ j : ℕ) : ℝ) * (∑ x ∈ retainedWires H i, wireDamage H D x) +
        2 * (fieldSize k Δ j : ℝ) ^ (k * 2 ^ j) * cost (vertexRow H D hk hj i) +
        (1 + 2 * (fieldSize k Δ j : ℝ) ^ (k * 2 ^ j)) * 100 * k * roles j *
          (fieldSize k Δ j : ℝ) ^ 6 * ∑ r ∈ symmetryRows H D i, cost r) :
    (∑ i, decoded i) / H.M ≤
      (hardPrice k Δ : ℝ) * deletedWeight D / (↑(2 ^ j : ℕ) : ℝ) +
      (softPrice k Δ j : ℝ) * ∑ r ∈ Dᶜ, rowPrice (walkLaw H j) (Δ + 2) r * cost r := by
  classical
  have hq : damageMass D ≤ (2 + 4 * (↑(Δ + 2 : ℕ) : ℝ)) * deletedWeight D := by
    simpa only [damageFactor, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      walkLaw_damageMass_le H D
  have h := Packets.packet_accounting (B := fieldSize k Δ j) (g := Δ + 1)
    (L := Δ + 2) (R := roles j) (G := 2 ^ j) (N := activeSide H ^ 2)
    hk (Nat.succ_pos _) (gain_ge_two hj) rfl (Nat.two_pow_pos _) rfl
    (walkSites_pos H) H.M_pos (pad_le H ha) (Nat.cast_nonneg (varianceFactor k Δ))
    (lightCutoff_pos hk Δ) hq (retainedWires H) (heavyWires H D) (wireDamage H D)
    decoded (survivingRows H D) (rowPrice (walkLaw H j) (Δ + 2)) cost
    (vertexRow H D hk hj) (symmetryRows H D)
    (retainedWires_incident_le H) (wireDamage_nonneg H D) (sum_wireDamage H D).le
    (card_heavyWires_le H D hk hδ) (fun r _ ↦ hcost r)
    (fun r _ ↦ one_div_le_walkLaw_rowPrice H j r)
    (vertexRow_mem_survivingRows H D hk hj) (symmetryRows_subset_survivingRows H D)
    (fun r _ ↦ vertexRow_uses_le H D hk hj r) (fun r _ ↦ symmetryRows_uses_le H D r)
    hheavy hlight
  rw [hardPrice_real, softPrice_real]
  simpa only [survivingRows, Finset.compl_eq_univ_sdiff] using h

end SpectralSoundness.Input

end
