/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Walk.Damage
public import SpectralSoundness.Walk.Geometry
import SpectralSoundness.Packets.Charging
import SpectralSoundness.Walk.Heavy
import SpectralSoundness.Walk.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cost of deletion on the padded input square

Delete any subset of the priced checks. Two independent endpoint draws from a wire's
walk law detect damage when their pair check or a local check at either endpoint was
deleted. The wire average is the damaged mass under the ordered pair law. Both the
normalization and the centered second moment use the entire padded area.

* `wireDamage_variance_le` applies split-point concentration with the actual correlation
  bound. The multiplier is exactly the scheduled integer, not a new mixing parameter.
* `heavyWires_fraction_le` counts strict violations at the scheduled deletion radius,
  retaining equality in the light case.
* `card_heavyRows_le` and `sum_walkSupport_damage_le` charge original row occurrences
  through their actual supports. Repeated rows remain distinct and scalars cost nothing.
-/

public section

namespace SpectralSoundness.Input

open Finset Schedule

/-- Reciprocal cutoff for a light wire, independent of the gain and the input size. -/
@[expose] noncomputable def lightCutoff (k din : ℕ) : ℝ := 1 / (lightDenominator k din : ℝ)

/-- The cutoff in the units of the common first-step estimate. -/
theorem lightCutoff_eq (k din : ℕ) :
    lightCutoff k din = 1 / (4 * k * degree k din : ℝ) := by
  rw [lightCutoff, lightDenominator, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]

/-- A positive locality bound gives a strictly positive light threshold. -/
theorem lightCutoff_pos {k : ℕ} (hk : 2 ≤ k) (din : ℕ) : 0 < lightCutoff k din := by
  have hk' : 0 < k := by omega
  rw [lightCutoff_eq, degree]
  positivity

/-- The deletion radius is exactly half the light threshold divided by the damage factor. -/
theorem deletion_radius_eq (k din : ℕ) :
    1 / (deletionDenominator k din : ℝ) = lightCutoff k din / (2 * damageFactor din) := by
  rw [lightCutoff, div_div, deletionDenominator, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_ofNat, mul_comm (lightDenominator k din : ℝ)]

/-- Substitution of the actual walk rate gives the scheduled variance constant exactly. -/
theorem kernelRate_variance_eq (k din : ℕ) :
    2 * (1 + Walk.kernelRate (degree k din)) / (1 - Walk.kernelRate (degree k din)) =
      (varianceFactor k din : ℝ) := by
  have hd : 0 < degree k din := Nat.two_pow_pos _
  have hsub : 2 ≤ 40000 * degree k din := by omega
  rw [Walk.kernelRate, sub_sub_cancel, varianceFactor, Nat.cast_sub hsub, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_ofNat]
  field_simp
  ring

variable {Γ : LocalLiteralLanguage} {k din n : ℕ} (H : InputHamiltonianSpec Γ k din n)

/-- Even the smallest padded square has a positive uniform-law denominator. -/
theorem walkSites_pos : 0 < activeSide H ^ 2 :=
  pow_pos (lt_of_lt_of_le (by decide : 0 < 2) (two_le_activeSide H)) _

variable {j : ℕ} (D : Finset (Walk.PacketRow (walkLaw H j) (din + 2)))

/-- Damage probability for two independent draws from a common origin, before decoding. -/
@[expose] noncomputable def wireDamage (x : Fin (activeSide H ^ 2)) : ℝ :=
  Walk.pairDamage (walkLaw H j) (Walk.damageIndicator D) x

-- The cost is binary even if both endpoints and the pair lost checks.
private theorem damageIndicator_bounds (y z : Fin (activeSide H ^ 2)) :
    0 ≤ Walk.damageIndicator D y z ∧ Walk.damageIndicator D y z ≤ 1 := by
  rcases Walk.damageIndicator_eq_zero_or_one D y z with h | h <;> rw [h] <;> simp

/-- Incidence charges can discard unused vertices because each damage cost is nonnegative. -/
theorem wireDamage_nonneg (x : Fin (activeSide H ^ 2)) : 0 ≤ wireDamage H D x := by
  unfold wireDamage Walk.pairDamage
  exact sum_nonneg fun y _ ↦ sum_nonneg fun z _ ↦ mul_nonneg
    (mul_nonneg (walkLaw_nonneg H j x y) (walkLaw_nonneg H j x z))
    (damageIndicator_bounds H D y z).1

/-- Even complete deletion cannot damage a pair more than once. -/
theorem wireDamage_le_one (x : Fin (activeSide H ^ 2)) : wireDamage H D x ≤ 1 := by
  unfold wireDamage Walk.pairDamage
  calc
    _ ≤ ∑ y, ∑ z, walkLaw H j x y * walkLaw H j x z :=
      sum_le_sum fun y _ ↦ sum_le_sum fun z _ ↦ mul_le_of_le_one_right
        (mul_nonneg (walkLaw_nonneg H j x y) (walkLaw_nonneg H j x z))
        (damageIndicator_bounds H D y z).2
    _ = 1 := by simp_rw [← mul_sum, sum_walkLaw, mul_one, sum_walkLaw]

/-- Reversing the first draw identifies the uniform mean with the ordered pair mass. -/
theorem mean_wireDamage_eq :
    (∑ x, wireDamage H D x) / ((activeSide H ^ 2 : ℕ) : ℝ) = Walk.damageMass D := by
  unfold wireDamage Walk.pairDamage
  simpa only [Fintype.card_fin] using Walk.mean_damage_eq D (walkLaw_symm H j)

/-- Total damage before uniform normalization, including any padding vertices. -/
theorem sum_wireDamage :
    (∑ x, wireDamage H D x) = ((activeSide H ^ 2 : ℕ) : ℝ) * Walk.damageMass D :=
  ((div_eq_iff (Nat.cast_pos.mpr (walkSites_pos H) : (0 : ℝ) < ↑(activeSide H ^ 2 : ℕ)).ne').mp
    (mean_wireDamage_eq H D)).trans (mul_comm _ _)

/-- Pair and vertex deletions are paid for using their original prices, never repriced. -/
theorem walkLaw_damageMass_le :
    Walk.damageMass D ≤ (damageFactor din : ℝ) * Walk.deletedWeight D := by
  let : Nonempty (Fin (activeSide H ^ 2)) := ⟨⟨0, walkSites_pos H⟩⟩
  rw [damageFactor, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
  exact Walk.damageMass_le D (Nat.succ_pos _) (walkLaw_nonneg H j) (walkLaw_symm H j)
    (sum_walkLaw H j)

/-- Split-point variance for every deletion of the priced block at the chosen exponent. -/
theorem wireDamage_variance_le :
    (∑ x, (wireDamage H D x - Walk.damageMass D) ^ 2) / ((activeSide H ^ 2 : ℕ) : ℝ) ≤
      varianceFactor k din * Walk.damageMass D / (↑(2 ^ j : ℕ) : ℝ) := by
  let : Nonempty (Fin (activeSide H ^ 2)) := ⟨⟨0, walkSites_pos H⟩⟩
  have hd : 0 < degree k din := Nat.two_pow_pos _
  have h := Walk.cesaro_variance_le (transition_nonneg H) (isSymm_transition H)
    (sum_transition H) (Walk.kernelRate_pos hd).le (Walk.kernelRate_lt_one hd)
    (transition_pow_correlation_le H) (Nat.two_pow_pos j) (Walk.damageIndicator D)
    (damageIndicator_bounds H D)
  -- Replace the center by the actual damaged mass before invoking the counting estimate.
  dsimp only at h
  rw [Fintype.card_fin, kernelRate_variance_eq] at h
  rw [← mean_wireDamage_eq H D]
  exact h

/-- Strictly heavy wires. A wire at the threshold is still eligible for a common site. -/
@[expose] noncomputable def heavyWires : Finset (Fin (activeSide H ^ 2)) :=
  univ.filter fun x ↦ lightCutoff k din < wireDamage H D x

/-- The complement uses the weak inequality, including at the deletion radius. -/
theorem notMem_heavyWires_iff (x : Fin (activeSide H ^ 2)) :
    x ∉ heavyWires H D ↔ wireDamage H D x ≤ lightCutoff k din := by
  simp only [heavyWires, mem_filter, mem_univ, true_and, not_lt]

/-- At or below the scheduled radius the heavy fraction decays inversely with the gain. -/
theorem heavyWires_fraction_le (hk : 2 ≤ k)
    (hδ : Walk.deletedWeight D ≤ 1 / (deletionDenominator k din : ℝ)) :
    ((heavyWires H D).card : ℝ) / ((activeSide H ^ 2 : ℕ) : ℝ) ≤
      4 * varianceFactor k din * Walk.damageMass D /
        (lightCutoff k din ^ 2 * (↑(2 ^ j : ℕ) : ℝ)) := by
  rw [deletion_radius_eq] at hδ
  have hC : (0 : ℝ) < damageFactor din := Nat.cast_pos.mpr (Nat.add_pos_left (by decide) _)
  have hv := wireDamage_variance_le H D
  have h := Walk.heavy_fraction_le (f := wireDamage H D) (G := 2 ^ j)
    (lightCutoff_pos hk din) hC hδ (walkLaw_damageMass_le H D) (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at h
  exact h

/-- Counting form of the same estimate, for charging entire incident input occurrences. -/
theorem card_heavyWires_le (hk : 2 ≤ k)
    (hδ : Walk.deletedWeight D ≤ 1 / (deletionDenominator k din : ℝ)) :
    ((heavyWires H D).card : ℝ) ≤
      4 * varianceFactor k din * Walk.damageMass D * ((activeSide H ^ 2 : ℕ) : ℝ) /
        (lightCutoff k din ^ 2 * (↑(2 ^ j : ℕ) : ℝ)) := by
  have h := (div_le_iff₀ (Nat.cast_pos.mpr (walkSites_pos H))).mp
    (heavyWires_fraction_le H D hk hδ)
  rwa [div_mul_eq_mul_div] at h

/-- Occurrences touching any heavy wire. Scalar rows have empty support and cannot enter. -/
@[expose] noncomputable def heavyRows : Finset (Fin H.M) :=
  univ.filter fun i ↦ ¬Disjoint (walkSupport H i) (heavyWires H D)

/-- A set of wires can affect at most the sum of their individual incidence bounds. -/
theorem card_rows_meeting_le (s : Finset (Fin (activeSide H ^ 2))) :
    #{i | ¬Disjoint (walkSupport H i) s} ≤ (din + 1) * s.card := by
  let rows (x) := univ.filter fun i ↦ x ∈ walkSupport H i
  rw [Nat.mul_comm]
  refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul s rows _ fun x _ ↦
    walk_incident_count_le H x)
  intro i hi
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp (mem_filter.mp hi).2
  exact mem_biUnion.mpr ⟨x, hx', mem_filter.mpr ⟨mem_univ _, hx⟩⟩

/-- Each heavy wire can account for at most one more occurrence than the overlap bound.
Rows meeting several heavy wires cost only one unit. -/
theorem card_heavyRows_le : (heavyRows H D).card ≤ (din + 1) * (heavyWires H D).card :=
  card_rows_meeting_le H (heavyWires H D)

/-- For a small deletion the outright row charge retains the inverse gain factor. -/
theorem card_heavyRows_le_of_small_deletion (hk : 2 ≤ k)
    (hδ : Walk.deletedWeight D ≤ 1 / (deletionDenominator k din : ℝ)) :
    ((heavyRows H D).card : ℝ) ≤ (↑(din + 1 : ℕ) : ℝ) *
      (4 * varianceFactor k din * Walk.damageMass D * ((activeSide H ^ 2 : ℕ) : ℝ) /
        (lightCutoff k din ^ 2 * (↑(2 ^ j : ℕ) : ℝ))) := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (card_heavyRows_le H D)
  rw [Nat.cast_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (card_heavyWires_le H D hk hδ) (Nat.cast_nonneg _))

/-- Summing the two-draw cost over the declared supports charges each wire at most
once per incident occurrence, with no charge for a scalar row. -/
theorem sum_walkSupport_damage_le :
    (∑ i, ∑ x ∈ walkSupport H i, wireDamage H D x) ≤
      (↑(din + 1 : ℕ) : ℝ) * (((activeSide H ^ 2 : ℕ) : ℝ) * Walk.damageMass D) := by
  rw [← sum_wireDamage H D]
  exact Packets.sum_incident_le univ (walkSupport H) (wireDamage H D)
    (fun x _ ↦ wireDamage_nonneg H D x) (fun i ↦ subset_univ _) (fun x _ ↦
      walk_incident_count_le H x)

end SpectralSoundness.Input

end
