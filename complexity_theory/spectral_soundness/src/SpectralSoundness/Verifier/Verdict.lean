/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Print
public import SpectralSoundness.Verifier.Evolution
import SpectralSoundness.Verifier.Compression
import SpectralSoundness.Verifier.Effect
import SpectralSoundness.Verifier.ProductTail
import SpectralSoundness.Hamiltonian.EnergyBounds

/-!
# Error probabilities for the repeated verifier

Pull the measured output of the chronological gate list back to the joint witness space.
For an odd number of copies, either output is a strict majority of the corresponding bit.
The initialized inclusion preserves weight, so the two majority estimates pass to the
physical plan before routing, both at the dyadic rate and at exp(-m/18).

* `yes_trial` initializes a product of one good witness and bounds its rejection mass.
* `no_trial` bounds acceptance on every clean input, even with entangled witnesses.
-/

public section

namespace SpectralSoundness.Verifier.Vote

open History Matrix
open scoped Matrix

variable {m : ℕ}

-- View a joint amplitude as a single column so the inclusion isometry preserves its mass.
private theorem weight_inclusion (V : Circuit) (y : (Fin m → Work V.witness) → ℂ) :
    weight (inclusion m V *ᵥ y) = weight y := by
  have h := State.mass_mul_of_isometry (inclusion_iso m V) (replicateCol Unit y)
  simpa only [← replicateCol_mulVec, mass, weight, replicateCol_apply, Fintype.sum_unique] using h

variable (hm : 0 < m) (odd : Odd m) (V : Circuit)

include odd

-- The output projector measures squared mass after the gates, not on the input word.
private theorem outcome_inclusion (b : Bool) (y : (Fin m → Work V.witness) → ℂ) :
    (plan m hm V).outcome (if b then 1 else 0) (inclusion m V *ᵥ y) =
      (star y ⬝ᵥ majority m (V.effect b) *ᵥ y).re := by
  rw [← compress m hm odd V V.effect_zero b, Matrix.mul_assoc, ← mulVec_mulVec,
    dotProduct_mulVec, ← star_mulVec, ← mulVec_mulVec,
    Hamiltonian.projector_expectation (measure_projector _ _), Complex.ofReal_re,
    EuclideanSpace.norm_sq_eq]
  change _ = weight (measure (output m V.wires) (if b then 1 else 0) *ᵥ evolved m hm V *ᵥ y)
  rw [evolved, ← mulVec_mulVec, ← execute_eq_product, weight_measure, Plan.outcome, plan]

/-- On YES the same initialized unit trial achieves both rejection bounds. Only its
one-copy witness, not the entire witness space, needs small rejection. -/
theorem yes_trial (yes : V.yes) :
    ∃ z, (plan m hm V).clean z ∧ weight z = 1 ∧
      (plan m hm V).outcome 0 z ≤ 1 / (2 : ℝ) ^ (m / 18) ∧
      (plan m hm V).outcome 0 z ≤ Real.exp (-(m : ℝ) / 18) := by
  obtain ⟨x, unit, small⟩ := V.yes_small yes
  obtain ⟨y, norm, bounds⟩ := product_trial m (V.effect false) (V.effect_pos false) x unit small
  refine ⟨inclusion m V *ᵥ y, (inclusion_clean m V _).mpr ⟨y, rfl⟩,
    (weight_inclusion V y).trans norm, ?_⟩
  rw [← outcome_inclusion hm odd V false y] at bounds
  exact bounds

/-- On NO the full joint bound controls acceptance without normalizing the clean input.
In particular no product assumption or nonzero mass condition is needed. -/
theorem no_trial (no : V.no) (z : Work (size m V.wires) → ℂ)
    (clean : (plan m hm V).clean z) :
    (plan m hm V).outcome 1 z ≤ (1 / (2 : ℝ) ^ (m / 18)) * weight z ∧
    (plan m hm V).outcome 1 z ≤ Real.exp (-(m : ℝ) / 18) * weight z := by
  obtain ⟨y, rfl⟩ := (inclusion_clean m V z).mp clean
  have bounds := joint_tail m (V.effect true) (V.effect_pos true) (V.no_small no) y
  rw [← outcome_inclusion hm odd V true y, ← weight_inclusion V y] at bounds
  exact bounds

end SpectralSoundness.Verifier.Vote

end
