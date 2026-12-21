/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Evolution
import SpectralSoundness.State.Validity
import SpectralSoundness.Hamiltonian.EnergyBounds

/-!
# One-copy verifier effects and promises

The repeated verifier needs two distinct estimates on the witness space. Every clean input
is obtained by adjoining zero ancillas to a witness. After the printed computation, compress
the two output projectors along this isometry. The resulting effects can be used in the
majority test without assuming that distinct copies have independent witnesses.

* `clean_range`, `inclusion_iso` and `evolve_iso` identify the initialized subspace and its
  evolution without changing the squared norm.
* `effect_pos` and `effect_zero` give positive effects summing to the identity.
* `no_small` tests the shifted acceptance effect on its unit eigenvectors to obtain a matrix
  upper bound of one third. In contrast, `yes_small` bounds rejection by one third on just
  one unit witness, sufficient for a product trial.
-/

public section

namespace SpectralSoundness.Verifier.Circuit

open History Matrix
open scoped Matrix ComplexOrder

variable (V : Circuit)

-- Reading just the witness prefix distinguishes the columns, even without any ancillas.
private theorem cleanWord_injective : Function.Injective V.cleanWord := by
  intro u v h
  funext i
  have he := congrFun h (Fin.castLE V.fits i)
  simpa only [cleanWord, Fin.val_castLE, dite_eq_left i.isLt] using he

-- A forbidden basis word occurs in no column, so its entire row vanishes.
private theorem clean_inclusion (z : Work V.witness → ℂ) : V.clean (V.inclusion *ᵥ z) := by
  rintro w ⟨i, hi, h⟩
  have ne (u : Work V.witness) : w ≠ V.cleanWord u := by
    intro e
    rw [e, cleanWord, dite_eq_right (not_lt.mpr hi)] at h
    exact zero_ne_one h
  simp only [inclusion, mulVec, dotProduct, of_apply, ne, ite_false, zero_mul,
    Finset.sum_const_zero]

/-- Restricting a clean state to its witness prefix recovers all its amplitudes. -/
theorem clean_range (y : Work V.wires → ℂ) : V.clean y ↔ ∃ z, V.inclusion *ᵥ z = y := by
  constructor
  · intro hy
    refine ⟨y ∘ V.cleanWord, ?_⟩
    funext w
    by_cases hw : ∃ i : Fin V.wires, V.witness ≤ i.val ∧ w i = 1
    · exact (V.clean_inclusion _ w hw).trans (hy w hw).symm
    -- All suffix bits are zero; the unique contributing column is the prefix.
    have e : V.cleanWord (w ∘ Fin.castLE V.fits) = w := by
      funext i
      rw [cleanWord]
      split
      · rfl
      · rename_i h
        by_contra hn
        exact hw ⟨i, le_of_not_gt h, Fin.eq_one_of_ne_zero _ (Ne.symm hn)⟩
    rw [← e]
    simp only [inclusion, mulVec, dotProduct, of_apply, V.cleanWord_injective.eq_iff,
      ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq, Function.comp_apply]
  · rintro ⟨z, rfl⟩
    exact V.clean_inclusion z

/-- Adding the prescribed zero ancillas preserves all witness inner products. -/
theorem inclusion_iso : V.inclusionᴴ * V.inclusion = 1 :=
  State.basisInclusion_conjTranspose_mul_self ⟨V.cleanWord, V.cleanWord_injective⟩

/-- The gate product preserves orthonormality of the initialized columns. -/
theorem evolve_iso : V.evolveᴴ * V.evolve = 1 := by
  rw [evolve, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (product V.gates)ᴴ,
    product_isometry, Matrix.one_mul, V.inclusion_iso]

/-- Compression preserves positivity even though the effects need not be projections. -/
theorem effect_pos (b : Bool) : (V.effect b).PosSemidef :=
  (Hamiltonian.projector_posSemidef
    (measure_projector V.output (if b then 1 else 0))).conjTranspose_mul_mul_same V.evolve

/-- The two physical outcomes remain exhaustive after compression to the witness space. -/
theorem effect_zero : V.effect false = 1 - V.effect true := by
  have partition : measure V.output 0 + measure V.output 1 = 1 := by
    rw [measure, measure, diagonal_add, ← diagonal_one]
    congr 1
    funext w
    by_cases h : w V.output = 0
    · simp [h]
    · simp [Fin.eq_one_of_ne_zero _ h]
  rw [eq_sub_iff_add_eq, effect, effect, ← Matrix.add_mul, ← Matrix.mul_add]
  change V.evolveᴴ * (measure V.output 0 + measure V.output 1) * V.evolve = 1
  rw [partition, Matrix.mul_one, V.evolve_iso]

private theorem self_re {A : Type} [Fintype A] (z : A → ℂ) :
    (star z ⬝ᵥ z).re = weight z := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re, weight]

private theorem weight_inclusion (z : Work V.witness → ℂ) :
    weight (V.inclusion *ᵥ z) = weight z := by
  rw [← self_re, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, V.inclusion_iso,
    one_mulVec, self_re]

-- Acceptance is measured on the full output state before dropping the ancillary coordinates.
private theorem effect_accept (z : Work V.witness → ℂ) :
    (star z ⬝ᵥ V.effect true *ᵥ z).re = V.accept (V.inclusion *ᵥ z) := by
  change (star z ⬝ᵥ (V.evolveᴴ * measure V.output 1 * V.evolve) *ᵥ z).re = _
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec,
    ← mulVec_mulVec, Hamiltonian.projector_expectation (measure_projector _ _),
    Complex.ofReal_re, EuclideanSpace.norm_sq_eq]
  change weight (measure V.output 1 *ᵥ V.evolve *ᵥ z) = _
  rw [weight_measure, evolve, ← mulVec_mulVec, accept, execute_eq_product, wrongBit]

/-- The NO promise bounds the accepting effect on the entire witness space. -/
theorem no_small (h : V.no) :
    ((1 / 3 : ℝ) • (1 : QuditOperator 2 (Fin V.witness)) - V.effect true).PosSemidef := by
  have herm := (isHermitian_one.smul (IsSelfAdjoint.all (1 / 3 : ℝ))).sub
    (V.effect_pos true).isHermitian
  rw [herm.posSemidef_iff_eigenvalues_nonneg]
  intro i
  -- The shifted effect has a unit eigenbasis, so the promise tests every eigenvalue.
  have unit : weight (herm.eigenvectorBasis i).ofLp = 1 := by
    rw [weight, ← EuclideanSpace.norm_sq_eq, herm.eigenvectorBasis.orthonormal.1 i, one_pow]
  change 0 ≤ herm.eigenvalues i
  rw [herm.eigenvalues_eq, RCLike.re_to_complex, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul, self_re,
    unit, mul_one, V.effect_accept, sub_nonneg]
  exact h _ (V.clean_inclusion _) ((V.weight_inclusion _).trans unit)

/-- On YES only the promised unit witness needs to have small rejection probability. -/
theorem yes_small (h : V.yes) :
    ∃ z : Work V.witness → ℂ, weight z = 1 ∧
      (star z ⬝ᵥ V.effect false *ᵥ z).re ≤ 1 / 3 := by
  obtain ⟨y, clean, unit, good⟩ := h
  obtain ⟨z, rfl⟩ := (V.clean_range y).mp clean
  rw [V.weight_inclusion] at unit
  refine ⟨z, unit, ?_⟩
  rw [V.effect_zero, sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, self_re,
    unit, V.effect_accept]
  linarith only [good]

end SpectralSoundness.Verifier.Circuit

end
