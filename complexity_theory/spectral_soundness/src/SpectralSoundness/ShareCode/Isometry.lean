/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.ShareCode.Recovery
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Isometry and coherent recovery of a polynomial share

The threshold scheme of Cleve, Gottesman and Lo superposes evaluation strings with
a fixed secret coefficient. Here the symbol ranges over the entire finite field, so
the qubit symbols zero and one are both covered. The encoder does not depend on which
threshold set will be used later.

* `encoder` assigns each lower coefficient vector the same positive real amplitude.
* `encoder_recoverWord_symm` computes every entry after a local recovery permutation.
  Reindexing by the omitted evaluations leaves a uniform diagonal vector independent
  of the symbol. Its reduced matrix and norm are computed explicitly.
* `encoder_conjTranspose_mul_self` proves that the columns are orthonormal.
* `encoder_mul_recoverWord_symm` factors out the same vector for arbitrary joint
  amplitudes of the symbol and a reference register, without a product-state assumption.
-/

public section

namespace SpectralSoundness.ShareCode

open scoped Matrix

section Uniform

variable (ι : Type*) [Fintype ι]

/-- Common amplitude of a uniform superposition, using the positive real square root. -/
@[expose] noncomputable def uniformAmplitude : ℂ :=
  ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ)

/-- The probability per basis element is the reciprocal of the number of terms. -/
theorem star_uniformAmplitude_mul :
    star (uniformAmplitude ι) * uniformAmplitude ι = (Fintype.card ι : ℂ)⁻¹ := by
  rw [uniformAmplitude, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← mul_inv_rev, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv,
    Complex.ofReal_natCast]

variable [DecidableEq ι]

/-- The diagonal vector of two registers with the same basis. In recovery these hold
the computed and the untouched omitted evaluations, respectively. -/
@[expose] noncomputable def maximallyEntangled (x : ι × ι) : ℂ :=
  if x.1 = x.2 then uniformAmplitude ι else 0

/-- Tracing out one register gives the normalized identity on the other. -/
theorem maximallyEntangled_reduced (u v : ι) :
    (∑ w, star (maximallyEntangled ι (u, w)) * maximallyEntangled ι (v, w)) =
      if u = v then (Fintype.card ι : ℂ)⁻¹ else 0 := by
  rw [Finset.sum_eq_single u]
  · by_cases h : u = v
    · simp only [h, maximallyEntangled, ite_true, star_uniformAmplitude_mul]
    · simp [h, Ne.symm h, maximallyEntangled]
  · intro w _ hw
    simp [maximallyEntangled, Ne.symm hw]
  · simp

/-- For a nonempty basis the diagonal vector has unit squared norm. -/
theorem maximallyEntangled_normalized [Nonempty ι] :
    ∑ x, star (maximallyEntangled ι x) * maximallyEntangled ι x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [maximallyEntangled_reduced, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end Uniform

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {G : ℕ}
    (z : Fin (2 * G - 1) ↪ F) (hG : 2 ≤ G)
    (A : Finset (Fin (2 * G - 1))) (hA : A.card = G)

/-- One column per symbol, with a term for each of the `card F ^ (G - 1)` lower vectors.
The row is the full string of evaluations, before any registers are regrouped. -/
@[expose] noncomputable def encoder : Matrix (Fin (2 * G - 1) → F) F ℂ :=
  Matrix.of fun y s ↦ ∑ a : Fin (G - 1) → F,
    if y = shareWord z s a then uniformAmplitude (Fin (G - 1) → F) else 0

/-- Every entry of the recovered encoder is the identity on the symbol times the
same maximally entangled vector. The inverse reindexing sends an output row back
to its original physical row, including rows outside the code. -/
theorem encoder_recoverWord_symm (t : F) (x : (↥Aᶜ → F) × (↥Aᶜ → F)) (s : F) :
    encoder z ((recoverWord z hG A hA).symm (t, x)) s =
      if t = s then maximallyEntangled (↥Aᶜ → F) x else 0 := by
  obtain ⟨u, v⟩ := x
  rw [encoder, Matrix.of_apply]
  -- Reindex the entire sum, not just its support, by the omitted values at fixed secret.
  calc
    _ = ∑ w : ↥Aᶜ → F, if (t, u, v) = (s, w, w) then uniformAmplitude (↥Aᶜ → F) else 0 := by
      rw [← Equiv.sum_comp (omittedEquiv z A hA s)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Equiv.symm_apply_eq, recoverWord_shareWord, uniformAmplitude,
        Fintype.card_congr (omittedEquiv z A hA s)]
    _ = _ := by
      rw [Finset.sum_eq_single u]
      · by_cases h : t = s <;> simp [h, maximallyEntangled, eq_comm]
      · intro w _ hw
        simp [Ne.symm hw]
      · simp

-- The encoder is independent of the threshold set, so a single set suffices to
-- certify its column properties.
include hG in
private theorem exists_threshold : ∃ A : Finset (Fin (2 * G - 1)), A.card = G := by
  have h : G ≤ (Finset.univ : Finset (Fin (2 * G - 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq h
  exact ⟨A, hA⟩

include hG in
/-- Each lower vector contributes exactly one uniform amplitude in its own column
and none in any other column, also when the encoded symbol is zero. -/
theorem encoder_shareWord (t : F) (a : Fin (G - 1) → F) (s : F) :
    encoder z (shareWord z t a) s =
      if t = s then uniformAmplitude (Fin (G - 1) → F) else 0 := by
  obtain ⟨A, hA⟩ := exists_threshold hG
  have he := encoder_recoverWord_symm z hG A hA t
    (omittedEquiv z A hA t a, omittedEquiv z A hA t a) s
  rw [← recoverWord_shareWord z hG A hA, Equiv.symm_apply_apply] at he
  simpa only [maximallyEntangled, ite_true, uniformAmplitude,
    Fintype.card_congr (omittedEquiv z A hA t)] using he

include hG in
/-- The polynomial encoder is an isometry on the full field alphabet. -/
theorem encoder_conjTranspose_mul_self : (encoder z)ᴴ * encoder z = 1 := by
  obtain ⟨A, hA⟩ := exists_threshold hG
  ext s t
  -- In recovered coordinates distinct columns have disjoint support, and on the
  -- matching symbol the inner product is the norm squared of the diagonal vector.
  rw [Matrix.mul_apply, Matrix.one_apply, ← Equiv.sum_comp (recoverWord z hG A hA).symm,
    Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, encoder_recoverWord_symm]
  rw [Finset.sum_eq_single s]
  · by_cases h : s = t
    · simp only [h, ite_true, maximallyEntangled_normalized]
    · simp [h]
  · intro j _ hj
    simp [hj]
  · simp

/-- For arbitrary joint amplitudes `ψ` of the symbol and a reference, recovering the
encoded symbol preserves all reference correlations. The remaining two registers
factor as one fixed vector, without any measurement of the symbol. -/
theorem encoder_mul_recoverWord_symm {R : Type*} (ψ : Matrix F R ℂ)
    (t : F) (x : (↥Aᶜ → F) × (↥Aᶜ → F)) (r : R) :
    (encoder z * ψ) ((recoverWord z hG A hA).symm (t, x)) r =
      ψ t r * maximallyEntangled (↥Aᶜ → F) x := by
  rw [Matrix.mul_apply]
  simp only [encoder_recoverWord_symm, ite_mul, zero_mul, Fintype.sum_ite_eq]
  exact mul_comm _ _

end SpectralSoundness.ShareCode
