/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Packets.Exchange
public import SpectralSoundness.Packets.Symmetry
import Mathlib.Analysis.Matrix.Normed

/-!
# Unitary slot action and the symmetry loss

Moving a whole slot pulls the word back and then pulls amplitudes back along that word
map. These two reversals make the matrix action multiplicative, not antimultiplicative.
The connected exchange estimate therefore applies to the actual summands of the packet
symmetrizer. The Frobenius triangle inequality bounds the displacement of their mean
without a factor for the number of permutations or reference columns.

* `slotAction` realizes the slot matrices as a unitary representation.
* `mass_sub_slotPermutation_le` transports the checked edge bounds to any permutation.
* `mass_one_sub_symmetrizer_le` charges symmetry failure to the same budget.
-/

public section

namespace SpectralSoundness.Packets

open Equiv
open scoped Matrix Matrix.Norms.Frobenius

variable {I X β : Type*} [Fintype I] [DecidableEq X]

/-- The neutral permutation leaves every input word in its original row. -/
theorem slotPermutation_one (I X : Type*) [Fintype I] [DecidableEq X] :
    slotPermutation X (1 : Perm I) = 1 := by
  ext x y
  rw [slotPermutation_apply, Matrix.one_apply]
  rfl

variable [DecidableEq I] [Fintype X]

/-- The inner matrix reads the row indexed by the outer pullback, giving the product
in the original order even for noncommuting slot permutations. -/
theorem slotPermutation_mul (X : Type*) [Fintype X] [DecidableEq X] (σ τ : Perm I) :
    slotPermutation X (σ * τ) = slotPermutation X σ * slotPermutation X τ := by
  ext x y
  rw [slotPermutation_mul_apply, slotPermutation_apply, slotPermutation_apply]
  rfl

/-- The adjoint implements the inverse, so no reference register or normalization is
needed to regard the physical slot action as unitary. -/
@[expose] noncomputable def slotAction (I X : Type*) [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] : Perm I →* Matrix.unitaryGroup (I → X) ℂ where
  toFun σ := ⟨slotPermutation X σ, by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose, conjTranspose_slotPermutation,
      ← slotPermutation_mul, inv_mul_cancel, slotPermutation_one]⟩
  map_one' := Subtype.ext (slotPermutation_one I X)
  map_mul' σ τ := Subtype.ext (slotPermutation_mul X σ τ)

/-- Forgetting the unitary witness recovers exactly the matrix in the symmetrizer. -/
theorem slotAction_val (X : Type*) [Fintype X] [DecidableEq X] (σ : Perm I) :
    (slotAction I X σ).val = slotPermutation X σ := rfl

variable [Fintype β] {G : SimpleGraph I}

/-- Reindexing the physical words preserves joint mass with any finite reference. -/
theorem mass_slotPermutation_mul (σ : Perm I) (ψ : Matrix (I → X) β ℂ) :
    mass (slotPermutation X σ * ψ) = mass ψ :=
  mass_unitary_mul (slotAction I X σ) ψ

/-- The connected exchange bound applies to the same pullbacks used by the packet test. -/
theorem mass_sub_slotPermutation_le (hG : G.Connected) (ψ : Matrix (I → X) β ℂ)
    {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i j, G.Adj i j → mass (ψ - slotPermutation X (swap i j) * ψ) ≤ 4 * e)
    (σ : Perm I) :
    mass (ψ - slotPermutation X σ * ψ) ≤ 16 * (Fintype.card I : ℝ) ^ 4 * e :=
  mass_sub_permutation_le hG (slotAction I X) ψ he h σ

-- Use the norm of the entire joint state so the reference columns incur no extra cost.
private theorem sqrt_mass_eq_frobenius_norm {α : Type*} [Fintype α] (ψ : Matrix α β ℂ) :
    √(mass ψ) = ‖ψ‖ := by
  simp only [Matrix.frobenius_norm_def, Real.rpow_two, mass, Real.sqrt_eq_rpow]

-- A uniform mean of branches in a ball remains in that ball.
private theorem mass_mean_le {α κ : Type*} [Fintype α] [Fintype κ] [Nonempty κ]
    (φ : κ → Matrix α β ℂ) {b : ℝ} (hb : 0 ≤ b) (h : ∀ k, mass (φ k) ≤ b) :
    mass ((Fintype.card κ : ℂ)⁻¹ • ∑ k, φ k) ≤ b := by
  apply (Real.sqrt_le_sqrt_iff hb).mp
  rw [sqrt_mass_eq_frobenius_norm, norm_smul, norm_inv, Complex.norm_natCast]
  have hs : ‖∑ k, φ k‖ ≤ ∑ _ : κ, √b := by
    refine norm_sum_le_of_le _ fun k _ ↦ ?_
    rw [← sqrt_mass_eq_frobenius_norm]
    exact Real.sqrt_le_sqrt (h k)
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

-- Subtract the group average by averaging the differences against the same input.
omit [Fintype β] in
private theorem symmetry_loss_eq_mean (ψ : Matrix (I → X) β ℂ) :
    (1 - symmetrizer I X) * ψ = (Fintype.card (Perm I) : ℂ)⁻¹ •
      ∑ σ : Perm I, (ψ - slotPermutation X σ * ψ) := by
  rw [Matrix.sub_mul, Matrix.one_mul, symmetrizer, Matrix.smul_mul, Matrix.sum_mul,
    Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Averaging the routed exchanges loses at most the worst displacement budget, also
on an edgeless connected singleton where the only group element is the identity. -/
theorem mass_one_sub_symmetrizer_le (hG : G.Connected) (ψ : Matrix (I → X) β ℂ)
    {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i j, G.Adj i j → mass (ψ - slotPermutation X (swap i j) * ψ) ≤ 4 * e) :
    mass ((1 - symmetrizer I X) * ψ) ≤ 16 * (Fintype.card I : ℝ) ^ 4 * e := by
  rw [symmetry_loss_eq_mean]
  exact mass_mean_le _ (by positivity) (mass_sub_slotPermutation_le hG ψ he h)

end SpectralSoundness.Packets

end
