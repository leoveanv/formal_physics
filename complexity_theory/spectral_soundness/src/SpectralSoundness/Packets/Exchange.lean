/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Packets.Permutations
public import SpectralSoundness.State.Mass
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Stability under slot permutations

The physical rows of an amplitude matrix carry a unitary representation of the slot
permutations. Reference columns are untouched. A checked exchange costs at most 4e in
squared mass on the original state. Inserting a partial product and cancelling the common
unitary shows that square roots of these costs add along a word. There is no assumption
on the cost of an exchange on an intermediate state.

* `mass_unitary_mul` cancels a physical unitary in squared mass.
* `mass_sub_permutation_le` squares the bound for a word of at most 2n² checked swaps.
  This controls motion by a permutation, not failure of a projection onto distinct labels.
-/

public section

namespace SpectralSoundness.Packets

open Equiv
open scoped Matrix Matrix.Norms.Frobenius

variable {α β : Type*} [Fintype α] [Fintype β]

-- The reference Gram matrix lets us cancel a unitary without expanding its entries.
private theorem mass_eq_trace (ψ : Matrix α β ℂ) :
    mass ψ = (ψᴴ * ψ).trace.re := by
  rw [mass, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.re_sum, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

-- Use the Frobenius rather than operator norm, since mass sums over all reference columns.
private theorem norm_eq_sqrt_mass (ψ : Matrix α β ℂ) : ‖ψ‖ = √(mass ψ) := by
  simp only [Matrix.frobenius_norm_def, Real.rpow_two, mass, Real.sqrt_eq_rpow]

variable [DecidableEq α]

/-- A unitary on the physical register preserves the mass of any joint amplitude matrix,
including a difference of two unnormalized branches. -/
theorem mass_unitary_mul (U : Matrix.unitaryGroup α ℂ) (ψ : Matrix α β ℂ) :
    mass (U.val * ψ) = mass ψ := by
  have hU : U.valᴴ * U.val = 1 := U.property.1
  rw [mass_eq_trace, mass_eq_trace, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc U.valᴴ, hU, Matrix.one_mul]

-- Insert Uψ between ψ and UVψ. Removing U from the second distance keeps both
-- differences on the original state, as required by the local exchange hypothesis.
private theorem sqrt_mass_sub_mul_le (U V : Matrix.unitaryGroup α ℂ) (ψ : Matrix α β ℂ) :
    √(mass (ψ - (U * V).val * ψ)) ≤
      √(mass (ψ - U.val * ψ)) + √(mass (ψ - V.val * ψ)) := by
  rw [Submonoid.coe_mul, Matrix.mul_assoc, ← norm_eq_sqrt_mass]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U.val * ψ) _).trans_eq ?_
  rw [← Matrix.mul_sub, norm_eq_sqrt_mass, norm_eq_sqrt_mass, mass_unitary_mul]

variable {I : Type*} [DecidableEq I] {G : SimpleGraph I}

-- Telescope before squaring so a word of length m costs only m² times the local mass.
private theorem sqrt_mass_sub_word_le (ρ : Perm I →* Matrix.unitaryGroup α ℂ)
    (ψ : Matrix α β ℂ) {e : ℝ}
    (h : ∀ i j, G.Adj i j → mass (ψ - (ρ (swap i j)).val * ψ) ≤ 4 * e)
    (w : List G.Dart) :
    √(mass (ψ - (ρ (w.map edgeSwap).prod).val * ψ)) ≤ w.length * √(4 * e) := by
  induction w with
  | nil =>
    simp only [List.map_nil, List.prod_nil, map_one, Submonoid.coe_one, Matrix.one_mul,
      sub_self, ← norm_eq_sqrt_mass, norm_zero, List.length_nil, Nat.cast_zero, zero_mul,
      le_refl]
  | cons d w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm]
    exact (sqrt_mass_sub_mul_le _ _ ψ).trans
      (add_le_add (Real.sqrt_le_sqrt (h _ _ d.adj)) ih)

/-- On a connected graph of n slots, local exchange costs at most 4e imply motion of mass
at most 16n⁴e under any permutation. Nonnegativity of e covers the edgeless singleton. -/
theorem mass_sub_permutation_le [Fintype I] (hG : G.Connected)
    (ρ : Perm I →* Matrix.unitaryGroup α ℂ) (ψ : Matrix α β ℂ) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i j, G.Adj i j → mass (ψ - (ρ (swap i j)).val * ψ) ≤ 4 * e)
    (σ : Perm I) :
    mass (ψ - (ρ σ).val * ψ) ≤ 16 * (Fintype.card I : ℝ) ^ 4 * e := by
  obtain ⟨w, hw, rfl⟩ := exists_permutation_word hG σ
  have hlen : (w.length : ℝ) ≤ 2 * (Fintype.card I : ℝ) ^ 2 := by exact_mod_cast hw
  have hroot := (sqrt_mass_sub_word_le ρ ψ h w).trans
    (mul_le_mul_of_nonneg_right hlen (Real.sqrt_nonneg _))
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
  have hm (φ : Matrix α β ℂ) : 0 ≤ mass φ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.sq_sqrt (hm _), mul_pow, Real.sq_sqrt (by positivity)] at hs
  exact hs.trans_eq (by ring)

end SpectralSoundness.Packets

end
