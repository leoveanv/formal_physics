/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.History.Charges
import SpectralSoundness.LegalHistory
import Mathlib.Tactic.Linarith

/-!
# Lower bound for the guarded clock quadratic form

A NO condition on initialized work vectors suffices. Undo the cumulative
gates on the legal slices only, use the legal-history inequality, and pay for
all remaining mass directly from illegal clock pairs. The resulting bound is
homogeneous in the amplitudes. Dividing by the number of occurrences is a
separate arithmetic step.

This calculation does not assume a clock-sector promise. Its input is a
sequence of full work unitaries, not a local Hamiltonian instance.
-/

public section

namespace SpectralSoundness.History

open Matrix Finset Clock
open scoped Matrix

variable {T D ℓ : ℕ} (U : Fin T → unitaryGroup (Work D) ℂ) (a : Fin ℓ ↪ Fin D)
    (τ : Fin ℓ ↪ Fin (T + 1)) (R : Matrix (Work D) (Work D) ℂ) (ψ : Slices T D)

/-- Squared norms are nonnegative on unnormalized, possibly zero slices. -/
theorem weight_nonneg {A : Type} [Fintype A] (x : A → ℂ) : 0 ≤ weight x :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

-- The two sums may have more terms on illegal words, but none can cancel a legal one.
private theorem edge_lower (i : Fin T) :
    weight (ψ (word i.succ) - (U i).val *ᵥ ψ (word i.castSucc)) ≤
      ∑ z, edge U ψ i z := by
  rw [← edge_sum]
  apply legal_le
  intro z
  unfold edge
  split
  · exact weight_nonneg _
  · exact le_rfl

private theorem boundary_lower (j : Fin (T + 1)) (f : (Work D → ℂ) → ℝ)
    (hf : ∀ x, 0 ≤ f x) : f (ψ (word j)) ≤ ∑ z, boundary ψ j f z := by
  rw [← boundary_sum ψ j f]
  apply legal_le
  intro z
  unfold boundary
  split
  · exact hf _
  · exact le_rfl

-- Work in the initial coordinates only while using the legal-sector estimate.
private theorem legal_lower (proj : IsOrthogonalProjector R)
    (idle : ∀ r (i : Fin T), i.val < (τ r).val → U i = 1)
    (reject : ∀ y : Work D → ℂ, (∀ w, (∃ i, w (a i) = 1) → y w = 0) →
      weight y ≤ 2 * weight (R *ᵥ (forward U (Fin.last T)).val *ᵥ y)) :
    (∑ j, weight (ψ (word j))) ≤ 36 * ((T : ℝ) + 1) ^ 2 *
      ((∑ i, ∑ z, edge U ψ i z) / 2 +
        (∑ r, ∑ z, boundary ψ (τ r) (wrongBit (a r)) z) +
        ∑ z, boundary ψ (Fin.last T) (fun x ↦ weight (R *ᵥ x)) z) := by
  let V := forward U (Fin.last T)
  let x := fun j ↦ undo (forward U j) (ψ (word j))
  have no (y : Work D → ℂ) (clean : ∀ w, (∃ i, w (a i) = 1) → y w = 0) :
      weight y ≤ 2 * weight (pull V R *ᵥ y) := by
    rw [weight_pull]
    exact reject y clean
  have mass : (∑ j, weight (ψ (word j))) = ∑ j, weight (x j) :=
    sum_congr rfl fun _ _ ↦ (weight_undo ..).symm
  rw [mass]
  refine (legal_history_bound a τ _ (pull_projector V proj) no x).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by positivity)
  · refine div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ ?_) zero_le_two
    exact (weight_step U i _ _).trans_le (edge_lower U ψ i)
  · refine sum_le_sum fun r _ ↦ ?_
    have atCheck : x (τ r) = ψ (word (τ r)) := by
      unfold x undo
      rw [forward_idle U _ (idle r)]
      change (1 : Matrix (Work D) (Work D) ℂ)ᴴ *ᵥ _ = _
      rw [conjTranspose_one, one_mulVec]
    rw [atCheck]
    apply boundary_lower ψ (τ r) (wrongBit (a r))
    intro y
    exact sum_nonneg fun _ _ ↦ ite_nonneg (sq_nonneg _) le_rfl
  · exact (weight_pull_undo V R _).trans_le
      (boundary_lower ψ _ _ fun _ ↦ weight_nonneg _)

/-- The format term controls arbitrary illegal amplitudes, including coherent
superpositions with the legal history. The final test is on the physical work register. -/
theorem mass_le_raw (proj : IsOrthogonalProjector R)
    (idle : ∀ r (i : Fin T), i.val < (τ r).val → U i = 1)
    (reject : ∀ y : Work D → ℂ, (∀ w, (∃ i, w (a i) = 1) → y w = 0) →
      weight y ≤ 2 * weight (R *ᵥ (forward U (Fin.last T)).val *ᵥ y)) :
    (∑ z, weight (ψ z)) ≤ 36 * ((T : ℝ) + 1) ^ 2 * raw U a τ R ψ := by
  refine (format_cover _ fun z ↦ weight_nonneg (ψ z)).trans ?_
  rw [raw, mul_add]
  refine add_le_add (le_mul_of_one_le_left ?_ ?_) (legal_lower U a τ R ψ proj idle reject)
  · exact sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (weight_nonneg _)
  · exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))

/-- With the unweighted count and padding of the source construction, the raw
bound gives the promised normalized NO threshold. -/
theorem density_lower {m : ℕ} (hm : 0 < m) (count : m ≤ 3 * T)
    {E : ℝ} (h : 1 ≤ 36 * ((T : ℝ) + 1) ^ 2 * E) :
    1 / (↑(8 * (T + 1) : ℕ) : ℝ) ^ 3 ≤ E / m := by
  have p : 0 < (T : ℝ) + 1 := by positivity
  have scale : 0 < 36 * ((T : ℝ) + 1) ^ 2 := by positivity
  have base : 1 / (36 * ((T : ℝ) + 1) ^ 2) ≤ E :=
    (div_le_iff₀ scale).mpr (by rwa [mul_comm E])
  refine le_trans ?_ (div_le_div_of_nonneg_right base (Nat.cast_nonneg m))
  rw [div_div]
  push_cast
  have cap : (m : ℝ) ≤ 3 * T := by exact_mod_cast count
  apply one_div_le_one_div_of_le (by positivity)
  exact (mul_le_mul_of_nonneg_left (show (m : ℝ) ≤ 3 * ((T : ℝ) + 1) by linarith)
    scale.le).trans (by linarith only [show 0 ≤ ((T : ℝ) + 1) ^ 3 by positivity])

end SpectralSoundness.History

end
