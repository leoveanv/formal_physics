/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Repetition.Regroup
public import SpectralSoundness.Hamiltonian.GroundEnergy
import SpectralSoundness.State.Energy
import SpectralSoundness.State.Simultaneous
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Quantitative completeness of aligned repetition

For a fixed occurrence, the all-pass projection sends a tensor power to the tensor power
of the passing branch. Thus a one-block rejection of mass r costs exactly 1 − (1 − r)ᵗ
on a normalized product trial. Bernoulli's inequality bounds this by t r before averaging
with the original weights.

* `groundEnergy_repeatedEnsemble_le` uses one ground vector for every occurrence and pulls
  its tensor power back to the physical sites. Only the trial state factors over copies;
  the repeated minimum is over the entire physical space.
-/

public section

namespace SpectralSoundness.Repetition

open Hamiltonian

variable {α : Type} {t : ℕ}

-- The single column carries the whole block, including any entanglement among its sites.
private noncomputable def powerColumn (t : ℕ) (ψ : Matrix α (Fin 1) ℂ) :
    Matrix (Fin t → α) (Fin 1) ℂ :=
  Matrix.of fun x b ↦ ∏ j, ψ (x j) b

variable [Fintype α]

-- The factorization also holds for a pass branch of mass zero.
private theorem mass_powerColumn (t : ℕ) (ψ : Matrix α (Fin 1) ℂ) :
    mass (powerColumn t ψ) = mass ψ ^ t := by
  simp only [mass, Fintype.sum_unique, powerColumn, Matrix.of_apply, norm_prod,
    ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin t) (z : α) ↦ ‖ψ z default‖ ^ 2),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

-- A single change of row basis preserves the mass both before and after each check.
private theorem mass_pull_column {β : Type} [Fintype β] (e : β ≃ α)
    (ψ : Matrix α (Fin 1) ℂ) : mass (ψ.submatrix e id) = mass ψ :=
  e.sum_comp (fun x ↦ ∑ b, ‖ψ x b‖ ^ 2)

variable [DecidableEq α]

-- Contract the all-pass matrix against the trial one copy at a time.
private theorem pass_mul_powerColumn (t : ℕ) (P : Matrix α α ℂ) (ψ : Matrix α (Fin 1) ℂ) :
    (1 - Reserve.rejection P Finset.univ) * powerColumn t ψ =
      powerColumn t ((1 - P) * ψ) := by
  rw [Reserve.rejection, sub_sub_cancel]
  ext x b
  simp only [powerColumn, Matrix.mul_apply, Matrix.of_apply, Finset.mem_univ, ↓reduceIte,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (j : Fin t) (z : α) ↦ (1 - P) (x j) z * ψ z b)).symm

-- Split both trials into pass and reject branches. Only the pass branch factors.
private theorem mass_rejection_powerColumn_le (t : ℕ) {P : Matrix α α ℂ}
    (hP : IsOrthogonalProjector P) (ψ : Matrix α (Fin 1) ℂ) (hψ : mass ψ = 1) :
    mass (Reserve.rejection P Finset.univ * powerColumn t ψ) ≤ (t : ℝ) * mass (P * ψ) := by
  have hp := (State.isOrthogonalProjector_iff_isStarProjection _).mp hP
  have hr := (State.isOrthogonalProjector_iff_isStarProjection _).mp
    (rejection_isOrthogonalProjector hP (Finset.univ : Finset (Fin t)))
  have hsingle := State.mass_mul_add_mass_one_sub_mul hp ψ
  have hfull := State.mass_mul_add_mass_one_sub_mul hr (powerColumn t ψ)
  rw [hψ] at hsingle
  rw [pass_mul_powerColumn, mass_powerColumn, mass_powerColumn, hψ, one_pow,
    eq_sub_of_add_eq' hsingle] at hfull
  -- Bernoulli's inequality needs only the one-block rejection bound.
  have hle := (State.mass_project_le hp ψ).trans_eq hψ
  have hpow := one_add_mul_le_pow (neg_le_neg (hle.trans one_le_two)) t
  rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at hpow
  rw [eq_sub_of_add_eq hfull]
  exact sub_le_comm.mp hpow

/-- The actual same-occurrence OR increases the minimum weighted rejection by at most
the copy count. No commutation between distinct occurrences is needed. -/
theorem groundEnergy_repeatedEnsemble_le {n q k g M t : ℕ} [NeZero q]
    (H : ProjectorEnsemble n q k g M) (ht : 0 < t) :
    groundEnergy (sampledHamiltonian (repeatedEnsemble H ht)) ≤
      (t : ℝ) * groundEnergy (sampledHamiltonian H) := by
  obtain ⟨v, _, _, hv, hcost⟩ := exists_ground_sampled_rejection H
  let ψ := Matrix.replicateCol (Fin 1) ⇑v
  let e := siteBasis q t (Fin n)
  let K := repeatedEnsemble H ht
  -- Pull the same normalized trial back to the actual site alphabet for all occurrences.
  have hunit : mass ((powerColumn t ψ).submatrix e id) = 1 := by
    rw [mass_pull_column, mass_powerColumn, show mass ψ = 1 from hv, one_pow]
  refine (groundEnergy_le_sampled_rejection K _ hunit).trans ?_
  rw [← hcost, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let P := embedProjector (H.layout.wires i) (H.term i)
  -- The ordered supports and weights are unchanged, including rows of weight zero.
  have hrow : (embedProjector (K.layout.wires i) (K.term i)).1 =
      (Reserve.rejection P.1 Finset.univ).submatrix e e :=
    (Matrix.reindex e e).eq_symm_apply.mpr (reindex_embedProjector_repeatedEnsemble H ht i)
  rw [hrow, Matrix.submatrix_mul_equiv, mass_pull_column, mul_left_comm (t : ℝ)]
  exact mul_le_mul_of_nonneg_left (mass_rejection_powerColumn_le t P.2 ψ hv)
    (H.weight_nonneg i)

end SpectralSoundness.Repetition

end
