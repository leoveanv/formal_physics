/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Repetition.Regroup
public import SpectralSoundness.Hamiltonian.EnergyBounds
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Exact zero for aligned repetition

A zero of the sampled Hamiltonian supplies a common kernel vector only for the rows of
positive weight. Its tensor power passes those same rows on every copy. Pulling that
vector back to the site basis produces a nonzero witness for the actual repeated list,
without imposing any condition on rows of weight zero.

* `groundEnergy_repeatedEnsemble_eq_zero` transfers exact completeness at every positive
  copy count, independently of the probe count or the repair estimate.
-/

public section

namespace SpectralSoundness.Repetition

open Hamiltonian
open scoped Matrix

variable {n q k g M t : ℕ}

-- Nonnegative weights prevent cancellation. Zero-weight checks remain unconstrained.
private theorem sampled_zero_iff [NeZero q] (H : ProjectorEnsemble n q k g M) :
    groundEnergy (sampledHamiltonian H) = 0 ↔
      ∃ v ≠ (0 : (Fin n → Fin q) → ℂ), ∀ i, 0 < H.weight i →
        (embedProjector (H.layout.wires i) (H.term i)).1 *ᵥ v = 0 :=
  weightedProjectors_groundEnergy_zero_iff
    (fun i ↦ embedProjector (H.layout.wires i) (H.term i)) H.weight H.weight_nonneg

-- The all-pass matrix contracts independently against each factor of this witness.
private theorem rejection_mulVec_prod_eq_zero {α : Type} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℂ} {v : α → ℂ} (hv : P *ᵥ v = 0) :
    Reserve.rejection P (Finset.univ : Finset (Fin t)) *ᵥ (fun x ↦ ∏ j, v (x j)) = 0 := by
  have hpass : (1 - P) *ᵥ v = v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_zero]
  rw [Reserve.rejection, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  funext x
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mem_univ, ↓reduceIte,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : Fin t) (z : α) ↦ (1 - P) (x j) z * v z)]
  exact Finset.prod_congr rfl fun j _ ↦ (congrFun hpass (x j)).symm

/-- Aligned repetition preserves zero ground energy. The witness is a tensor power of
one common zero, not a row-dependent choice of a vector for each check. -/
theorem groundEnergy_repeatedEnsemble_eq_zero [NeZero q] (H : ProjectorEnsemble n q k g M)
    (ht : 0 < t) (hzero : groundEnergy (sampledHamiltonian H) = 0) :
    groundEnergy (sampledHamiltonian (repeatedEnsemble H ht)) = 0 := by
  obtain ⟨v, hv, hpass⟩ := (sampled_zero_iff H).mp hzero
  let e := siteBasis q t (Fin n)
  let w := fun x : Fin t → Fin n → Fin q ↦ ∏ j, v (x j)
  apply (sampled_zero_iff _).mpr
  refine ⟨w ∘ e, ?_, ?_⟩
  · -- A constant word at any nonzero coefficient witnesses nonvanishing.
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hv
    intro h
    have hz := congrFun h (e.symm (fun _ ↦ x))
    rw [Function.comp_apply, Equiv.apply_symm_apply, Pi.zero_apply] at hz
    exact (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hx) hz
  · intro i hi
    let K := repeatedEnsemble H ht
    let A := (embedProjector (K.layout.wires i) (K.term i)).1
    have hw : Matrix.reindex e e A *ᵥ w = 0 := by
      rw [reindex_embedProjector_repeatedEnsemble H ht i]
      exact rejection_mulVec_prod_eq_zero (hpass i hi)
    exact (pull_kernel e.symm A w).mp hw

end SpectralSoundness.Repetition

end
