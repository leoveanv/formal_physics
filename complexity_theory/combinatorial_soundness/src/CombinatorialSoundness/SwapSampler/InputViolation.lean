/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Hamiltonian.InputMinimumViolatedWeight
public import CombinatorialSoundness.SwapSampler.Preprocessing

/-!
# Minimum input violation and active witnesses

The swap-sampler soundness argument produces one nonzero vector on the active wires.
To compare its rejected occurrences with the input minimum, we copy the vector onto
every idle-wire slice in the original wire order, then normalize once. The embedded
projectors act independently on the slices. In the absence of a scalar identity, all
omitted terms act by zero, and the retained list indexes distinct original occurrences
even when two projectors agree.

* `input_minimum_attained` and `input_minimum_le` justify the minimum by taking the
  least realized natural count before dividing by the original list length.
* `input_minimum_nonneg` and `input_minimum_eq_zero_of_ground_zero` handle the
  zero-weight case and relate it to a common kernel.
* `exists_unit_input_count_eq_active_count` preserves the count exactly.
* `input_minimum_mul_le_active_count` gives the lower bound used in the host argument.
-/

public section

namespace CombinatorialSoundness.SwapSampler

open Hamiltonian

variable {Γ : LocalLiteralLanguage} {k din n : ℕ} (H : InputHamiltonianSpec Γ k din n)

open Classical in
/-- One unit vector realizes the minimum, without a continuity assumption on rejection. -/
theorem input_minimum_attained :
    ∃ ξ : EuclideanSpace ℂ (Fin n → Fin 2), ‖ξ‖ = 1 ∧
      inputMinimumViolatedWeight H =
        ((Finset.univ.filter fun i ↦ (inputProjector H i).1.mulVec ξ ≠ 0).card : ℝ) / H.M := by
  -- A ground vector witnesses nonemptiness, not necessarily minimal rejection.
  obtain ⟨v, hv, _⟩ := groundEnergy_eigenvector (inputHamiltonian H)
  let count := fun ξ : {v : EuclideanSpace ℂ (Fin n → Fin 2) // ‖v‖ = 1} ↦
    (Finset.univ.filter fun i ↦ (inputProjector H i).1.mulVec ξ.val ≠ 0).card
  obtain ⟨ξ, hξ⟩ := Nat.sInf_mem (s := Set.range count) ⟨_, ⟨v, hv⟩, rfl⟩
  exact ⟨ξ.val, ξ.property, congrArg (fun m : ℕ ↦ (m : ℝ) / H.M) hξ.symm⟩

open Classical in
/-- Every unit input vector rejects at least the minimum fraction of occurrences. -/
theorem input_minimum_le (ξ : EuclideanSpace ℂ (Fin n → Fin 2)) (hξ : ‖ξ‖ = 1) :
    inputMinimumViolatedWeight H ≤
      ((Finset.univ.filter fun i ↦ (inputProjector H i).1.mulVec ξ ≠ 0).card : ℝ) / H.M := by
  unfold inputMinimumViolatedWeight
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sInf_le ⟨⟨ξ, hξ⟩, rfl⟩))
    (Nat.cast_nonneg _)

/-- The realized fraction of rejected input occurrences is nonnegative. -/
theorem input_minimum_nonneg : 0 ≤ inputMinimumViolatedWeight H := by
  obtain ⟨_, _, he⟩ := input_minimum_attained H
  rw [he]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- At zero ground energy a common unit kernel vector rejects no occurrence. -/
theorem input_minimum_eq_zero_of_ground_zero (hz : groundEnergy (inputHamiltonian H) = 0) :
    inputMinimumViolatedWeight H = 0 := by
  obtain ⟨ξ, hξ, hker⟩ := (input_groundEnergy_zero_unit_iff H).mp hz
  refine le_antisymm ?_ (input_minimum_nonneg H)
  simpa [hker] using input_minimum_le H ξ hξ

-- The same normalized lift works for every retained occurrence, including duplicates.
private theorem exists_unit_lift (φ : (Fin (activeWires H).length → Fin 2) → ℂ) (hφ : φ ≠ 0) :
    ∃ ξ : EuclideanSpace ℂ (Fin n → Fin 2), ‖ξ‖ = 1 ∧
      ∀ j, (inputProjector H ((nonemptyIndices H).get j)).1.mulVec ξ ≠ 0 ↔
        (activeProjector H j).1.mulVec φ ≠ 0 := by
  let v : (Fin n → Fin 2) → ℂ := fun x ↦ φ (wireBasis (activeWire H) x).1
  -- Restricting to the all-zero idle assignment recovers the original witness.
  have hv : v ≠ 0 := by
    intro h
    apply hφ
    funext x
    simpa [v] using congrFun h ((wireBasis (activeWire H)).symm (x, 0))
  let w : EuclideanSpace ℂ (Fin n → Fin 2) := WithLp.toLp 2 v
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr ((WithLp.toLp_eq_zero 2).ne.mpr hv)
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hn]
  -- Cancel the normalization, then test the kernel on the identical idle slices.
  intro j
  apply not_congr
  rw [← embed_activeProjector, WithLp.ofLp_smul, Matrix.mulVec_smul,
    smul_eq_zero_iff_right (inv_ne_zero hn), embedOperator_kernel]
  simp [w, v]

open Classical in
/-- Without a scalar identity, a single unit input vector rejects exactly as many
occurrences as the active witness, counting repeated projectors separately. -/
theorem exists_unit_input_count_eq_active_count (hS : hasScalarOne H = false)
    (φ : (Fin (activeWires H).length → Fin 2) → ℂ) (hφ : φ ≠ 0) :
    ∃ ξ : EuclideanSpace ℂ (Fin n → Fin 2), ‖ξ‖ = 1 ∧
      (Finset.univ.filter fun i ↦ (inputProjector H i).1.mulVec ξ ≠ 0).card =
        (Finset.univ.filter fun j ↦ (activeProjector H j).1.mulVec φ ≠ 0).card := by
  obtain ⟨ξ, hξ, hrej⟩ := exists_unit_lift H φ hφ
  refine ⟨ξ, hξ, Eq.symm ?_⟩
  -- Match positions, not operators: equal projectors still have different input indices.
  refine Finset.card_nbij (nonemptyIndices H).get ?_
    (List.nodup_iff_injective_get.mp (nonemptyIndices_nodup H)).injOn ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hrej j).mpr (Finset.mem_filter.mp hj).2⟩
  · intro i hi
    have hne := (Finset.mem_filter.mp hi).2
    -- Every missing occurrence is a scalar zero and therefore cannot be rejected.
    have hi' : 0 < (H.arity i).val := by
      apply Nat.pos_of_ne_zero
      intro hz
      exact hne (by rw [scalarZero_term H hS hz, Matrix.zero_mulVec])
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ((mem_nonemptyIndices H i).mpr hi')
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hrej j).mp hne⟩, rfl⟩

open Classical in
/-- The active rejection count bounds the input minimum scaled by the original list
length, not by the number of retained terms. -/
theorem input_minimum_mul_le_active_count (hS : hasScalarOne H = false)
    (φ : (Fin (activeWires H).length → Fin 2) → ℂ) (hφ : φ ≠ 0) :
    inputMinimumViolatedWeight H * (H.M : ℝ) ≤
      ((Finset.univ.filter fun j ↦ (activeProjector H j).1.mulVec φ ≠ 0).card : ℝ) := by
  obtain ⟨ξ, hξ, hcount⟩ := exists_unit_input_count_eq_active_count H hS φ hφ
  rw [← hcount, ← le_div_iff₀ (Nat.cast_pos.mpr H.M_pos)]
  exact input_minimum_le H ξ hξ

end CombinatorialSoundness.SwapSampler

end
