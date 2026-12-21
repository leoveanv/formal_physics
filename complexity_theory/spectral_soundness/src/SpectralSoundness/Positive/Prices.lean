/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Acceptance
public import SpectralSoundness.Physical.Block
public import SpectralSoundness.Physical.Padding
import Mathlib.Tactic.Ring

/-!
# The cost of the trial with the original occurrence prices

A symmetry check annihilates the encoded vector even when the logical energy is
positive. This removes every pair as well as color tag zero from the expectation,
but not from the normalization. The other vertex occurrences retain price
one over twice the number of sites times the number of vertex tags.

* `weighted_encoded_cost` is an equality before minimizing, with no division by
  the mass of a placement.
* `package_energy_le` compares the numbered ensemble with the named row costs.
* `row_count_le_tags` charges a declared port for every input occurrence.
-/

public section

namespace SpectralSoundness

open Hamiltonian Walk
open scoped Matrix

namespace Physical.Plan

variable {N G B g : ℕ} {F I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I]
    (p : Plan N G B g F I) (hG : 2 ≤ G) (hp : p.Proper)
    (Q : Matrix (Fin N) (Fin N) ℝ) (ψ : (Fin N → Fin 2) → ℂ)

/-- The price of the vertex tags is unchanged when the symmetry costs vanish.
The identity applies to any logical vector, not just a common zero. -/
theorem weighted_encoded_cost :
    (∑ r : PacketRow Q (g + 1), rowPrice Q (g + 1) r *
      mass (p.globalCheck hG hp r * Matrix.replicateCol Unit (p.encoded ψ))) =
      1 / (2 * (N : ℝ) * ((g + 1 : ℕ) : ℝ)) *
        ∑ w, ∑ c, mass (embedOperator
          (Function.Embedding.subtype (· ∈ ({w} : Finset (Fin N))))
          (p.colorCheck hG w c) * Matrix.replicateCol Unit (p.encoded ψ)) := by
  have symmetry (S : Finset (Fin N)) :
      mass (embedOperator (Function.Embedding.subtype (· ∈ S)) (p.symmetryReject S) *
        Matrix.replicateCol Unit (p.encoded ψ)) = 0 := by
    rw [← Matrix.replicateCol_mulVec, p.embedOperator_symmetryReject_mulVec_encoded,
      Matrix.replicateCol_zero]
    simp [mass]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.mul_sum]
  simp only [globalCheck_pair, symmetry, mul_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Fin.sum_univ_succ, p.globalCheck_zero, symmetry, mul_zero, zero_add, Finset.mul_sum]
  simp only [rowPrice, Fintype.card_fin, globalCheck_succ]

end Physical.Plan

namespace Input

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n)

/-- An input without empty supports retains its full occurrence count in the plan. -/
theorem retained_count_eq (ports : ∀ i, 0 < (H.arity i).val) :
    (nonemptyIndices H).length = H.M := by
  rw [nonemptyIndices, List.filter_eq_self.mpr fun i _ ↦ decide_eq_true (ports i),
    List.length_finRange]

/-- Every row uses at least one active wire. The bound counts repeated occurrences
separately and also covers an arbitrarily large register of idle input qubits. -/
theorem row_count_le_tags (ports : ∀ i, 0 < (H.arity i).val) :
    H.M ≤ activeSide H ^ 2 * (Δ + 2) := by
  have h := nonemptyIndices_le_degree_mul_active H
  rw [retained_count_eq H ports, Nat.mul_comm] at h
  exact h.trans (Nat.mul_le_mul (activeWires_le_activeSide_sq H) (Nat.le_succ _))

/-- The measured list has the same expectation in numbered and row coordinates.
This direction of the variational bound needs just one normalized trial. -/
theorem package_energy_le (j : ℕ) [NeZero (plan H j).dimension]
    (P : ∀ r : Check H j, RowProjector (plan H j).dimension r)
    (ψ : Matrix (Fin (activeSide H ^ 2) → Fin (plan H j).dimension) Unit ℂ)
    (hψ : mass ψ = 1) :
    groundEnergy (sampledHamiltonian (package H j P)) ≤
      ∑ r, rowPrice (walkLaw H j) (Δ + 2) r * checkCost H j P ψ r := by
  let _ : NeZero (activeSide H ^ 2) := ⟨(walkSites_pos H).ne'⟩
  apply (groundEnergy_le_sampled_rejection (package H j P) ψ hψ).trans_eq
  unfold package
  exact weighted_rejection_packetEnsemble _ _ _ _ _ _ _ _ _

/-- Cancel the site count against the port count, not the number of activations.
The logical energy here is the raw sum; the only divisor remaining is M. -/
theorem trial_price_le {N J M t B : ℕ} {E : ℝ} (hM : 0 < M) (hcount : M ≤ N * J)
    (hE : 0 ≤ E) :
    (t : ℝ) * (1 / (2 * (N : ℝ) * J) * ((B : ℝ) ^ 2 * E)) ≤
      (t : ℝ) * (B : ℝ) ^ 2 / 2 * (E / M) := by
  have price : 1 / (2 * (N : ℝ) * J) ≤ 1 / (2 * (M : ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (by positivity)
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right price (by positivity : 0 ≤ (B : ℝ) ^ 2 * E))
    (Nat.cast_nonneg t)).trans_eq
  ring

end Input
end SpectralSoundness

end
