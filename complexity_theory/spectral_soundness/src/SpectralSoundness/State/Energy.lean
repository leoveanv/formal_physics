/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.State.Mixture
public import SpectralSoundness.Hamiltonian.SampledHamiltonian

/-!
# Weighted rejection and the spectral minimum

Each check acts on the physical rows of a single joint state. Its rejection mass gives
the corresponding summand of the energy, regardless of commutation among checks. The
weights need not be rescaled after deletion. For a normalized check list we use its
embedded terms and its original probability weights exactly as in `sampledHamiltonian`.

* `jointExpectation_weightedProjectors` converts the Hamiltonian to a sum of rejection masses.
* `groundEnergy_mul_mass_le_weighted_rejection` applies also to subnormalized branches.
* `exists_ground_weighted_rejection` realizes equality on a unit ground vector.
* `le_groundEnergy_weightedProjectors_iff` and `le_groundEnergy_sampledHamiltonian_iff`
  characterize spectral lower bounds by rejection bounds on all normalized joint states.
  The reverse implication needs only one reference column.
-/

public section

namespace SpectralSoundness

open Hamiltonian
open scoped Matrix

universe u

section Weighted

variable {ι : Type} [Fintype ι] {q n : ℕ}
    (P : ι → {A : QuditOperator q (Fin n) // IsOrthogonalProjector A}) (w : ι → ℝ)

/-- The weighted sum of rejected masses is the energy of the joint state, with no
normalization factor for either the weights or the columns. -/
theorem jointExpectation_weightedProjectors {β : Type*} [Fintype β]
    (ψ : Matrix (Fin n → Fin q) β ℂ) :
    jointExpectation (weightedProjectors P w).1 ψ = ∑ i, w i * mass ((P i).1 * ψ) := by
  rw [weightedProjectors, jointExpectation_weighted_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg (w i * ·) (jointExpectation_projector (P i).2 ψ)

variable [NeZero q]

/-- On a branch, the minimum energy is charged in proportion to its probability.
No positivity or unit-sum condition on the weights is needed for this comparison. -/
theorem groundEnergy_mul_mass_le_weighted_rejection {β : Type*} [Fintype β]
    (ψ : Matrix (Fin n → Fin q) β ℂ) :
    groundEnergy (weightedProjectors P w) * mass ψ ≤ ∑ i, w i * mass ((P i).1 * ψ) := by
  rw [← jointExpectation_weightedProjectors]
  exact groundEnergy_mul_mass_le_jointExpectation _ ψ

/-- An arbitrary reference cannot reduce the cost of a normalized state below the
one-register ground energy. Only the sum of column masses is fixed. -/
theorem groundEnergy_le_weighted_rejection {β : Type*} [Fintype β]
    (ψ : Matrix (Fin n → Fin q) β ℂ) (hψ : mass ψ = 1) :
    groundEnergy (weightedProjectors P w) ≤ ∑ i, w i * mass ((P i).1 * ψ) := by
  simpa only [hψ, mul_one] using groundEnergy_mul_mass_le_weighted_rejection P w ψ

/-- A unit ground vector, viewed as a single reference column, realizes the spectral
minimum as an exact weighted rejection cost. -/
theorem exists_ground_weighted_rejection (β : Type*) [Fintype β] [Unique β] :
    ∃ v : EuclideanSpace ℂ (Fin n → Fin q),
      ‖v‖ = 1 ∧ (weightedProjectors P w).1 *ᵥ ⇑v = groundEnergy (weightedProjectors P w) • ⇑v ∧
      mass (Matrix.replicateCol β ⇑v) = 1 ∧
      ∑ i, w i * mass ((P i).1 * Matrix.replicateCol β ⇑v) =
        groundEnergy (weightedProjectors P w) := by
  obtain ⟨v, hv, he, hm, hE⟩ := exists_ground_column (weightedProjectors P w) β
  exact ⟨v, hv, he, hm, (jointExpectation_weightedProjectors P w _).symm.trans hE⟩

/-- A uniform lower bound on weighted rejection over normalized joint states is equivalent
to the spectral bound. The columns may encode any finite reference or branch history. -/
theorem le_groundEnergy_weightedProjectors_iff (c : ℝ) :
    c ≤ groundEnergy (weightedProjectors P w) ↔
      ∀ (β : Type u) [Fintype β] (ψ : Matrix (Fin n → Fin q) β ℂ), mass ψ = 1 →
        c ≤ ∑ i, w i * mass ((P i).1 * ψ) := by
  constructor
  · intro h β _ ψ hψ
    exact h.trans (groundEnergy_le_weighted_rejection P w ψ hψ)
  · intro h
    obtain ⟨v, _, _, hm, hE⟩ := exists_ground_weighted_rejection P w PUnit.{u + 1}
    exact (h _ (Matrix.replicateCol _ ⇑v) hm).trans_eq hE

end Weighted

section Sampled

variable {q n k g M : ℕ} (H : ProjectorEnsemble n q k g M)

/-- For a local ensemble each rejection is computed with its declared embedding. There
is no additional division by the number of occurrences. -/
theorem jointExpectation_sampledHamiltonian {β : Type*} [Fintype β]
    (ψ : Matrix (Fin n → Fin q) β ℂ) :
    jointExpectation (sampledHamiltonian H).1 ψ =
      ∑ i, H.weight i * mass ((embedProjector (H.layout.wires i) (H.term i)).1 * ψ) :=
  jointExpectation_weightedProjectors (fun i ↦ embedProjector (H.layout.wires i) (H.term i))
    H.weight ψ

variable [NeZero q]

/-- The probability-weighted rejection of any normalized physical state, including one
entangled with other registers, bounds the sampled ground energy from above. -/
theorem groundEnergy_le_sampled_rejection {β : Type*} [Fintype β]
    (ψ : Matrix (Fin n → Fin q) β ℂ) (hψ : mass ψ = 1) :
    groundEnergy (sampledHamiltonian H) ≤
      ∑ i, H.weight i * mass ((embedProjector (H.layout.wires i) (H.term i)).1 * ψ) :=
  groundEnergy_le_weighted_rejection (fun i ↦ embedProjector (H.layout.wires i) (H.term i))
    H.weight ψ hψ

/-- In a normalized local ensemble the spectral minimum is attained by the rejection
probability of a single ground vector, without any extra reference data. -/
theorem exists_ground_sampled_rejection :
    ∃ v : EuclideanSpace ℂ (Fin n → Fin q),
      ‖v‖ = 1 ∧ (sampledHamiltonian H).1 *ᵥ ⇑v = groundEnergy (sampledHamiltonian H) • ⇑v ∧
      mass (Matrix.replicateCol (Fin 1) ⇑v) = 1 ∧
      ∑ i, H.weight i * mass ((embedProjector (H.layout.wires i) (H.term i)).1 *
        Matrix.replicateCol (Fin 1) ⇑v) = groundEnergy (sampledHamiltonian H) :=
  exists_ground_weighted_rejection (fun i ↦ embedProjector (H.layout.wires i) (H.term i))
    H.weight (Fin 1)

/-- Spectral soundness of the sampled operator is exactly a bound on the weighted
rejection of every normalized joint state, using the same state across all occurrences. -/
theorem le_groundEnergy_sampledHamiltonian_iff (c : ℝ) :
    c ≤ groundEnergy (sampledHamiltonian H) ↔
      ∀ (β : Type u) [Fintype β] (ψ : Matrix (Fin n → Fin q) β ℂ), mass ψ = 1 →
        c ≤ ∑ i, H.weight i * mass ((embedProjector (H.layout.wires i) (H.term i)).1 * ψ) :=
  le_groundEnergy_weightedProjectors_iff (fun i ↦ embedProjector (H.layout.wires i) (H.term i))
    H.weight c

end Sampled

end SpectralSoundness

end
