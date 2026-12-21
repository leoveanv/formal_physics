/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Gates
public import SpectralSoundness.Verifier.Embedding
public import SpectralSoundness.Verifier.Initialization
public import SpectralSoundness.Verifier.Resources

/-!
# Unitary evolution on the work basis

The initial clean subspace and every printed elementary operator have
the declared meanings. In particular multiplication of the placed gates
preserves the full squared norm on arbitrary amplitudes. Split this norm
by the two possible outcomes of one wire, without a division by the mass
of either outcome.

* `product_isometry` preserves total mass through the ordered circuit.
* `Plan.outcome_sum` accounts for both possible output values.
-/

@[expose] public section

namespace SpectralSoundness.Verifier

open History Matrix
open scoped Matrix

variable {d : ℕ}

/-- An elementary step is an isometry on the whole register. -/
theorem Step.isometry (g : Step d) : g.matrixᴴ * g.matrix = 1 :=
  embed_isometry g.ports g.gate.isometry

/-- The placed operation as a unitary in the history calculation. -/
noncomputable def Step.unitary (g : Step d) : unitaryGroup (Work d) ℂ :=
  ⟨g.matrix, g.isometry, mul_eq_one_comm.mp g.isometry⟩

/-- Isometry of the chronological product. -/
theorem product_isometry (gs : List (Step d)) : (product gs)ᴴ * product gs = 1 := by
  induction gs with
  | nil => simp [product]
  | cons g gs ih =>
    rw [product, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (product gs)ᴴ,
      ih, Matrix.one_mul, g.isometry]

/-- Every printed circuit preserves squared mass. -/
theorem weight_execute (gs : List (Step d)) (y : Work d → ℂ) :
    weight (execute gs y) = weight y := by
  have h := State.mass_mul_of_isometry (product_isometry gs) (Matrix.replicateCol Unit y)
  rw [execute_eq_product]
  simpa only [← Matrix.replicateCol_mulVec, mass, weight, Matrix.replicateCol_apply,
    Fintype.sum_unique] using h

/-- Output result zero or one is an orthogonal test. -/
theorem measure_projector (q : Fin d) (b : Fin 2) : IsOrthogonalProjector (measure q b) := by
  constructor
  · rw [IsHermitian, measure, diagonal_conjTranspose]
    congr 1
    funext w
    simp
  · rw [measure, diagonal_mul_diagonal]
    congr 1
    funext w
    split <;> simp

/-- The diagonal test retains exactly the amplitudes with its indicated bit. -/
theorem weight_measure (q : Fin d) (b : Fin 2) (y : Work d → ℂ) :
    weight (measure q b *ᵥ y) = ∑ z, if z q = b then ‖y z‖ ^ 2 else 0 := by
  unfold weight measure
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [mulVec_diagonal]
  split <;> simp

/-- The two readout events partition the mass. -/
theorem Plan.outcome_sum (P : Plan d) (y : Work d → ℂ) :
    P.outcome 0 y + P.outcome 1 y = weight y := by
  rw [← weight_execute P.steps y, outcome, outcome, ← Finset.sum_add_distrib, weight]
  apply Finset.sum_congr rfl
  intro z _
  have split : z P.output = 0 ∨ z P.output = 1 := by omega
  rcases split with h | h <;> simp [h]

/-- The pre-routing program includes all ancillary positions of every copy,
the threshold array and the designated output. -/
def Vote.plan (m : ℕ) (hm : 0 < m) (V : Circuit) : Plan (Vote.size m V.wires) :=
  ⟨Vote.program m hm V, Vote.zeros m V, Vote.zeros_nodup m V, Vote.output m V.wires⟩

end SpectralSoundness.Verifier

end
