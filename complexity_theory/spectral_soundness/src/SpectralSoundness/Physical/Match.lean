/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Matching.Pass

/-!
# Charging an exposed decoder branch to the physical vertex check

On a state fixed by the row projection, collisions in any observed component have
zero amplitude. Consequently the exposed event already lies in the legal component
sectors used in the matching argument.

* `exposed_le_vertex` first inserts the physical color rejection on those sectors.
  This step uses equality of the actual first roles and of the retained recovery
  records, not just equality of single-wire output distributions. The logical projector,
  the joint isometry and the label restriction together cost at most the rejected mass.

All comparisons retain the original reference. Neither the projection nor the exposure
event is normalized, and the vertex may reject illegal labels on unrelated wires.
-/

public section

namespace SpectralSoundness.Physical.Plan

open State

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I)
    [Field F] [Fintype F] [DecidableEq F] {E : Type}

omit [Field F] in
-- A collision makes the corresponding tensor factor vanish in every column.
private theorem zero_of_not_legalFor (keep : Fin N → Finset (Fin N)) (i : I)
    (φ : Matrix p.Word E ℂ) (hφ : p.rowPass keep i * φ = φ) (c : p.Word)
    (hc : ¬p.legalFor keep i c) (e : E) : φ c e = 0 := by
  classical
  unfold legalFor at hc
  obtain ⟨a, ha⟩ := not_forall.mp hc
  obtain ⟨j, hj⟩ := not_forall.mp ha
  have hm : (p.row i).ports a ∈ Set.range (p.row i).ports := ⟨a, rfl⟩
  rw [← hφ, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  apply mul_eq_zero_of_left
  rw [rowPass, wireTensor_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ ((p.row i).ports a))
  rw [ite_eq_left hm]
  exact p.componentAccept_apply_eq_zero keep _ _ _ j hj

-- Insert the component legality mask only on the projected input, not after
-- applying the vertex projector, which need not preserve component symmetry.
private theorem exposed_eq_matchedBranch (keep : Fin N → Finset (Fin N)) (i : I)
    (seed : F × F) (target : p.Targets keep i)
    (φ : Matrix p.Word E ℂ) (hφ : p.rowPass keep i * φ = φ) :
    p.restrictWord (p.exposed keep i seed target) φ =
      p.matchedBranch keep i seed target (φ.submatrix p.regroup id) := by
  classical
  ext c e
  have he : p.regroupState (φ.submatrix p.regroup id) = φ := by
    ext d f
    simp only [regroupState, Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq]
  rw [matchedBranch, he]
  by_cases hc : p.legalFor keep i c
  · simp only [restrictWord, Matrix.of_apply, hc, true_and]
  · simp only [restrictWord, Matrix.of_apply, hc, false_and,
      p.zero_of_not_legalFor keep i φ hφ c hc e, ite_self]

variable [Fintype E]

-- Restricting amplitudes is contractive even when the branch is empty.
private theorem mass_matchedBranch_le (keep : Fin N → Finset (Fin N)) (i : I)
    (seed : F × F) (target : p.Targets keep i) (ψ : Matrix (Fin N → Fin p.dimension) E ℂ) :
    mass (p.matchedBranch keep i seed target ψ) ≤ mass ψ := by
  rw [← p.mass_regroupState ψ]
  refine Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun e _ ↦ ?_
  rw [matchedBranch, restrictWord, Matrix.of_apply]
  split
  · exact le_rfl
  · rw [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _

variable [Fintype I]

/-- At fixed seed, exposure at one common site lets the actual color projector
pay for the logical rejection on that exposed branch, with coefficient one. -/
theorem exposed_le_vertex (hp : p.Proper) (keep : Fin N → Finset (Fin N)) (i : I)
    (seed : F × F) (hG : 2 ≤ G) (w : Fin N) (target : p.Targets keep i)
    (ht : ∀ a, (target a).val.1 = w) (φ : Matrix p.Word E ℂ)
    (hφ : p.rowPass keep i * φ = φ) :
    p.successCost keep i hG seed (p.restrictWord (p.exposed keep i seed target) φ) ≤
      mass (embedOperator (Function.Embedding.subtype (· ∈ ({w} : Finset (Fin N))))
        (p.colorCheck hG w (p.color i)) * φ.submatrix p.regroup id) := by
  rw [p.exposed_eq_matchedBranch keep i seed target φ hφ,
    p.successCost_matchedBranch_eq keep i hG seed target w ht hp]
  unfold successCost logicalCost
  refine (mass_project_le ((isOrthogonalProjector_iff_isStarProjection _).mp
    (p.logicalProjector i).property) _).trans ?_
  rw [mass_readSuccess]
  exact p.mass_matchedBranch_le keep i seed target _

end SpectralSoundness.Physical.Plan

end
