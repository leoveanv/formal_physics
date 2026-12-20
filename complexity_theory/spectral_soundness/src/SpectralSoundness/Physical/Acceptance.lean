/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Checks
public import SpectralSoundness.Physical.Completeness.Recovery

/-!
# Every packet check annihilates the encoded common zero

The very same physical vector passes all sampling outcomes. For symmetry, regroup the
placement isometry by source and then role. Every column is invariant under permutations
of whole packets and has distinct labels. For a color, hold all other sites fixed. Each
nonzero label sector determines a placement and hence passes the distinctness test.
Exact recovery then gives acceptance at every activated occurrence and seed in that sector.

* `embedOperator_symmetryReject_mulVec_encoded` handles any set of sites, including loops.
* `vertexReject_mul_encoded` and `embedOperator_colorCheck_mulVec_encoded` transfer the
  logical kernels to a simultaneous physical color test without restricting spectators.
* `encoded_kernel` covers the full list of vertex and supported pair occurrences.
-/

public section

namespace SpectralSoundness.Physical.Plan

open Hamiltonian Packets Walk
open scoped Matrix

variable {N G B g : ℕ} {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    (p : Plan N G B g F I)

-- The placement factors in the encoded state are indexed by pairs. Currying those
-- indices gives the nested tensor used by the symmetry operator, on joint payload data.
omit [Field F] in
private theorem placed_eq_uniformClouds (v : (Fin N × Fin (2 * G - 1) → F → F → F) → ℂ) :
    Matrix.replicateCol Unit (p.placed v) =
      (p.uniformClouds * Matrix.replicateCol Unit
        (v ∘ (Equiv.curry (Fin N) (Fin (2 * G - 1)) (F → F → F)).symm)).submatrix p.regroup id := by
  ext z r
  rw [Matrix.replicateCol_apply, placed, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
    Matrix.mul_apply, ← (Equiv.curry (Fin N) (Fin (2 * G - 1)) (F → F → F)).symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [uniformBlocks_apply, Fintype.prod_prod_type]
  rfl

/-- The placed state passes the simultaneous whole-packet permutation and distinctness
check on every site set. This holds independently of the input row kernels. -/
theorem embedOperator_symmetryReject_mulVec_encoded (ψ : (Fin N → Fin 2) → ℂ)
    (S : Finset (Fin N)) :
    embedOperator (Function.Embedding.subtype (· ∈ S)) (p.symmetryReject S) *ᵥ p.encoded ψ = 0 := by
  rw [← Matrix.replicateCol_eq_zero (ι := Unit), Matrix.replicateCol_mulVec, encoded,
    placed_eq_uniformClouds, embedOperator_symmetryReject_mul_uniformClouds]

variable [Fintype I] (hG : 2 ≤ G) (hp : p.Proper) (ψ : (Fin N → Fin 2) → ℂ)
    (hz : ∀ i, (p.logicalProjector i).1 *ᵥ ψ = 0)

include hp hz in
/-- At every assignment to the other sites the color projector has zero output.
Illegal controls have no amplitude; legal ones pass every activated test separately. -/
theorem vertexReject_mul_encoded (w : Fin N) (c : Fin g) (t : p.SiteRest w) :
    p.vertexReject hG w c *
      Matrix.replicateCol Unit (fun v ↦ p.encoded ψ (p.siteWord w t v)) = 0 := by
  apply (p.vertexReject_mul_eq_zero_iff hG w c hp _).mpr
  intro l
  by_cases h : ∀ u, p.encoded ψ (p.sectorWord w t l u) = 0
  · have hs : p.vertexSlice w
        (Matrix.replicateCol Unit (fun v ↦ p.encoded ψ (p.siteWord w t v))) l = 0 := by
      ext u r
      exact h u
    rw [hs]
    split
    · intro i seed _ ha
      exact Matrix.mul_zero _
    · rfl
  -- A supported coefficient rules out the illegal branch for this entire sector.
  obtain ⟨u, hu⟩ := not_forall.mp h
  obtain ⟨d, hd⟩ := p.placement_of_encoded_sector_ne_zero w t l ψ hu
  have hl := p.legal_of_placement w t l d hd
  rw [dite_eq_left hl]
  intro i seed _ ha
  exact p.activatedReject_mul_encoded_sector hG w t l hl i seed ha d hd ψ (hz i)

include hp hz in
/-- Relabel the singleton support and reassemble its spectator slices. No averaging
or normalization across label sectors is involved. -/
theorem embedOperator_colorCheck_mulVec_encoded (w : Fin N) (c : Fin g) :
    embedOperator (Function.Embedding.subtype (· ∈ ({w} : Finset (Fin N))))
      (p.colorCheck hG w c) *ᵥ p.encoded ψ = 0 := by
  rw [embedOperator_kernel]
  intro t
  rw [colorCheck, Matrix.submatrix_mulVec_equiv]
  have hv := p.vertexReject_mul_encoded hG hp ψ hz w c t
  rw [← Matrix.replicateCol_mulVec, Matrix.replicateCol_eq_zero] at hv
  change (p.vertexReject hG w c *ᵥ (fun v ↦ p.encoded ψ (p.siteWord w t v))) ∘
    singletonBasis w p.dimension = 0
  rw [hv]
  rfl

include hz in
/-- Exact one-block completeness, occurrence by occurrence, for any walk matrix.
The encoded vector is common to all rows, with no product assumption on the logical input. -/
theorem encoded_kernel (Q : Matrix (Fin N) (Fin N) ℝ) (r : PacketRow Q (g + 1)) :
    p.globalCheck hG hp r *ᵥ p.encoded ψ = 0 := by
  rcases r with ⟨w, c⟩ | a
  · cases c using Fin.cases with
    | zero => rw [globalCheck_zero, embedOperator_symmetryReject_mulVec_encoded]
    | succ c => rw [globalCheck_succ, p.embedOperator_colorCheck_mulVec_encoded hG hp ψ hz]
  · rw [globalCheck_pair, embedOperator_symmetryReject_mulVec_encoded]

end SpectralSoundness.Physical.Plan

end
