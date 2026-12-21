/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Checks
public import SpectralSoundness.Physical.Completeness.Routing

/-!
# Splitting the physical norm into color sectors

The singleton basis identifies one active symbol, with all other sites kept as a
spectator word. Within the symbol a second permutation separates labels and payload.
Neither permutation uses support assumptions, so the same sums apply to the rejected
trial and to each charged copy, even when their supports differ.

* `sum_sectorWord` enumerates all physical words exactly once at any chosen site.
* `mass_colorCheck_eq_sum_vertexSlice` expresses the global cost as a sum of the
  actual rejected label slices with the spectator word held fixed.
-/

public section

namespace SpectralSoundness.Physical.Plan

open Hamiltonian
open scoped Matrix

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I)

/-- With one reference column the full squared norm is a sum over basis words. -/
theorem mass_replicateCol_unit {X : Type} [Fintype X] (v : X → ℂ) :
    mass (Matrix.replicateCol Unit v) = ∑ x, ‖v x‖ ^ 2 := by
  simp only [mass, Fintype.sum_unique, Matrix.replicateCol_apply]

-- Split at the actual embedding so the spectator coordinates match the operator.
private theorem sum_siteWord (w : Fin N) (f : (Fin N → Fin p.dimension) → ℝ) :
    ∑ t : p.SiteRest w, ∑ v, f (p.siteWord w t v) = ∑ z, f z := by
  let e := Function.Embedding.subtype (· ∈ ({w} : Finset (Fin N)))
  rw [← (wireBasis e).symm.sum_comp f, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact (singletonBasis w p.dimension).symm.sum_comp fun v ↦ f ((wireBasis e).symm (v, t))

variable [Fintype F] [DecidableEq F]

/-- Every basis word occurs once in spectator, label and payload coordinates.
This counts illegal labels as well as sectors with no amplitude. -/
theorem sum_sectorWord (w : Fin N) (f : (Fin N → Fin p.dimension) → ℝ) :
    ∑ t : p.SiteRest w, ∑ l : p.Labels w, ∑ u, f (p.sectorWord w t l u) = ∑ z, f z := by
  rw [← p.sum_siteWord w f]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Fintype.sum_prod_type']
  exact (p.vertexBasis w).symm.sum_comp fun v ↦ f (p.siteWord w t v)

variable [Field F] [Fintype I] (hG : 2 ≤ G) (w : Fin N) (c : Fin g)
    (v : (Fin N → Fin p.dimension) → ℂ)

-- The embedded check leaves the rest word untouched. After undoing the singleton
-- permutation its action is literally the local vertex matrix on this slice.
private theorem colorCheck_mulVec_siteWord (t : p.SiteRest w) (a : Fin p.dimension) :
    (embedOperator (Function.Embedding.subtype (· ∈ ({w} : Finset (Fin N))))
      (p.colorCheck hG w c) *ᵥ v) (p.siteWord w t a) =
        (p.vertexReject hG w c *ᵥ fun b ↦ v (p.siteWord w t b)) a := by
  let _ : DecidableEq (p.SiteRest w) := fun x y ↦ Classical.propDecidable (x = y)
  rw [embedOperator_eq_block, Matrix.submatrix_mulVec_equiv, Function.comp_apply,
    siteWord, Equiv.apply_symm_apply, blockDiagonal_action, colorCheck,
    Matrix.submatrix_mulVec_equiv]
  rfl

/-- The squared norm after an embedded color test splits exactly by spectator and
label, with no division by the mass of either sector. -/
theorem mass_colorCheck_eq_sum_vertexSlice :
    mass (embedOperator (Function.Embedding.subtype (· ∈ ({w} : Finset (Fin N))))
      (p.colorCheck hG w c) * Matrix.replicateCol Unit v) =
    ∑ t : p.SiteRest w, ∑ l : p.Labels w, mass (p.vertexSlice w
      (p.vertexReject hG w c * Matrix.replicateCol Unit (fun a ↦ v (p.siteWord w t a))) l) := by
  rw [← Matrix.replicateCol_mulVec, mass_replicateCol_unit, ← p.sum_siteWord w]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [sum_mass_vertexSlice, ← Matrix.replicateCol_mulVec, mass_replicateCol_unit]
  exact Finset.sum_congr rfl fun a _ ↦ congrArg (fun x : ℂ ↦ ‖x‖ ^ 2)
    (p.colorCheck_mulVec_siteWord hG w c v t a)

end SpectralSoundness.Physical.Plan

end
