/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Exposure
public import SpectralSoundness.Physical.Loss

/-!
# The exposure target for a light row

Choose the common vertex once for each row and deletion. Every observed wire has
a slot there. Use its first offset at every selected role. Neither the seed nor
the physical state enters this choice, so all projected comparisons concern the
same surviving color check.

* `targets` supplies the slot witnesses.
* `vertex_cost` is the cost of the named color projector at that vertex.
* `projected_cost_le` compares that check before and after the component projection.
-/

public section

namespace SpectralSoundness.Input

open Schedule Physical Walk

variable {Γ : LocalLiteralLanguage} {k Δ n j : ℕ} (H : InputHamiltonianSpec Γ k Δ n)
  (D : Finset (Check H j)) (hk : 2 ≤ k) (hj : 0 < j) (i : LightRow H D)

/-- Every observed port has a slot at the chosen site. The chosen offset zero exists
because the walk assigns positive mass there. -/
@[expose] noncomputable def targets :
    (plan H j).Targets (walkComponent H D) i.val := by
  intro a
  let x := ((plan H j).row i.val).ports a
  have hx : x ∈ retainedWires H i.val := (mem_retainedWires_iff H j i.val x).mpr ⟨a, rfl⟩
  let s := slotAt H D (commonSite_mem H D hk hj i hx)
  exact ⟨s.val, (Physical.Plan.mem_componentSlots ..).mpr s.property⟩

/-- All these slots have one common site, also for a single-port row. -/
theorem targets_site (a : Fin ((plan H j).row i.val).arity) :
    ((targets H D hk hj i a).val).1 = commonSite H D hk hj i := rfl

variable {E : Type} [Fintype E]
  (ψ : Matrix (Fin (activeSide H ^ 2) → Fin (plan H j).dimension) E ℂ)

open Classical in
/-- The selected check is exactly the embedded color projector on the site basis.
Its weight is charged later in the incidence sum. -/
theorem vertex_cost :
    packetCost H hj ψ (vertexRow H D hk hj i) =
      let w := commonSite H D hk hj i
      mass (embedOperator (Function.Embedding.subtype (· ∈ ({w} : Finset _)))
        ((plan H j).colorCheck (gain_ge_two hj) w ((plan H j).color i.val)) * ψ) := by
  rw [packetCost_eq, vertexRow, Plan.globalCheck_succ]

/-- Every named cost is a squared mass, including for a subnormalized branch. -/
theorem packetCost_nonneg (r : Check H j) : 0 ≤ packetCost H hj ψ r :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

-- The two vectors can be compared without commuting the test past the projector.
private theorem tested_mass_le {A : Type} [Fintype A] {R : Matrix A A ℂ}
    (hR : IsOrthogonalProjector R) (u v : Matrix A E ℂ) :
    mass (R * v) ≤ 2 * (mass (R * u) + mass (u - v)) := by
  have h := State.mass_project_le ((State.isOrthogonalProjector_iff_isStarProjection R).mp hR)
    (u - v)
  have he : R * u - R * (u - v) = R * v := by rw [Matrix.mul_sub, sub_sub_cancel]
  exact (he ▸ State.mass_sub_le (R * u) (R * (u - v))).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right h _) (by norm_num))

open Classical in
/-- The test need not preserve the symmetric subspace. Pay its original cost and
the lost mass instead of substituting a conditional probability. -/
theorem projected_cost_le :
    packetCost H hj ((plan H j).projectSites (walkComponent H D) i.val ψ)
        (vertexRow H D hk hj i) ≤
      2 * (packetCost H hj ψ (vertexRow H D hk hj i) +
        (plan H j).loss (walkComponent H D) i.val ψ) := by
  let r := vertexRow H D hk hj i
  exact tested_mass_le (embedProjector (rowInclusion r) (packetCheck H hj r)).2 ψ _

end SpectralSoundness.Input

end
