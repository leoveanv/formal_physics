/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Packaging
import SpectralSoundness.Hamiltonian.EnergyBounds

/-!
# Transporting physical estimates through row numbering

The local proofs use unordered pairs and vertex rows. The repetition theorem uses
numbered occurrences in a projector ensemble. In both directions transport along
the same enumeration, including the complement of the deleted set. This changes
neither the state space nor the original prices.

* `amplify_zero_of_common_kernel` transfers an actual nonzero common kernel vector.
* `le_amplify_of_repair` specializes the reserve argument to a row-indexed repair
  bound. The repair input is explicit and must be proved for the given list.
-/

public section

namespace SpectralSoundness.Input

open Schedule Walk Hamiltonian
open scoped Matrix

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n) (j : ℕ)
  (P : ∀ r : Check H j, RowProjector (plan H j).dimension r)

/-- Energy paid by the full physical state at one named row. This is a rejection
probability on a unit vector, not an indicator of a nonzero rejection amplitude. -/
@[expose] noncomputable def checkCost {β : Type*} [Fintype β]
    (ψ : Matrix (Fin (activeSide H ^ 2) → Fin (plan H j).dimension) β ℂ) (r : Check H j) : ℝ :=
  mass ((embedProjector (rowInclusion r) (P r)).1 * ψ)

-- Transport a spectral comparison at abstract size before substituting the packet
-- dimensions. The two forms use the same normalized Hamiltonian.
private theorem repeated_energy {N q g M t : ℕ} [NeZero q] (A : ProjectorEnsemble N q 2 g M)
    (ht : 0 < t) :
    (repeatedOutput A ht).energy =
      groundEnergy (sampledHamiltonian (Repetition.repeatedEnsemble A ht)) := rfl

-- The qudit contains at least two basis symbols even if the padded square is mostly idle.
private theorem dim_ne_zero : NeZero (plan H j).dimension :=
  ⟨(lt_of_lt_of_le (by decide : 0 < 2) (plan_dimension_ge_two H j)).ne'⟩

/-- An unnormalized nonzero witness suffices for exact zero. The same vector must
lie in the kernel of every named physical row before aligned repetition. -/
theorem amplify_zero_of_common_kernel
    (v : (Fin (activeSide H ^ 2) → Fin (plan H j).dimension) → ℂ) (hv : v ≠ 0)
    (h : ∀ r, (embedProjector (rowInclusion r) (P r)).1 *ᵥ v = 0) :
    (amplify H j P).energy = 0 := by
  let _ := dim_ne_zero H j
  let _ : NeZero (activeSide H ^ 2) := ⟨(walkSites_pos H).ne'⟩
  rw [amplify, repeated_energy]
  refine Repetition.groundEnergy_repeatedEnsemble_eq_zero (package H j P) (copies_pos k Δ j) ?_
  let A := package H j P
  change groundEnergy (weightedProjectors
    (fun i ↦ embedProjector (A.layout.wires i) (A.term i)) A.weight) = 0
  refine (weightedProjectors_groundEnergy_zero_iff _ _ A.weight_nonneg).mpr ⟨v, hv, ?_⟩
  intro i _
  unfold A package
  rw [embedProjector_packetEnsemble]
  exact h _

/-- Apply reserve repetition using the exact scheduled number of copies. It is
enough to control every deletion of the named check set at or below the cutoff,
with a common state and the original prices on the complementary set. -/
theorem le_amplify_of_repair (hk : 2 ≤ k) (u : ℝ)
    (hrepair : ∀ (D : Finset (Check H j)) (β : Type) [Fintype β]
        (ψ : Matrix (Fin (activeSide H ^ 2) → Fin (plan H j).dimension) β ℂ),
        mass ψ = 1 → deletedWeight D ≤ 1 / (deletionDenominator k Δ : ℝ) →
      u ≤ (hardPrice k Δ : ℝ) * deletedWeight D / (↑(2 ^ j : ℕ) : ℝ) +
        (softPrice k Δ j : ℝ) *
          ∑ r ∈ Dᶜ, rowPrice (walkLaw H j) (Δ + 2) r * checkCost H j P ψ r) :
    (cap k Δ : ℝ) * min ((↑(2 ^ j : ℕ) : ℝ) * u) 1 ≤ (amplify H j P).energy := by
  let _ := dim_ne_zero H j
  let _ : NeZero (activeSide H ^ 2) := ⟨(walkSites_pos H).ne'⟩
  rw [amplify, repeated_energy]
  refine scheduled_bound_of_repair (j := j) (Δ := Δ) hk (package H j P) u ?_
  intro D β _ ψ hψ hD
  -- Use the same bijection for the deleted price and for the residual sum.
  unfold package at hD ⊢
  rw [sum_weight_eq_deletedWeight] at hD
  rw [sum_weight_eq_deletedWeight, surviving_rejection_packetEnsemble]
  exact hrepair _ β ψ hψ hD

end SpectralSoundness.Input

end
