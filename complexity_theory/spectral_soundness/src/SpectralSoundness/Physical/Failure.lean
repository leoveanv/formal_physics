/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.DecodeCost
public import SpectralSoundness.Physical.Exposure
import SpectralSoundness.Physical.Success
import SpectralSoundness.State.Simultaneous

/-!
# Charging a failed row projection exactly once

Apply the logical pass test to the joint decoded state. Its mass includes the pass
contribution from the all-success columns on the row. The total mass of those columns
is the mass after the row projection; the difference is exactly the discarded mass.
Subtracting pass from total therefore charges at most that difference for all failures
combined. No estimate on interference or normalization of either branch is needed.

* `decodedRowCost_le` separates the row loss from the projected readout cost, at a fixed
  seed and with an arbitrary finite reference.
-/

public section

namespace SpectralSoundness.Physical.Plan

open State

-- The two complementary local tests sum to the identity even on the idle wires.
private theorem embedOperator_one_sub {q : ℕ} {K L : Type} [Fintype K] [Fintype L]
    (place : K ↪ L) (R : QuditOperator q K) :
    embedOperator place (1 - R) = 1 - embedOperator place R := by
  let _ : DecidableEq ({x // x ∉ Set.range place} → Fin q) :=
    fun x y ↦ Classical.propDecidable (x = y)
  have h : embedOperator place ((1 - R) + R) = 1 := by
    rw [sub_add_cancel, embedOperator, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  rw [embedOperator, Matrix.add_kronecker, Matrix.submatrix_add, Pi.add_apply, Pi.add_apply] at h
  exact eq_sub_of_add_eq h

-- Extra pass mass can only reduce the price paid for the omitted columns.
private theorem mass_reject_le_of_pass_le {A X Y : Type} [Fintype A] [DecidableEq A]
    [Fintype X] [Fintype Y] {R : Matrix A A ℂ} (hR : IsStarProjection R)
    (ψ : Matrix A X ℂ) (φ : Matrix A Y ℂ) {loss : ℝ} (hm : mass ψ = loss + mass φ)
    (hp : mass ((1 - R) * φ) ≤ mass ((1 - R) * ψ)) :
    mass (R * ψ) ≤ loss + mass (R * φ) := by
  apply (add_le_add_iff_right (mass ((1 - R) * φ))).mp
  refine (add_le_add le_rfl hp).trans ?_
  rw [mass_mul_add_mass_one_sub_mul hR, hm, add_assoc, mass_mul_add_mass_one_sub_mul hR]

variable {N G B g : ℕ} {F I E : Type} (p : Plan N G B g F I)
    [Field F] [Fintype F] [DecidableEq F] [Fintype E] (hG : 2 ≤ G)
    (heavy : Finset (Fin N)) (keep : Fin N → Finset (Fin N)) (i : I) (seed : F × F)

/-- On a light row, every failure of a measured component is covered by the single
row loss. All remaining rejection is tested on the unnormalized successful readout. -/
theorem decodedRowCost_le (ψ : Matrix (Fin N → Fin p.dimension) E ℂ)
    (hl : ∀ a, (p.row i).ports a ∉ heavy) :
    p.decodedRowCost hG heavy keep i seed (p.regroupState ψ) ≤
      p.loss keep i ψ + p.successCost keep i hG seed (p.project keep i (p.regroupState ψ)) := by
  rw [← mass_embedOperator_decode, successCost, logicalCost]
  have hR := (isOrthogonalProjector_iff_isStarProjection _).mp (p.logicalProjector i).property
  refine mass_reject_le_of_pass_le hR (p.decode hG heavy keep seed (p.regroupState ψ))
    (p.readSuccess keep hG seed (p.project keep i (p.regroupState ψ))) ?_ ?_
  · -- Isometries preserve the two input masses, including on zero-weight branches.
    rw [mass_decode, mass_readSuccess, loss_eq, project, add_comm,
      mass_mul_add_mass_one_sub_mul (p.rowPass_projector keep i)]
  · have hp := p.mass_embedOperator_readSuccess_project_le hG heavy keep i seed
      (p.regroupState ψ) hl (1 - (p.row i).reject.val)
    rw [embedOperator_one_sub] at hp
    exact hp

end SpectralSoundness.Physical.Plan

end
