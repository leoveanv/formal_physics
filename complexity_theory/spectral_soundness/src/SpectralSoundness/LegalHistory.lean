/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
public import SpectralSoundness.State.Projection
public import SpectralSoundness.Hamiltonian.QuditOperator
public import SpectralSoundness.Hamiltonian.IsOrthogonalProjector
import SpectralSoundness.Proofs.LegalHistory

/-!
# A lower bound on every legal history

Undo the cumulative work computation at each legal time. A different idle
time may test each initialized wire. To avoid a factor equal to the number
of wires, assign each bad basis word to just its first erroneous wire.
The estimate is homogeneous, so it remains valid on a subnormalized branch.

This is the legal-sector estimate, not the construction of the physical
clock or a hardness reduction.
-/

public section

namespace SpectralSoundness

open scoped Matrix

/-- Every legal history pays the inverse-square penalty if the transported
output projector rejects every correctly initialized vector with probability
at least one half. The initialization map and the test times are injective. -/
theorem legal_history_bound {D ℓ T : ℕ} (a : Fin ℓ ↪ Fin D)
    (τ : Fin ℓ ↪ Fin (T + 1)) (Q : QuditOperator 2 (Fin D)) (proj : IsOrthogonalProjector Q)
    (no : ∀ y : (Fin D → Fin 2) → ℂ, (∀ z, (∃ i, z (a i) = 1) → y z = 0) →
      (∑ z, ‖y z‖ ^ 2) ≤ 2 * ∑ z, ‖(Q *ᵥ y) z‖ ^ 2)
    (x : Fin (T + 1) → (Fin D → Fin 2) → ℂ) :
    let E := (∑ j : Fin T, ∑ z, ‖x j.succ z - x j.castSucc z‖ ^ 2) / 2 +
      (∑ i : Fin ℓ, ∑ z, if z (a i) = 1 then ‖x (τ i) z‖ ^ 2 else 0) +
      ∑ z, ‖(Q *ᵥ x (Fin.last T)) z‖ ^ 2
    (∑ j, ∑ z, ‖x j z‖ ^ 2) ≤ 36 * ((T : ℝ) + 1) ^ 2 * E :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpectralSoundness.Proofs.legal_history_bound a τ Q proj no x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpectralSoundness

end
-- FROZEN_ANCHOR_SUFFIX_END
