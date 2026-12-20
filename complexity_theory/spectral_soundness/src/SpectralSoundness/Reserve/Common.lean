/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
public import SpectralSoundness.State.Mass
public import SpectralSoundness.Reserve.Outcome
import SpectralSoundness.Proofs.Reserve.Common

/-!
# One reserve for the entire surviving list

The input need not factor across copies. A fixed color probes only its assigned registers,
leaving one register for the residual cost of every surviving row. The experiment is used
in the proof, not in the output Hamiltonian.

Average over placements. Deleting a row costs at most its full repeated rejection.
If the row survives but rejects on the reserve, only the reserve failed among its s probes
and the reserve. These s plus one alternatives are disjoint and equiprobable. Summing the
two charges leaves a positive-mass outcome with total cost at most twice the original cost.

* `common_reserve` gives one placement, one deleted set and one joint branch.
-/

public section

namespace SpectralSoundness.Reserve

/-- One probe outcome simultaneously controls the deleted weight and s times the original
weighted rejection of the survivors on the same reserve. Multiplication by the branch
mass avoids conditioning at a zero-probability outcome. -/
theorem common_reserve {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    {m χ s t : ℕ} (P : Fin m → Matrix α α ℂ) (w : Fin m → ℝ)
    (hherm : ∀ i, (P i).IsHermitian) (hproj : ∀ i, P i * P i = P i)
    (hw : ∀ i, 0 ≤ w i) (color : Fin m → Fin χ)
    (hc : ∀ i j, color i = color j → Commute (P i) (P j))
    (hs : 1 ≤ s) (ht : 1 + χ * s ≤ t)
    (ψ : Matrix (Fin t → α) β ℂ) (hψ : mass ψ = 1) :
    ∃ (place : Option (Fin χ × Fin s) ↪ Fin t) (D : Finset (Fin m)),
      let y := outcome P color place D * ψ
      0 < mass y ∧
        (∑ i ∈ D, w i) * mass y +
          (s : ℝ) * (∑ i ∈ Dᶜ, w i * mass (rejection (P i) {place none} * y)) ≤
        2 * (∑ i, w i * mass (rejection (P i) (Finset.univ : Finset (Fin t)) * ψ)) * mass y :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpectralSoundness.Proofs.common_reserve P w hherm hproj hw color hc hs ht ψ hψ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpectralSoundness.Reserve

end
-- FROZEN_ANCHOR_SUFFIX_END
