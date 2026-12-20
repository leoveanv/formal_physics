/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
public import SpectralSoundness.Physical.Block
public import SpectralSoundness.Physical.Padding
import SpectralSoundness.Proofs.Deletion

/-!
# Deleting checks from one packet block

A deletion is a set of named physical occurrences. Its price includes vertex tests,
pair tests and loops. The residual energy uses the complementary set at the original
prices. It is not normalized by the weight of the survivors.

The endpoint calculation bounds the number of heavily damaged wires. In a light row
the wires have a common surviving site. Connected exchanges control the distance
to symmetric distinct packets on their components. Given the surviving label sets,
the affine seed rarely misses the threshold. On exposure at the common site the
test makes the same choices as the decoder, or rejects an illegal sector outright.
The cost of exposing them multiplies the soft price only.

* `packet_deletion` compares the original input with one normalized joint state and
  bounds the cost of that state by the two prices.
-/

public section

namespace SpectralSoundness

open Input Schedule Walk

/-- The same decoded state works for every input occurrence. The input denominator
counts scalar zeros. Both sums on the right refer to the original physical list. -/
theorem packet_deletion {Γ : LocalLiteralLanguage} {k Δ n j : ℕ}
    (H : InputHamiltonianSpec Γ k Δ n) (hk : 2 ≤ k) (hj : 0 < j)
    (hclear : hasScalarOne H = false) (ha : 0 < (nonemptyIndices H).length)
    (D : Finset (Check H j)) {β : Type} [Fintype β]
    (ψ : Matrix (Fin (activeSide H ^ 2) → Fin (plan H j).dimension) β ℂ) (hψ : mass ψ = 1)
    (hδ : deletedWeight D ≤ 1 / (deletionDenominator k Δ : ℝ)) :
    let φ := repairedState H hj D ψ
    let u := groundEnergy (inputHamiltonian H) / H.M
    let decoded := (∑ i, (plan H j).logicalCost i φ) / H.M
    let ε := ∑ r ∈ Dᶜ, rowPrice (walkLaw H j) (Δ + 2) r * packetCost H hj ψ r
    mass φ = 1 ∧ u ≤ decoded ∧
      decoded ≤ (hardPrice k Δ : ℝ) * deletedWeight D / (↑(2 ^ j : ℕ) : ℝ) +
        (softPrice k Δ j : ℝ) * ε :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpectralSoundness.Proofs.packet_deletion H hk hj hclear ha D ψ hψ hδ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpectralSoundness

end
-- FROZEN_ANCHOR_SUFFIX_END
