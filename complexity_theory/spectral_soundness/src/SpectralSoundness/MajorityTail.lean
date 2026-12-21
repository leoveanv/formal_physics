/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
public import SpectralSoundness.State.Tensor
public import SpectralSoundness.State.Projection
import SpectralSoundness.Proofs.MajorityTail

/-!
# The wrong-majority effect on arbitrary witness registers

Take the sum of tensor effects for all strings containing a strict
majority of wrong bits. Its operator upper bound applies to entangled
witnesses. The error is a rational power of two, suitable for choosing
a repetition count by integer comparisons.

This is an effect calculation. It does not construct a reversible circuit
for computing the majority.
-/

public section

namespace SpectralSoundness

open scoped Matrix ComplexOrder

/-- For a one-copy wrong effect between zero and one third of the identity,
the strict wrong-majority effect is bounded above on the entire tensor product. -/
theorem majority_wrong_bound {ι : Type} [Finite ι] [DecidableEq ι] (m : ℕ)
    (P : Matrix ι ι ℂ) (pos : P.PosSemidef)
    (small : ((1 / 3 : ℝ) • (1 : Matrix ι ι ℂ) - P).PosSemidef) :
    let wrong := ∑ z : Fin m → Bool,
      if m < 2 * ∑ i, (z i).toNat then
        State.wireTensor (A := fun _ : Fin m ↦ ι) (B := fun _ ↦ ι)
          (fun i ↦ if z i then P else 1 - P)
      else 0
    ((1 / (2 : ℝ) ^ (m / 18)) • (1 : Matrix (Fin m → ι) (Fin m → ι) ℂ) -
      wrong).PosSemidef :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpectralSoundness.Proofs.majority_wrong_bound m P pos small
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpectralSoundness

end
-- FROZEN_ANCHOR_SUFFIX_END
