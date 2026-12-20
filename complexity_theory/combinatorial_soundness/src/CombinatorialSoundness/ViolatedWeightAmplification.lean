/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
public import CombinatorialSoundness.Hamiltonian.InputMinimumViolatedWeight
public import CombinatorialSoundness.SwapSampler.Generator.Runtime
public import CombinatorialSoundness.SwapSampler.Guarantees
import CombinatorialSoundness.SwapSampler.ViolationGuarantees

/-!
# Amplification of minimum violated weight

The swap sampler uses the same generator, decoder and constants as for input energy.
Its witness bounds the number of rejected occurrences before any energy estimate.
-/

public section

namespace CombinatorialSoundness

open SwapSampler

/-- The clocked swap sampler amplifies the minimum input violated weight, with the
same resources and exact completeness on its canonical decoded output. -/
theorem violated_weight_amplification {Γ : LocalLiteralLanguage} {k din n : ℕ}
    (H : InputHamiltonianSpec Γ k din n) (hn : 3 ≤ n) :
    let A := swapGeneratorPolyTime k
    let x := encodeInput H
    let s := targetSpec k n H
    ∃ (out : List Bool) (o : DecodedHamiltonian),
      runBitRam A.prog x (A.C * (x.length + 1) ^ A.d) = some out ∧
      parseHamiltonianSpec out = some s ∧
      decodeSwapSampler Γ s = some o ∧
      SatisfiesSwapResources k din n o ∧
      (groundEnergy (inputHamiltonian H) = 0 →
        (letI : NeZero o.dim := ⟨by have := o.checks.dim_ge_two; omega⟩
         groundEnergy (sampledHamiltonian o.checks) = 0)) ∧
      HasCombinatorialEnergy o.checks
        (min (inputMinimumViolatedWeight H * swapGain k din *
          Real.log (n : ℝ) ^ swapGainPower) swapCap) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact CombinatorialSoundness.SwapSampler.violated_weight_amplification H hn
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CombinatorialSoundness

end
-- FROZEN_ANCHOR_SUFFIX_END
