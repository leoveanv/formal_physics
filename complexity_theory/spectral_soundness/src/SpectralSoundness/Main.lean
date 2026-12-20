/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
public import SpectralSoundness.Generator.Interpret
public import SpectralSoundness.Amplification.Alphabet
import SpectralSoundness.Proofs.Main

/-!
# General spectral amplification

For fixed locality and overlap, choose the ceiling first. At each positive dyadic
exponent use a single clocked producer before choosing any instance, energy or witness.
The output is a compact description with a fixed interpretation at those parameters.
The producer emits the branch, counts, active addresses and ordered literal data.
The operator is exact. Producing this description and evaluating a check to numerical
precision are distinct costs.

The scalar tags give one zero or identity test. Otherwise compress active wires and
retain the original denominator. Pad to a square, add co-support edges and use the
lazy walk. Its gap follows by comparing the unit shears and translations to the four
forward moves controlled by the internal Fourier estimate. Averaging the first G powers
supplies field-sized integer packet counts, with equally many slots on every site.

Index copies by two field elements. Each wire has twice G minus one roles. A role
uses an affine packet label and the second field coordinate as payload address.
Any G evaluations recover the designated coefficient. This gives a common encoded
zero, not merely a separate zero for each color.

Vertex and pair checks each have weight one half in total. A pair is damaged if deleted
or incident to a vertex with a deleted check. Averaging over splits of a path bounds the
variance of the damage seen by each wire. Heavy wires cost the deletion price divided
by G. For a light row, first steps on the added edges give a common surviving site.

Project its components to distinct symmetric packets. Exchange paths bound the loss
by actual surviving rejection. After sorting, placement separates from the payload and
any reference. Pairwise independence bounds the missing roles of the common seed.
When the chosen packets meet locally, the first available roles agree even off the code.
This gives a single joint decoded state and a possibly large residual coefficient.

Finally repeat each occurrence across copies stored at the same sites. In the proof,
probe one block per color and leave a common reserve. Among a block and the reserve,
a sole failure is equally likely at every position after averaging placements.
The resulting deletion and residual charges total at most twice the repeated cost.
The prescribed probe count absorbs the residual coefficient. Excessive deletion alone
pays for the ceiling. At the designated exponent both branches of the minimum suffice
for doubling up to half that ceiling.

* `general_spectral_amplification` concerns the absolute ground energy over all output
  states. There is no assertion of a constant gap from inverse-polynomial inputs,
  iteration, arbitrary binary input weights or a positive completeness threshold.
-/

public section

namespace SpectralSoundness

open Generator Schedule

/-- One deterministic compact description with exact completeness and a capped
spectral lower bound. The fixed rational ceiling is independent of j. All output
properties refer to the same interpretation and the same two-site ensemble. -/
theorem general_spectral_amplification (k Δ : ℕ) (hk : 2 ≤ k) :
    0 < cap k Δ ∧ 0 < doublingExponent k Δ ∧
      2 ≤ (cap k Δ : ℝ) * (↑(2 ^ doublingExponent k Δ : ℕ) : ℝ) ∧
      ∀ (j : ℕ) (hj : 0 < j), ∃ A : PolyTime,
        ∀ (Γ : LocalLiteralLanguage) (n : ℕ), 3 ≤ n → ∀ H : InputHamiltonianSpec Γ k Δ n,
          ∃ (out : List Bool) (t : InputTables) (o : Output),
            (let x := encodeInput H
             runBitRam A.prog x (A.C * (x.length + 1) ^ A.d)) = some out ∧
            parseTables out = some t ∧ interpret Γ k Δ hj t = Part.some o ∧
            o.sites ≤ 4 * n ∧ o.degree ≤ overlap k Δ j ∧
            o.dim ≤ 2 ^ dataWidth k Δ j ∧ (∀ i, 0 < o.checks.weight i) ∧
            (let u := groundEnergy (inputHamiltonian H) / H.M
             let G := (↑(2 ^ j : ℕ) : ℝ)
             (u = 0 → o.energy = 0) ∧ (cap k Δ : ℝ) * min (G * u) 1 ≤ o.energy ∧
             (j = doublingExponent k Δ → ∀ b : ℚ, 0 < b → b ≤ cap k Δ / 2 →
               (b : ℝ) ≤ u → 2 * (b : ℝ) ≤ o.energy)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpectralSoundness.Proofs.general_spectral_amplification k Δ hk
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpectralSoundness

end
-- FROZEN_ANCHOR_SUFFIX_END
