/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
public import CombinatorialSoundness.Complexity.BitRAM.PolyTime
public import CombinatorialSoundness.Hamiltonian.GroundEnergy
public import CombinatorialSoundness.Hamiltonian.HasCombinatorialEnergy
public import CombinatorialSoundness.Hamiltonian.InputHamiltonian
public import CombinatorialSoundness.Hamiltonian.SampledHamiltonian
public import CombinatorialSoundness.Reduction.DecodedHamiltonian
public import CombinatorialSoundness.Reduction.EncodeInput
public import CombinatorialSoundness.Reduction.HamiltonianSpec
public import CombinatorialSoundness.Reduction.ParseHamiltonianSpec
public import CombinatorialSoundness.SwapSampler.Decode
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CombinatorialSoundness.SwapSampler.Guarantees

/-!
# Unconditional combinatorial gap amplification via the swap sampler

This module states and exports the primary public theorem of the `CombinatorialSoundness` library:
`combinatorialSoundness`. It formalizes a direct, unconditional combinatorial gap
amplification reduction for local Hamiltonians using only Lean's standard foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`) and zero external unproved premises.

## Standalone mathematical result

Fix an input locality bound `k`, an input interaction-degree bound `din`, and a polynomial-time
recognizable local literal language `Γ : LocalLiteralLanguage`. Then there exist explicit constants
`siteFactor`, `degreeBound`, `dimScale`, `gain`, `gainPower`, `cap` (with `0 < dimScale`,
`0 < gain`, `0 < gainPower`, `0 < cap ≤ 1`) and a **single uniform polynomial-time bit-RAM
machine** `A : PolyTime` — independent of the input energy density `u`, qubit count `n`, and input
instance `H` — such that on every `n`-qubit (`n ≥ 3`) input Hamiltonian `H` encoded as
`x = encodeInput H`:

1. **Uniform polynomial-time generation**: `runBitRam A.prog x (A.C * (x.length + 1) ^ A.d)`
   halts with a compact bit stream `out` that parses (`parseHamiltonianSpec out = some s`) and
   decodes (`decodeSwapSampler Γ s = some o`) into a normalized 2-local `DecodedHamiltonian`.
2. **Concrete resource bounds**: `o.sites ≤ siteFactor * n` (linear site count),
   `o.degree ≤ degreeBound` (universal constant interaction degree), and
   `Real.log o.dim ≤ dimScale * L ^ 2` where `L = max 1 (Real.log n)` (quasipolynomial local
   dimension, independent of `u`).
3. **Exact completeness**: if `groundEnergy (inputHamiltonian H) = 0`, then
   `groundEnergy (sampledHamiltonian o.checks) = 0` identically, even when the input terms do not
   commute and the ground state is arbitrarily entangled.
4. **Unconditional combinatorial soundness**: if `groundEnergy (inputHamiltonian H) / H.M = u > 0`,
   then every unit output state violates checks of `o.checks` of total weight at least
   `ε = min (u * gain * L ^ gainPower) cap`.

### Scope, non-claims, and attribution

- **No spectral soundness claim**: `HasCombinatorialEnergy o.checks ε` certifies the combinatorial
  violated-check weight lower bound, not a lower bound of the same size on the minimum
  eigenvalue of `sampledHamiltonian o.checks`.
- **No extra structural assumptions**: the proof requires neither commuting input projectors, nor
  a finite literal alphabet, nor the existence of good quantum locally testable codes (`NiceQLTC`).
- **Prior literature attribution**: Mitali Bafna, Quynh T. Nguyen, and Tina Zhang (*Gap
  Amplification for Local Hamiltonians with Combinatorial Soundness*) formulated the quantitative
  combinatorial gap-amplification target guarantee; the swap-sampler construction formalized in this
  library is an independent, self-contained proof route and does not follow their fault-tolerant
  circuit / parent-Hamiltonian protocol. See `BNZBridge` for the thin corollary
  deriving all four branches of their quantitative guarantee directly from
  `CombinatorialSoundness.combinatorialSoundness`.

## End-to-end walkthrough of the proof architecture

Every component of the argument is proved internally and cleanly separated into topical modules:

1. **Input preprocessing (`SwapSampler.Preprocessing`)**: a scalar identity forces energy at
   least `1` (`scalarOne_le_input`). Otherwise we drop scalar zeros and idle wires without
   changing the ground energy (`groundEnergy_active_eq`). We keep `J` positive-arity terms
   in input order on the `a` active wires in sorted order. The denominator of the input
   density is still the original count `H.M`.
2. **Uniform walk schedule (`SwapSampler.Schedule`)**: choose the walk length
   `p = swapP n = max 1 ((n + 2).size.log2 / 16)` from `n` alone. Write `X = logScale n` for
   the clamped logarithm called `L` in the theorem. In the host, `L = swapL n = 16^p ≤ 16 * X`
   counts lanes and `d = swapD n = 4p + 1 ≤ 17 * X` counts bits per symbol. The gain satisfies
   `swapGainConst * X ^ swapGainPower ≤ (32 / 31) ^ (2 * p)` (`swap_gain_lower`).
3. **Degenerate and small-grid fallbacks (`SwapSampler.Fallback`)**: handles scalar-identity
   (`mode = 3`, energy `1`), scalar-zero (`mode = 2`, energy `0`), and small active grids
   `⌈√a⌉² ≤ 4 * max 2 (k * swapL n)` (`mode = 1`, packing all `a` active qubits with a
   `⌈log₂ J⌉`-bit selector into one site with two weight-`1 / 2` checks achieving exact
   completeness and `1 / 2` combinatorial soundness).
4. **Explicit affine-square expander (`Expanders.AffineSquare.Bound`,
   `Expanders.AffineSquare.Fourier`)**: on `ZMod m × ZMod m` for `m ≥ 1`, let `A` average the
   eight affine moves. The 2D Fourier proof (`hlwAffineExpander`) bounds the mean-zero Rayleigh
   quotient above by `15 / 16`. This is a one-sided gap of at least `1 / 16`; the norm bound
   for sampling concerns the lazy walk.
5. **Walk, sampling, and component geometry (`SwapSampler.Host.Walk`, `Host.Sampling`,
   `Host.Component`)**: on the padded source grid (`N = side²`), each step chooses among eight
   moves and eight stays, giving `(I + A) / 2`. If missing addresses have density `δ ≤ 1 / 8`,
   at most a `64 * (31 / 32) ^ (2 * p) * δ` fraction of sources lose more than `L / 4` lanes
   (`sampler_variance_bound_le`). On the separate `t × t` host grid (`V = t²`), deleting the
   endpoints of violated checks leaves a giant intact component when the violation fraction
   is small (`giant_component_removal`). Its size controls the missing-address density on the
   source grid (`slot_deficit`).
6. **Reversible binary-field share code (`SwapSampler.ShareCode.BinaryField`,
   `ShareCode.Interpolation`, `ShareCode.ReversibleCircuit`, `ShareCode.ErasureReadout`)**:
   `leastModulus d` fixes a representation of `GF(2^d)`. For each basis bit, superpose the
   encodings by `L` evaluations of a polynomial of degree at most `(L - 1) / 2`, with that bit
   as constant term and all choices of higher coefficients. A reversible CNOT/swap circuit
   `decodeLanesPerm` recovers the logical bit from any `L - L / 4` retained shares. The other
   decoder outputs and the omitted shares then depend only on a common environment coordinate
   (`decodeLanesPerm_decouples`).
7. **Host specification and 12 uniform checks per site (`SwapSampler.Host.Specification`,
   `Host.Checks`)**: packs `b = max 2 (k * swapL n)` payload+address slots, a `⌈log₂ J⌉`-bit
   selector, and `k * L` erasure-mask bits per host site, with exactly `12` equal-weight
   (`1 / (12 * V)`) checks per site: cyclic slot rotation (tag `0`), eight arc checks (tags
   `1..8`, swapping slot `0` at distinct endpoints and using zero on loops), local address
   validity (tag `9`), selector readiness (tag `10`), and erasure readout (tag `11`).
8. **Exact YES completeness (`SwapSampler.Host.Completeness`)**: lifts any active zero-energy
   state `φ` to the permutation-, selector-, and share-code-symmetric global wavefunction
   `hostWave C φ`, proving annihilation by tags `0..10` (`hostWave_nonReadout`) and, via
   environment-preserving codeword refitting (`decoded_recode`), exact annihilation by tag `11`
   (`hostWave_readout`, `host_yes_completeness`).
9. **Symmetry, witness recovery, and NO soundness (`SwapSampler.Host.Symmetry`,
   `Host.WitnessRecovery`, `Host.Soundness`)**: any unit host state `ψ` with uniform check
   violation `ε < 1 / 25344` passes all 12 checks at each site of a giant intact component `C`.
   Rotations and swaps generate all permutations of its slots (`intact_component_symmetry`).
   Fix `x` with `ψ x ≠ 0` and choose lanes for each accessible qubit before picking a term.
   For each accessible term, move its chosen slots to one site. All such tests then constrain
   the same nonzero logical witness `φ` (`common_witness_extraction`). If `I` is the set of
   inaccessible sources, the remaining terms give `u * H.M ≤ (din + 1) * |I|`. The variance
   bound and uniform check weights turn this into `host_no_soundness`.
10. **Quantitative resources, target assembly, and bit-RAM generator (`SwapSampler.Resources`,
    `SwapSampler.Construction`, `SwapSampler.Generator.*`, `SwapSampler.Guarantees`)**: certifies
    `SatisfiesSwapResources` across all regimes, compiles the two-pass input scan, schedule/field
    search, and 7-block host table emitter into a single clocked `PolyTime` machine
    `swapGeneratorPolyTime k`, proves bit-exact roundtrip parsing (`swapGeneratorPolyTime_parses`),
    and assembles the final theorem in `SwapSampler.Guarantees`.

## Concrete quantitative constants proved

- Site count blowup: `siteFactor = 10` (`o.sites ≤ 10 * n`).
- Interaction degree bound: `degreeBound = 38` (`o.degree ≤ 38`).
- Quadratic log-dimension scale: `dimScale = 5000 * (k + 2) + din + 5`.
- Soundness cap: `cap = 1 / 25344` (constant, via uniform `1 / (12 * V)` check weights).
- Polylogarithmic gain exponent: `gainPower = Real.log (32 / 31) / (8 * Real.log 2)`.
- Gain prefactor: `gain = (31 / 32) ^ 2 / (811008 * max 1 k * (din + 1))`.

## Main declaration

- `combinatorialSoundness`: unconditional combinatorial gap-amplification theorem
  for local Hamiltonians.
-/

public section

namespace CombinatorialSoundness

/-- Unconditional combinatorial gap amplification for local Hamiltonians via the swap sampler:
for fixed locality `k`, degree `din`, and local literal language `Γ`, one uniform polynomial-time
bit-RAM machine `A` transforms any encoded `n`-qubit (`n ≥ 3`) input Hamiltonian `H` into a
compact specification of checks on at most two sites each, with linear site count, bounded overlap
and `Real.log o.dim ≤ dimScale * L ^ 2` for `L = max 1 (log n)`. Zero input energy gives zero
output energy. For positive input ground energy per term `u`, every unit output state violates
checks of weight at least `min (u * gain * L ^ gainPower) cap`. -/
theorem combinatorialSoundness (k din : Nat) (Γ : LocalLiteralLanguage) :
    ∃ (siteFactor degreeBound : Nat) (dimScale gain gainPower cap : ℝ) (A : PolyTime),
      0 < dimScale ∧ 0 < gain ∧ 0 < gainPower ∧ 0 < cap ∧ cap ≤ 1 ∧
      ∀ u : ℝ, 0 < u → ∀ n : ℕ, 3 ≤ n → ∀ H : InputHamiltonianSpec Γ k din n,
        ∃ (out : List Bool) (s : HamiltonianSpec) (o : DecodedHamiltonian),
          (let x := encodeInput H
           runBitRam A.prog x (A.C * (x.length + 1) ^ A.d)) = some out ∧
          parseHamiltonianSpec out = some s ∧
          decodeSwapSampler Γ s = some o ∧
          (let L := max 1 (Real.log (n : ℝ))
           let ε := min (u * gain * L ^ gainPower) cap
           let Ein := groundEnergy (inputHamiltonian H)
           letI : NeZero o.dim := ⟨by have h := o.checks.dim_ge_two; omega⟩
           let Eout := groundEnergy (sampledHamiltonian o.checks)
           o.sites ≤ siteFactor * n ∧
           o.degree ≤ degreeBound ∧
           Real.log (o.dim : ℝ) ≤ dimScale * L ^ 2 ∧
           (Ein = 0 → Eout = 0) ∧
           (Ein / (H.M : ℝ) = u → HasCombinatorialEnergy o.checks ε)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact CombinatorialSoundness.SwapSampler.combinatorialSoundness k din Γ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CombinatorialSoundness

end
-- FROZEN_ANCHOR_SUFFIX_END
