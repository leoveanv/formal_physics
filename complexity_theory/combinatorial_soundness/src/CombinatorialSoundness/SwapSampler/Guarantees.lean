/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Reduction.EncodeInput
public import CombinatorialSoundness.Reduction.HamiltonianSpec
public import CombinatorialSoundness.Reduction.DecodedHamiltonian
public import CombinatorialSoundness.Reduction.ParseHamiltonianSpec
public import CombinatorialSoundness.Hamiltonian.InputHamiltonian
public import CombinatorialSoundness.Hamiltonian.GroundEnergy
public import CombinatorialSoundness.Hamiltonian.SampledHamiltonian
public import CombinatorialSoundness.Hamiltonian.HasCombinatorialEnergy
public import CombinatorialSoundness.SwapSampler.Decode
public import CombinatorialSoundness.SwapSampler.Construction
public import CombinatorialSoundness.SwapSampler.Resources
public import CombinatorialSoundness.Complexity.BitRAM.PolyTime
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CombinatorialSoundness.Hamiltonian.EnergyBounds
import CombinatorialSoundness.SwapSampler.Host.Completeness
import CombinatorialSoundness.SwapSampler.Host.Soundness
import CombinatorialSoundness.SwapSampler.Generator.Correctness

/-!
# End-to-end mathematical guarantees of the swap-sampler reduction

This module combines the four output regimes of `targetSpec` with the clocked polynomial-time
bit-RAM generator `swapGeneratorPolyTime` to establish the unified swap-sampler combinatorial
gap-amplification theorem (`combinatorialSoundness`).

## Role in the argument

All preceding modules in `SwapSampler` certify individual pieces of the reduction:

- `SwapSampler.Fallback` certifies decoding, completeness, and combinatorial soundness for the
  scalar-zero (`mode = 2`), scalar-identity (`mode = 3`), and small one-site (`mode = 1`)
  regimes.
- `SwapSampler.Host.Specification`, `Host.Completeness`, and `Host.Soundness` certify decoding,
  exact completeness, and unconditional combinatorial soundness for the full swap-sampler host
  (`mode = 0`).
- `SwapSampler.Resources` certifies at most `10 * n` sites, degree at most `38`, and
  `Real.log o.dim ≤ resourceScale k din * (logScale n) ^ 2` across all regimes. The last
  bound controls the logarithm of the local dimension, not the dimension itself.
- `SwapSampler.Generator.Correctness` proves that one uniform clocked bit-RAM machine
  `swapGeneratorPolyTime k` emits a compact wire stream that `parseHamiltonianSpec` recovers
  verbatim as `targetSpec k n H`.

This module merges those pieces first at the specification level (`target_guarantees`) and then
at the bit-RAM reduction level (`combinatorialSoundness`), which
`CombinatorialSoundness.Main` re-exports as the primary public theorem of the library.

## Main declarations

- `target_guarantees`: unified decoding, resource, completeness, and combinatorial soundness
  certification for `targetSpec k n H` across all four regimes.
- `combinatorialSoundness`: top-level swap-sampler theorem witnessing uniform polynomial-time
  generation, exact completeness, constant-cap polylogarithmic combinatorial gap amplification,
  linear site count, constant degree, and quasipolynomial local dimension.
-/

public section

namespace CombinatorialSoundness.SwapSampler

open Hamiltonian Complexity

/-- Unified semantic guarantees for the canonical target specification `targetSpec k n H`: for
every input Hamiltonian `H` on `n ≥ 3` qubits and positive target energy density `u > 0`,
`decodeSwapSampler Γ (targetSpec k n H)` succeeds with a 2-local `DecodedHamiltonian` satisfying
`SatisfiesSwapResources k din n o`, exact completeness (`groundEnergy (sampledHamiltonian
o.checks) = 0`), and combinatorial energy at least
`min (u * swapGain k din * (max 1 (Real.log n)) ^ swapGainPower) swapCap`. -/
theorem target_guarantees {Γ : LocalLiteralLanguage} {k din n : ℕ}
    (H : InputHamiltonianSpec Γ k din n) (hn : 3 ≤ n) {u : ℝ} (hu : 0 < u) :
    let L := max 1 (Real.log (n : ℝ))
    ∃ o, decodeSwapSampler Γ (targetSpec k n H) = some o ∧
      SatisfiesSwapResources k din n o ∧
      (groundEnergy (inputHamiltonian H) = 0 →
        (letI := output_dim_ne_zero o; groundEnergy (sampledHamiltonian o.checks) = 0)) ∧
      (groundEnergy (inputHamiltonian H) / (H.M : ℝ) = u →
        HasCombinatorialEnergy o.checks
          (min (u * swapGain k din * L ^ swapGainPower) swapCap)) := by
  intro L
  rw [targetSpec]
  -- Regime 1: a zero-arity scalar-identity check forces input ground energy ≥ 1.
  by_cases hS : hasScalarOne H = true
  · rw [ite_eq_left hS]
    refine ⟨_, decodeSwapSampler_scalar Γ true, scalar_satisfies_resources Γ k din n hn true,
      ?_, ?_⟩
    · intro he
      have h := scalarOne_le_input H hS
      rw [he] at h
      exact False.elim (not_le_of_gt zero_lt_one h)
    · exact fun _ ↦ combinatorialEnergy_mono ((min_le_right ..).trans swapCap_le_one)
        (scalar_certain Γ)
  rw [ite_eq_right hS]
  have hscalar : hasScalarOne H = false := Bool.eq_false_iff.mpr hS
  -- Regime 2: no scalar-one check and no nonempty terms means `inputHamiltonian H = 0`.
  by_cases hJ : (nonemptyIndices H).length = 0
  · rw [ite_eq_left hJ]
    refine ⟨_, decodeSwapSampler_scalar Γ false, scalar_satisfies_resources Γ k din n hn false,
      fun _ ↦ scalar_zero Γ, ?_⟩
    intro he
    rw [groundEnergy_empty H hscalar hJ, zero_div] at he
    exact False.elim (hu.ne' he.symm)
  rw [ite_eq_right hJ]
  have hj := Nat.pos_of_ne_zero hJ
  -- Regime 3: small active grid fits inside one site with exact completeness and `1 / 2` soundness.
  by_cases hN : ceilRoot (activeWires H).length ^ 2 ≤ 4 * max 2 (k * swapL n)
  · rw [ite_eq_left hN]
    obtain ⟨o, ho, hs, hg, hd, he, hno⟩ := small_fallback H hscalar hj hN
    refine ⟨o, ho, small_satisfies_resources H hn hN o hs hg hd, he.mpr, ?_⟩
    intro hden
    have hM : 0 < (H.M : ℝ) := by exact_mod_cast H.M_pos
    have hpos := (div_pos_iff_of_pos_right hM).mp (hden.symm ▸ hu)
    exact combinatorialEnergy_mono ((min_le_right ..).trans swapCap_le_half) (hno hpos)
  -- Regime 4: full swap-sampler host on the degree-8 affine-square expander grid.
  rw [ite_eq_right hN]
  have hlarge := lt_of_not_ge hN
  obtain ⟨o, ho, rfl⟩ := decodeSwapSampler_host H hj hlarge
  exact ⟨_, ho, host_satisfies_resources H hn hj hlarge,
    host_yes_completeness H hscalar hj hlarge _ ho,
    host_no_soundness H hn hscalar hj hlarge _ ho hu⟩

/-- Unconditional combinatorial gap amplification for local Hamiltonians via the clocked
swap-sampler reduction: for fixed input locality `k`, interaction degree `din`, and local literal
language `Γ`, there exist concrete resource and amplification constants (`siteFactor = 10`,
`degreeBound = 38`, `dimScale = resourceScale k din`, `gain = swapGain k din`,
`gainPower = swapGainPower`, `cap = 1 / 25344`) and one uniform polynomial-time bit-RAM machine
`A = swapGeneratorPolyTime k` (independent of `u`, `n`, and `H`) whose parsed and decoded 2-local
output simultaneously achieves linear site count, constant degree, quadratic log-dimension, exact
completeness, and unconditional combinatorial soundness. -/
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
           (Ein / (H.M : ℝ) = u → HasCombinatorialEnergy o.checks ε)) := by
  refine ⟨10, 38, resourceScale k din, swapGain k din, swapGainPower, swapCap,
    swapGeneratorPolyTime k, resourceScale_pos k din, swapGain_pos k din,
    swapGainPower_pos, swapCap_pos, swapCap_le_one, ?_⟩
  intro u hu n hn H
  obtain ⟨out, hrun, hparse⟩ := swapGeneratorPolyTime_parses k n H
  obtain ⟨o, hdecode, ⟨hsites, hdeg, hdim⟩, hyes, hno⟩ := target_guarantees H hn hu
  exact ⟨out, targetSpec k n H, o, hrun, hparse, hdecode, hsites, hdeg, hdim, hyes, hno⟩

end CombinatorialSoundness.SwapSampler

end
