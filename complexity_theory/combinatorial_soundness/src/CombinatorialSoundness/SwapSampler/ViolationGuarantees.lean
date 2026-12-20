/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Hamiltonian.InputMinimumViolatedWeight
public import CombinatorialSoundness.SwapSampler.Generator.Runtime
public import CombinatorialSoundness.SwapSampler.Guarantees
import CombinatorialSoundness.SwapSampler.Generator.Correctness
import CombinatorialSoundness.SwapSampler.Host.Soundness
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Violated weight for the canonical swap sampler

The generator and decoder already identify one output and certify its resources and
completeness. The new soundness argument uses that very output. Zero input energy gives
a common kernel vector, so the minimum rejected fraction vanishes. A scalar identity or
an incompatible small instance forces at least half the output weight to be violated.
In the remaining case the common witness count controls the full host.

The theorem `violated_weight_amplification` attaches this bound to the clocked execution.
-/

public section

namespace CombinatorialSoundness.SwapSampler

open Hamiltonian Complexity
open scoped ComplexOrder

-- Keep the output fixed while distinguishing the four branches of the decoder.
private theorem violation_of_decode {Γ : LocalLiteralLanguage} {k din n : ℕ}
    (H : InputHamiltonianSpec Γ k din n) (hn : 3 ≤ n)
    (o : DecodedHamiltonian) (ho : decodeSwapSampler Γ (targetSpec k n H) = some o) :
    HasCombinatorialEnergy o.checks
      (min (inputMinimumViolatedWeight H * swapGain k din *
        Real.log (n : ℝ) ^ swapGainPower) swapCap) := by
  by_cases hz : groundEnergy (inputHamiltonian H) = 0
  · rw [input_minimum_eq_zero_of_ground_zero H hz, zero_mul, zero_mul,
      min_eq_left swapCap_pos.le]
    intro ψ _
    unfold violatedWeight
    exact Finset.sum_nonneg fun i _ ↦ o.checks.weight_nonneg i
  rw [targetSpec] at ho
  by_cases hS : hasScalarOne H = true
  · rw [ite_eq_left hS] at ho
    obtain rfl : o = scalarOutput Γ true :=
      Option.some.inj (ho.symm.trans (decodeSwapSampler_scalar Γ true))
    exact combinatorialEnergy_mono ((min_le_right ..).trans swapCap_le_one) (scalar_certain Γ)
  have noScalar := Bool.eq_false_iff.mpr hS
  have hJ : (nonemptyIndices H).length ≠ 0 := fun h ↦ hz (groundEnergy_empty H noScalar h)
  rw [ite_eq_right hS, ite_eq_right hJ] at ho
  have hj := Nat.pos_of_ne_zero hJ
  by_cases hN : ceilRoot (activeWires H).length ^ 2 ≤ 4 * max 2 (k * swapL n)
  · rw [ite_eq_left hN] at ho
    obtain ⟨o', hdecode, _, _, _, _, hsmall⟩ := small_fallback H noScalar hj hN
    obtain rfl : o = o' := Option.some.inj (ho.symm.trans hdecode)
    have hpos : 0 < groundEnergy (inputHamiltonian H) := by
      apply lt_of_le_of_ne _ (Ne.symm hz)
      exact groundEnergy_nonneg_of_posSemidef _ (Matrix.posSemidef_sum _ fun i _ ↦
        projector_posSemidef (inputProjector H i).2)
    exact combinatorialEnergy_mono ((min_le_right ..).trans swapCap_le_half) (hsmall hpos)
  rw [ite_eq_right hN] at ho
  have hn' : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : logScale n = Real.log (n : ℝ) :=
    max_eq_right ((Real.le_log_iff_exp_le (by positivity : 0 < (n : ℝ))).mpr
      (Real.exp_one_lt_three.le.trans hn'))
  rw [← hlog]
  exact host_minimum_soundness H hn noScalar hj (lt_of_not_ge hN) o ho

/-- The clocked machine of the energy theorem produces a single ensemble with the
same resource and completeness guarantees and the stronger violated-weight bound. -/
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
          Real.log (n : ℝ) ^ swapGainPower) swapCap) := by
  intro A x s
  obtain ⟨out, hrun, hparse⟩ := swapGeneratorPolyTime_parses k n H
  -- The resource and completeness clauses are independent of the auxiliary energy level.
  obtain ⟨o, ho, hr, hc, _⟩ := target_guarantees H hn (u := 1) zero_lt_one
  exact ⟨out, o, hrun, hparse, ho, hr, hc, violation_of_decode H hn o ho⟩

end CombinatorialSoundness.SwapSampler

end
