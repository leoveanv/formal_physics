/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# Uniform amplification-rate parameters

This module bundles the size, completeness, and soundness parameters of the four branches in
the comparison corollary `combinatorialSoundnessH`.

## Role in the argument

`AmplificationRates` is the asymptotic rate container returned by the Bafna–Nguyen–Zhang bridge
corollary (`BNZBridge`). Conceptually, its fields capture the quantitative target guarantee
formulated by Bafna, Nguyen, and Zhang (*Gap Amplification for Local Hamiltonians with
Combinatorial Soundness*), while the swap-sampler proof in this library provides an unconditional
witness for it.

## Mathematical model

Each branch chooses its rates before the energy parameter `u`, size `n` and instance `H`.
The corollary fixes `k`, `din`, the literal language and an alphabet first. Its proof uses
one set of rates for all branches, with the concrete numerical bounds from the swap sampler
depending only on `k` and `din`. The regime factors may be functions of the comparison index.

## Main declarations

- `AmplificationRates`: uniform size, degree, completeness, and soundness constants.
-/

@[expose] public section

namespace CombinatorialSoundness

/-- Uniform quantitative constants for combinatorial gap amplification, chosen independently of the
input target, instance size, and Hamiltonian instance. The fields record the threshold size
`start`, site blowup factor, combinatorial soundness gain and cap parameters, completeness
scaling, and low/high-regime degree and size factors. -/
structure AmplificationRates where
  start : Nat
  siteFactor : Nat
  gain : ℝ
  gain_pos : 0 < gain
  gainPower : ℝ
  gainPower_pos : 0 < gainPower
  cap : ℝ
  cap_pos : 0 < cap
  cap_le_one : cap ≤ 1
  capPower : ℝ
  capPower_pos : 0 < capPower
  yesScale : ℝ
  yesScale_pos : 0 < yesScale
  yesPower : ℝ
  yesPower_gt_one : 1 < yesPower
  lowDegree : Nat
  highDegree : Nat
  lowScale : ℝ
  lowScale_pos : 0 < lowScale
  highScale : ℝ
  highScale_pos : 0 < highScale
  lowFactor : Nat → Nat
  highFactor : Nat → Nat

end CombinatorialSoundness

end
