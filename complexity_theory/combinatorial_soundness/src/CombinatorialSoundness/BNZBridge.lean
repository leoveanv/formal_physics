/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Main
public import CombinatorialSoundness.Reduction.AmplificationRates
public import CombinatorialSoundness.Codes.NiceQLTC
import CombinatorialSoundness.Hamiltonian.EnergyBounds
import CombinatorialSoundness.SwapSampler.Schedule
import Mathlib.Tactic.Linarith

/-!
# Conceptual bridge to the four-branch Bafna–Nguyen–Zhang target guarantee

This module provides a thin corollary (`combinatorialSoundnessH`) showing that the
unconditional swap-sampler theorem `combinatorialSoundness` directly implies all
four branches of the quantitative combinatorial gap-amplification target guarantee formulated by
Mitali Bafna, Quynh T. Nguyen, and Tina Zhang (*Gap Amplification for Local Hamiltonians with
Combinatorial Soundness*).

## Role in the argument

The main theorem `CombinatorialSoundness.combinatorialSoundness` assumes neither commutation nor a
finite alphabet nor the existence of good codes. Here `branch` expresses the four parameter
regimes using this library's input and output types. This proves an implication, not an
equivalence of encodings or a strict separation. Here is why the same constants and machine
work in all four cases:

- **General baseline (`branch false false`)**: the alphabet premise is unused. Exact completeness
  `Eout = 0` gives `Eout ≤ 2 ^ (-(r.yesScale * L ^ r.yesPower))`, and the constant cap `cap`
  dominates `cap / LLL ^ capPower` because `LLL ≥ 1`.
- **General constant-cap branch (`good → branch false true`)**: neither the `NiceQLTC` premise
  `good` nor the finite `alphabet` promise is needed.
- **Commuting branches (`branch true false` and `good → branch true true`)**: exact completeness
  and uniform polynomial-time generation already hold unconditionally without requiring pairwise
  commutation of input projectors.
- **Low- and high-energy size envelopes**: constant degree `o.degree ≤ degreeBound` and quadratic
  log-dimension `Real.log o.dim ≤ dimScale * L ^ 2` bound `max o.degree (Real.log o.dim)` both
  polynomially in `L` (`L ^ 2`) and via `SwapSampler.quadratic_le_exp_logLog` in the
  `2 ^ (O(LL))` envelope across all target regimes simultaneously.

## Main declarations

- `CombinatorialSoundness.combinatorialSoundnessH`: four-branch quantitative combinatorial soundness
  corollary derived directly from `CombinatorialSoundness.combinatorialSoundness`.
-/

public section

namespace CombinatorialSoundness

/-- The four parameter regimes of the Bafna–Nguyen–Zhang target, expressed for this library's
compact specifications. The general branches include an alphabet premise; the commuting ones
assume pairwise commutation instead. In each pair, the constant-cap conclusion is conditional
on `good`, while the baseline cap decreases with the triply iterated logarithm.
`CombinatorialSoundness.combinatorialSoundness` supplies all four conclusions without using any of
these additional hypotheses. -/
theorem combinatorialSoundnessH (k din : Nat) (Γ : LocalLiteralLanguage)
    (alphabet : Finset (Nat × List Bool)) :
    let good : Prop := ∃ (alpha : ℝ) (F : NiceQLTC alpha) (lo hi : ℝ) (j₀ : ℕ),
      0 < lo ∧ ∀ j : ℕ, j₀ ≤ j → lo ≤ F.delta j ∧ F.delta j ≤ hi
    let branch : Bool → Bool → Prop := fun commuting constantCap ↦
      ∃ r : AmplificationRates, ∀ u : ℝ, 0 < u →
        ∃ A : PolyTime, ∀ n : ℕ, r.start + 3 ≤ n → ∀ H : InputHamiltonianSpec Γ k din n,
          (if commuting then
             ∀ i j : Fin H.M,
               (inputProjector H i).1 * (inputProjector H j).1 =
               (inputProjector H j).1 * (inputProjector H i).1
           else ∀ i : Fin H.M, ((H.arity i).val, H.word i) ∈ alphabet) →
          ∃ (out : List Bool) (s : HamiltonianSpec) (o : DecodedHamiltonian),
            (let x := encodeInput H
             runBitRam A.prog x (A.C * (x.length + 1) ^ A.d)) = some out ∧
            parseHamiltonianSpec out = some s ∧ decodeSwapSampler Γ s = some o ∧
            (let L := max 1 (Real.log (n : ℝ))
             let LL := max 1 (Real.log L)
             let LLL := max 1 (Real.log LL)
             let cutoff := if constantCap then r.cap else r.cap / LLL ^ r.capPower
             let ε := min (u * r.gain * L ^ r.gainPower) cutoff
             let size := max (o.degree : ℝ) (Real.log (o.dim : ℝ))
             let Ein := groundEnergy (inputHamiltonian H)
             letI : NeZero o.dim := ⟨by have h := o.checks.dim_ge_two; omega⟩
             let Eout := groundEnergy (sampledHamiltonian o.checks)
             o.sites ≤ (r.siteFactor + 1) * n ∧
             (∀ j : ℕ,
               (ε * L ≤ (j + 1 : ℕ) →
                 size ≤ (r.lowScale * ((r.lowFactor j : ℝ) + 1)) * L ^ (r.lowDegree + 1)) ∧
               (1 ≤ ((j + 1 : ℕ) : ℝ) * ε * L →
                 size ≤ (2 : ℝ) ^ ((r.highScale * ((r.highFactor j : ℝ) + 1)) *
                   LL ^ (r.highDegree + 1)))) ∧
             (Ein = 0 → if commuting then Eout = 0 else
                 Eout ≤ (2 : ℝ) ^ (-(r.yesScale * L ^ r.yesPower))) ∧
             (Ein / (H.M : ℝ) = u → HasCombinatorialEnergy o.checks ε))
    branch false false ∧
    (good → branch false true) ∧
    (branch true false ∧ (good → branch true true)) := by
  intro good branch
  obtain ⟨siteFactor, degreeBound, dimScale, gain, gainPower, cap, A,
    hdimPos, hgainPos, hpowPos, hcapPos, hcapLeOne, hmain⟩ :=
    combinatorialSoundness k din Γ
  -- Package the concrete swap-sampler constants into one uniform `AmplificationRates` record.
  let lowS : ℝ := max (degreeBound : ℝ) dimScale
  have hlowS : 0 < lowS := lt_of_lt_of_le hdimPos (le_max_right ..)
  let highS : ℝ := 2 * (max 1 lowS + 2)
  have hhighS : 0 < highS := by
    have h1 : (1 : ℝ) ≤ max 1 lowS := le_max_left ..
    dsimp [highS]; linarith
  let r : AmplificationRates := {
    start := 0
    siteFactor := siteFactor
    gain := gain
    gain_pos := hgainPos
    gainPower := gainPower
    gainPower_pos := hpowPos
    cap := cap
    cap_pos := hcapPos
    cap_le_one := hcapLeOne
    capPower := 1
    capPower_pos := zero_lt_one
    yesScale := 1
    yesScale_pos := zero_lt_one
    yesPower := 2
    yesPower_gt_one := one_lt_two
    lowDegree := 1
    highDegree := 0
    lowScale := lowS
    lowScale_pos := hlowS
    highScale := highS
    highScale_pos := hhighS
    lowFactor := fun _ ↦ 0
    highFactor := fun _ ↦ 0
  }
  -- All four `(commuting, constantCap)` branches share the same `r` and uniform machine `A`.
  have uniform (commuting constantCap : Bool) : branch commuting constantCap := by
    refine ⟨r, fun u hu ↦ ⟨A, ?_⟩⟩
    intro n hn H _
    have hn3 : 3 ≤ n := by simpa [r] using hn
    obtain ⟨out, s, o, hrun, hparse, hdecode, hsites, hdeg, hdim, hyes, hno⟩ :=
      hmain u hu n hn3 H
    refine ⟨out, s, o, hrun, hparse, hdecode, ?_⟩
    intro L LL LLL cutoff ε size Ein Eout
    have hL1 : 1 ≤ L := le_max_left ..
    have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    have hsize : size ≤ lowS * L ^ 2 := by
      apply max_le
      · have hd : (o.degree : ℝ) ≤ lowS := (Nat.cast_le.mpr hdeg).trans (le_max_left ..)
        exact hd.trans (le_mul_of_one_le_right hlowS.le hL2)
      · exact hdim.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))
    refine ⟨hsites.trans (Nat.mul_le_mul_right n (Nat.le_succ _)), ?_, ?_, ?_⟩
    · intro j
      constructor
      · intro _
        simpa [r] using hsize
      · intro _
        have hexp := hsize.trans (SwapSampler.quadratic_le_exp_logLog lowS n)
        simpa [r, highS, L, LL, SwapSampler.logScale] using hexp
    · intro h0
      have hE0 : Eout = 0 := hyes h0
      cases commuting
      · simp only [Bool.false_eq_true, ↓reduceIte, hE0]
        exact (Real.rpow_pos_of_pos (by norm_num) _).le
      · simp only [↓reduceIte, hE0]
    · intro hden
      have hfull := hno hden
      have hcut : cutoff ≤ cap := by
        cases constantCap
        · have hLLL : 1 ≤ LLL := le_max_left ..
          simpa [cutoff, r] using div_le_self hcapPos.le hLLL
        · simp [cutoff, r]
      exact Hamiltonian.combinatorialEnergy_mono (min_le_min_left _ hcut) hfull
  exact ⟨uniform false false, fun _ ↦ uniform false true,
    uniform true false, fun _ ↦ uniform true true⟩

end CombinatorialSoundness

end
