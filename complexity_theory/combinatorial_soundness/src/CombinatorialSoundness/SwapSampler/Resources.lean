/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.SwapSampler.Host.Checks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative resource bounds and amplification constants of the swap sampler

This module packages the explicit quantitative constants (`resourceScale`, `swapGain`, `swapCap`)
and proves the unified resource predicate `SatisfiesSwapResources` across all three output regimes
of the swap-sampler reduction (scalar fallback, small one-site fallback, and full host).

## Role in the argument

The swap-sampler reduction maps an `n`-qubit, `k`-local, degree-`din` input Hamiltonian to a
2-local `DecodedHamiltonian` whose site count is linear in `n`, whose interaction degree is a
universal constant (`≤ 38`), and whose logarithmic local dimension grows at most quadratically in
`logScale n = max 1 (log n)` with an explicit constant `resourceScale k din`. Downstream soundness
and top-level assembly modules import `swapGain`, `swapCap`, and `SatisfiesSwapResources` from
here.

## Mathematical objects and key estimates

- **Resource scale**: `host_log_dim` bounds the log dimension by `resourceScale k din` times
  `X²`, for `X = logScale n`. This pays for `nIdx ≤ (din + 5) * X` index bits, `k * L` mask
  bits and `b * (d * L + addrBits)` slot bits. The estimates use `swapL n ≤ 16 * X`,
  `(swapL n)² ≤ 256 * X` (`lanes_sq`), `swapD n ≤ 17 * X` and `addrBits ≤ 8 * X`
  (`address_width`).
- **Amplification constants (`swapGain`, `swapCap`)**: with exact uniform `1 / (12 * V)` check
  weights, the swap sampler attains direct combinatorial gain
  `swapGain k din = swapGainConst / (811008 * max 1 k * (din + 1))` with exponent
  `swapGainPower = log (32 / 31) / (8 * log 2)` and constant soundness cap `swapCap = 1 / 25344`.
- **Unified resource predicate (`SatisfiesSwapResources`)**: asserts `o.sites ≤ 10 * n`,
  `o.degree ≤ 38`, and `Real.log o.dim ≤ resourceScale k din * logScale n ^ 2`, discharged
  for scalar outputs (`scalar_satisfies_resources`), small one-site outputs
  (`small_satisfies_resources`), and full host outputs (`host_satisfies_resources`).

## Main declarations

- `resourceScale`, `resourceScale_pos`: explicit quadratic log-dimension constant.
- `swapGain`, `swapGain_pos`, `swapCap`, `swapCap_pos`, `swapCap_le_one`, `swapCap_le_half`:
  direct amplification gain and constant combinatorial soundness cap (`1 / 25344`).
- `SatisfiesSwapResources`: concrete site, degree, and log-dimension resource predicate.
- `host_log_dim`: quadratic log-dimension bound for the full swap-sampler host.
- `scalar_satisfies_resources`, `small_satisfies_resources`, `host_satisfies_resources`:
  resource certification across all three output regimes.
-/

public section

namespace CombinatorialSoundness.SwapSampler

open Hamiltonian Complexity

/-- Explicit multiplicative constant `5000 * (k + 2) + din + 5` governing the quadratic
log-dimension bound `Real.log o.dim ≤ resourceScale k din * logScale n ^ 2`. -/
@[expose] def resourceScale (k din : ℕ) : ℝ := 5000 * (k + 2 : ℝ) + din + 5

/-- `resourceScale k din` is strictly positive for all `k` and `din`. -/
theorem resourceScale_pos (k din : ℕ) : 0 < resourceScale k din := by
  unfold resourceScale
  positivity

/-- Direct combinatorial gap-amplification gain coefficient of the uniform-weight swap sampler,
matching `swapGainConst / (811008 * max 1 k * (din + 1))`. -/
@[expose] noncomputable def swapGain (k din : ℕ) : ℝ :=
  swapGainConst / (811008 * (max 1 k : ℝ) * ((din + 1 : ℕ) : ℝ))

/-- `swapGain k din` is strictly positive for all `k` and `din`. -/
theorem swapGain_pos (k din : ℕ) : 0 < swapGain k din := by
  have hk : (0 : ℝ) < max 1 (k : ℝ) := zero_lt_one.trans_le (le_max_left ..)
  unfold swapGain
  exact div_pos swapGainConst_pos (by positivity)

/-- Constant combinatorial soundness cap `1 / 25344` of the uniform-weight swap sampler. -/
@[expose] noncomputable def swapCap : ℝ := 1 / 25344

/-- `swapCap` is strictly positive. -/
theorem swapCap_pos : 0 < swapCap := by norm_num [swapCap]

/-- `swapCap` is at most `1`. -/
theorem swapCap_le_one : swapCap ≤ 1 := by norm_num [swapCap]

/-- `swapCap` is at most `1 / 2`, so the small one-site fallback (`1 / 2`) dominates it. -/
theorem swapCap_le_half : swapCap ≤ 1 / 2 := by norm_num [swapCap]

/-- Concrete resource bounds certified for every swap-sampler output on an `n`-qubit, `k`-local,
degree-`din` input: linear site count `≤ 10 * n`, constant interaction degree `≤ 38`, and
logarithmic local dimension `≤ resourceScale k din * logScale n ^ 2`. -/
@[expose] def SatisfiesSwapResources (k din n : ℕ) (o : DecodedHamiltonian) : Prop :=
  o.sites ≤ 10 * n ∧ o.degree ≤ 38 ∧ Real.log (o.dim : ℝ) ≤ resourceScale k din * logScale n ^ 2

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem ceilLog_le_bits {x bits : ℕ} (hx : x ≤ 2 ^ bits) : ceilLog x ≤ bits := by
  unfold ceilLog
  split
  · omega
  · exact (Nat.log2_lt (by omega : x - 1 ≠ 0)).mpr (by omega)

-- Bound the term-index selector width `⌈log₂ J⌉` using `J ≤ (din + 1) * n`.
private theorem selector_width {Γ : LocalLiteralLanguage} {k din n : ℕ}
    (H : InputHamiltonianSpec Γ k din n) (hn : 3 ≤ n) :
    (ceilLog (nonemptyIndices H).length : ℝ) ≤ (din + 5 : ℝ) * logScale n := by
  have hn' : n ≤ 2 ^ (n + 2).size := by have := Nat.lt_size_self (n + 2); omega
  have hb : ceilLog (nonemptyIndices H).length ≤ (din + 1) + (n + 2).size := by
    apply ceilLog_le_bits
    rw [pow_add]
    exact (nonemptyIndices_le_degree_mul_n H).trans (Nat.mul_le_mul Nat.lt_two_pow_self.le hn')
  have hb' : (ceilLog (nonemptyIndices H).length : ℝ) ≤ din + 1 + ((n + 2).size : ℝ) := by
    exact_mod_cast hb
  have he := le_mul_of_one_le_right (show (0 : ℝ) ≤ din + 1 by positivity) (one_le_logScale n)
  linarith only [hb', he, size_le_logScale hn]

private theorem slots_le (k n : ℕ) : max 2 (k * swapL n) ≤ (k + 2) * swapL n := by
  have h := swapL_ge n
  rw [Nat.add_mul]
  omega

-- Use `swapL n ≤ max 16 ((4 * logScale n) ^ (1 / 4))` to bound the squared lane count.
private theorem lanes_sq {n : ℕ} (hn : 3 ≤ n) : (swapL n : ℝ) ^ 2 ≤ 256 * logScale n := by
  let F : ℝ := swapL n
  have hF : 16 ≤ F := by dsimp [F]; exact_mod_cast swapL_ge n
  have hX := one_le_logScale n
  rcases le_max_iff.mp (swapL_le_logScale_root hn) with h | h
  · change F ≤ 16 at h
    change F ^ 2 ≤ _
    rw [le_antisymm h hF]; linarith
  · rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by linarith) (by norm_num),
      Real.rpow_ofNat] at h
    have hc : F ^ 2 ≤ F ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith only [hc, h, hX]

-- Any address space `B ≤ 16 * n` uses at most `8 * logScale n` address bits.
private theorem address_width {n B : ℕ} (hn : 3 ≤ n) (hB : B ≤ 16 * n) :
    (ceilLog B : ℝ) ≤ 8 * logScale n := by
  have h : ceilLog B ≤ 4 + (n + 2).size := by
    apply ceilLog_le_bits
    rw [pow_add]
    apply hB.trans (Nat.mul_le_mul_left 16 ?_)
    have := Nat.lt_size_self (n + 2); omega
  have h' : (ceilLog B : ℝ) ≤ 4 + ((n + 2).size : ℝ) := by exact_mod_cast h
  linarith only [h', size_le_logScale hn, one_le_logScale n]

/-- Logarithmic local-dimension bound for the full swap-sampler host (`mode = 0`): combining the
selector, erasure-mask, binary-field payload, and address registers yields
`Real.log (hostShape k n H).dim ≤ resourceScale k din * logScale n ^ 2`. -/
theorem host_log_dim {Γ : LocalLiteralLanguage} {k din n : ℕ} (H : InputHamiltonianSpec Γ k din n)
    (hn : 3 ≤ n) (hJ : 0 < (nonemptyIndices H).length)
    (hN : 4 * max 2 (k * swapL n) < ceilRoot (activeWires H).length ^ 2) :
    Real.log (hostShape k n H).dim ≤ resourceScale k din * logScale n ^ 2 := by
  let g := hostShape k n H
  let X := logScale n
  have hX : 1 ≤ X := one_le_logScale n
  have hp := host_geometry H hJ hN
  have hpad : g.N ≤ 4 * n := (by
    simpa only [g, hostShape, HostShape.N, sq] using
      (ceilRoot_sq_le _ (activeWires_pos H hJ)).trans (Nat.mul_le_mul_left 4 (activeWires_le_n H)))
  have hbv : g.b * g.V ≤ 16 * n := by
    have h := hp.2.2.2.1
    change g.b * g.V ≤ 4 * g.N at h
    omega
  have hA : (g.addrBits : ℝ) ≤ 8 * X := address_width hn hbv
  have hI : (g.nIdx : ℝ) ≤ (din + 5 : ℝ) * X := selector_width H hn
  have hL : (g.L : ℝ) ≤ 16 * X := swapL_le_logScale hn
  have hL2 : (g.L : ℝ) ^ 2 ≤ 256 * X := lanes_sq hn
  have hd : (g.d : ℝ) ≤ 17 * X := swapD_le_logScale hn
  have hb : (g.b : ℝ) ≤ (k + 2 : ℝ) * g.L := by exact_mod_cast slots_le k n
  -- Expand `log g.dim` into total qubit count times `log 2`.
  have hlog : Real.log g.dim =
      (g.nIdx + k * g.L + g.b * (g.d * g.L + g.addrBits) : ℕ) * Real.log 2 := by
    unfold HostShape.dim HostShape.selBits HostShape.slotDim HostShape.A
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    rw [show g.k = k from rfl]
    push_cast
    ring
  change Real.log g.dim ≤ _
  rw [hlog]
  apply (mul_le_of_le_one_right (Nat.cast_nonneg _) log_two_le_one).trans
  push_cast
  have hx2 : X ≤ X ^ 2 := by nlinarith only [mul_nonneg (by linarith : 0 ≤ X) (sub_nonneg.mpr hX)]
  have ha := mul_le_mul hb hA (Nat.cast_nonneg _) (by positivity)
  have hc := mul_le_mul_of_nonneg_right hb (mul_nonneg (Nat.cast_nonneg g.d) (Nat.cast_nonneg g.L))
  have hdL := mul_le_mul hd hL2 (sq_nonneg _) (by linarith : 0 ≤ 17 * X)
  have haux := mul_le_mul_of_nonneg_left hL (show 0 ≤ (k + 2 : ℝ) * (8 * X) by positivity)
  have hkL := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg k)
  have hix := mul_le_mul_of_nonneg_left hx2 (show 0 ≤ (din + 5 : ℝ) + 16 * k by positivity)
  have hcodes := mul_le_mul_of_nonneg_left hdL (show 0 ≤ (k + 2 : ℝ) by positivity)
  change _ ≤ resourceScale k din * X ^ 2
  unfold resourceScale
  nlinarith only [ha, hc, haux, hkL, hix, hcodes, hI, sq_nonneg X,
    mul_nonneg (Nat.cast_nonneg k) (sq_nonneg X)]

/-- Resource certification for the scalar fallback outputs (`mode = 2` and `mode = 3`):
`1` site, stored degree bound `1`, and local dimension `2`. -/
theorem scalar_satisfies_resources (Γ : LocalLiteralLanguage) (k din n : ℕ) (hn : 3 ≤ n)
    (certain : Bool) : SatisfiesSwapResources k din n (scalarOutput Γ certain) := by
  obtain ⟨hs, hd, hg⟩ := scalar_resources Γ certain
  refine ⟨by omega, by omega, ?_⟩
  rw [hd]
  have h := one_le_pow₀ (one_le_logScale n) (n := 2)
  have hc : 1 ≤ resourceScale k din := by
    unfold resourceScale; linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) din]
  exact log_two_le_one.trans (one_le_mul_of_one_le_of_one_le hc h)

/-- Resource certification for the small one-site fallback (`mode = 1`): `1` site, degree `≤ 1`,
and `a ≤ 4 * b` active qubits packed alongside the `ceilLog J`-bit selector. -/
theorem small_satisfies_resources {Γ : LocalLiteralLanguage} {k din n : ℕ}
    (H : InputHamiltonianSpec Γ k din n) (hn : 3 ≤ n)
    (hN : ceilRoot (activeWires H).length ^ 2 ≤ 4 * max 2 (k * swapL n))
    (o : DecodedHamiltonian) (hs : o.sites = 1) (hg : o.degree ≤ 1)
    (hd : o.dim = 2 ^ ceilLog (nonemptyIndices H).length * 2 ^ (activeWires H).length) :
    SatisfiesSwapResources k din n o := by
  refine ⟨by omega, by omega, ?_⟩
  have ha := (le_ceilRoot_sq (activeWires H).length).trans hN
  have hb := ha.trans (Nat.mul_le_mul_left 4 (slots_le k n))
  have hb' : ((activeWires H).length : ℝ) ≤ 4 * ((k + 2 : ℝ) * (swapL n : ℝ)) := by
    exact_mod_cast hb
  rw [hd]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, ← add_mul]
  apply (mul_le_of_le_one_right (by positivity) log_two_le_one).trans
  have hX := one_le_logScale n
  have hsq : logScale n ≤ logScale n ^ 2 := by nlinarith [sq_nonneg (logScale n - 1)]
  have hscale := mul_le_mul_of_nonneg_left hsq (resourceScale_pos k din).le
  have hk := mul_le_mul_of_nonneg_left (swapL_le_logScale hn) (show 0 ≤ 4 * (k + 2 : ℝ) by
    positivity)
  unfold resourceScale at *
  nlinarith only [hb', selector_width H hn, hk, hscale, hX,
    mul_nonneg (Nat.cast_nonneg k) (show 0 ≤ logScale n by linarith)]

/-- Resource certification for the full swap-sampler host (`mode = 0`): site count `V ≤ 10 * n`,
interaction degree `≤ 38`, and log-dimension `≤ resourceScale k din * logScale n ^ 2`. -/
theorem host_satisfies_resources {Γ : LocalLiteralLanguage} {k din n : ℕ}
    (H : InputHamiltonianSpec Γ k din n) (hn : 3 ≤ n) (hJ : 0 < (nonemptyIndices H).length)
    (hN : 4 * max 2 (k * swapL n) < ceilRoot (activeWires H).length ^ 2) :
    let g := hostShape k n H
    let hv := Nat.lt_of_lt_of_le (by decide : 0 < 9) (host_geometry H hJ hN).2.1
    SatisfiesSwapResources k din n (hostOutput g hv (le_max_left ..) (Nat.succ_pos _)
      (pow_pos (by decide) _) (dataTerms H)) :=
  ⟨(host_geometry H hJ hN).2.2.2.2, host_degree_le .., host_log_dim H hn hJ hN⟩

end CombinatorialSoundness.SwapSampler

end
