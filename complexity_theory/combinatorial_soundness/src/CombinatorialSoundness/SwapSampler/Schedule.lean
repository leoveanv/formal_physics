/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Size
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-!
# Uniform walk-length schedule and amplification estimates

This module defines the swap-sampler walk parameters (`swapP`, `swapL`, `swapD`) purely as a
function of the ambient qubit count `n`. The amplification factor `(32 / 31)^(2 * swapP n)`
grows with walk length, but so does the number of lanes per logical qubit. The schedule keeps
the latter small enough for a quadratic bound on the logarithm of the local dimension.

## Role in the argument

In the swap sampler each active qubit has `L = 16^p` shares over `GF(2^d)` with `d = 4p + 1`.
Their labels are length-`p` words in eight affine moves and eight stays. The transition is the
lazy average `(I + A) / 2` for normalized adjacency `A`. The square in the variance estimate
comes from the squared L² norm. Choosing `p = swapP n` from `n` rather than the number of
active wires has two consequences:
- The lane and field widths let `SwapSampler.Resources` prove `log q = O((log n)^2)`
  for local dimension `q` (`swapL_le_logScale_root`, `swapL_le_logScale`, `swapD_le_logScale`),
  so `q` is at most quasipolynomial in `n`.
- The combinatorial gap amplification factor `(32 / 31)^(2 * swapP n)` grows at least as a fixed
  positive power of `logScale n = max 1 (log n)` (`swap_gain_lower`).

This module is consumed by `SwapSampler.Fallback`, `SwapSampler.Host.Specification`,
`SwapSampler.Host.Soundness`, and `SwapSampler.Resources`.

## Mathematical objects and key estimates

- `swapP n = max 1 ((n + 2).size.log2 / 16)`: integer walk-length exponent. Because the integer
  division by `16` loses at most `1` step, `swapP n` satisfies
  `log ((n + 2).size) / (16 * log 2) - 1 ≤ swapP n` (`swapP_lower`).
- `swapL n = 16 ^ swapP n`: number of length-`swapP n` walks over the 16-letter alphabet,
  satisfying `16 ≤ swapL n ≤ max 16 ((n + 2).size)^(1/4)`.
- `swapD n = 4 * swapP n + 1`: binary-field extension degree, so `2^(swapD n) = 2 * swapL n >
  swapL n`, guaranteeing enough distinct field evaluation points for Lagrange interpolation.
- `swapGainPower = log (32 / 31) / (8 * log 2) > 0` and `swapGainConst = (31 / 32)^2 > 0`: the
  explicit amplification exponent and constant absorbing the single step lost by flooring,
  yielding `swapGainConst * (logScale n)^swapGainPower ≤ (32 / 31)^(2 * swapP n)` for `n ≥ 3`.

## Main declarations

- `swapP`, `swapL`, `swapD`: integer walk exponent, walk count, and binary-field bit width.
- `logScale`, `swapGainPower`, `swapGainConst`: real logarithmic scale and gain constants.
- `swapL_ge`, `swapL_le_root`, `swapL_le_logScale_root`, `swapL_le_logScale`, `swapD_le_logScale`:
  upper and lower bounds on walk count and field bit width.
- `swapP_lower`, `swap_gain_lower_size`, `swap_gain_lower`: quantitative amplification lower
  bounds.
- `quadratic_le_exp_logLog`: conversion of quadratic `logScale n` resource bounds into the
  exponential-in-`log log n` form required by the top-level target rates.
-/

public section

namespace CombinatorialSoundness.SwapSampler

/-- Walk-length exponent `p = max 1 (⌊log₂ (size (n + 2)) / 16⌋)` chosen uniformly from the input
wire bound `n`, matching the schedule check in `decodeSwapSampler`. -/
@[expose] def swapP (n : ℕ) : ℕ := max 1 ((n + 2).size.log2 / 16)

/-- Number `16 ^ swapP n` of labeled walks from each source. Each step uses one of eight
affine moves or one of eight holding labels. -/
@[expose] def swapL (n : ℕ) : ℕ := 16 ^ swapP n

/-- Binary-field extension degree `4 * swapP n + 1` (bits per field symbol), ensuring
`2 ^ swapD n = 2 * swapL n` field elements, enough for the secret and all share nodes. -/
@[expose] def swapD (n : ℕ) : ℕ := 4 * swapP n + 1

/-- Clamped natural-logarithm scale `max 1 (Real.log n)` used to state asymptotic resource and
amplification bounds cleanly for all `n`. -/
@[expose] noncomputable def logScale (n : ℕ) : ℝ := max 1 (Real.log n)

/-- Positive amplification exponent `log (32 / 31) / (8 * log 2)` appearing in the polylogarithmic
combinatorial gap-amplification lower bound. -/
@[expose] noncomputable def swapGainPower : ℝ := Real.log (32 / 31 : ℝ) / (8 * Real.log 2)

/-- Positive constant `(31 / 32)^2` absorbing at most two factors of `32 / 31` lost when
`swapP n` rounds down by integer division. -/
@[expose] noncomputable def swapGainConst : ℝ := (31 / 32 : ℝ) ^ 2

/-- The amplification exponent `swapGainPower` is strictly positive. -/
theorem swapGainPower_pos : 0 < swapGainPower :=
  div_pos (Real.log_pos (by norm_num)) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

/-- The amplification constant `swapGainConst` is strictly positive. -/
theorem swapGainConst_pos : 0 < swapGainConst := by norm_num [swapGainConst]

/-- Because `swapP n ≥ 1`, every schedule uses at least `16` walks per logical qubit. -/
theorem swapL_ge (n : ℕ) : 16 ≤ swapL n := by
  simpa only [swapL, swapP, pow_one] using
    Nat.pow_le_pow_right (by decide : 0 < 16) (le_max_left 1 _)

-- Positive binary bit-length of `n + 2` for every `n : ℕ`.
private theorem size_pos (n : ℕ) : 0 < (n + 2).size := Nat.size_pos.mpr (by omega)

/-- Fourth-root upper bound on the walk count: `swapL n ≤ max 16 ((n + 2).size)^(1/4)`. -/
theorem swapL_le_root (n : ℕ) :
    (swapL n : ℝ) ≤ max 16 (((n + 2).size : ℝ) ^ ((1 : ℝ) / 4)) := by
  by_cases h : (n + 2).size.log2 / 16 ≤ 1
  · simp [swapL, swapP, max_eq_left h]
  · apply le_max_of_le_right
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num)]
    norm_num only [Real.rpow_ofNat]
    suffices (swapL n) ^ 4 ≤ (n + 2).size by exact_mod_cast this
    have he : 16 * ((n + 2).size.log2 / 16) ≤ (n + 2).size.log2 := by omega
    calc
      _ = 2 ^ (16 * ((n + 2).size.log2 / 16)) := by
        rw [swapL, swapP, max_eq_right (by omega), ← pow_mul, show 16 = 2 ^ 4 by decide, ← pow_mul]
        congr 1; omega
      _ ≤ 2 ^ (n + 2).size.log2 := Nat.pow_le_pow_right (by decide) he
      _ ≤ _ := Nat.log2_self_le (size_pos n).ne'

/-- `logScale n` is always at least `1`. -/
theorem one_le_logScale (n : ℕ) : 1 ≤ logScale n := le_max_left ..

/-- For `n ≥ 3`, the natural-log scale `logScale n` is bounded above by the bit-length
`(n + 2).size`. -/
theorem logScale_le_size {n : ℕ} (hn : 3 ≤ n) : logScale n ≤ ((n + 2).size : ℝ) := by
  apply max_le
  · exact_mod_cast size_pos n
  · have h : (n : ℝ) ≤ (2 : ℝ) ^ (n + 2).size := by
      exact_mod_cast (show n ≤ 2 ^ (n + 2).size by have := Nat.lt_size_self (n + 2); omega)
    have he := Real.log_le_log (show (0 : ℝ) < n by exact_mod_cast (by omega : 0 < n)) h
    rw [Real.log_pow] at he
    exact he.trans ((mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ 1)
      (Nat.cast_nonneg _)).trans_eq (mul_one _))

/-- For `n ≥ 3`, `Real.log (n + 2)` exceeds `logScale n` by at most `Real.log 2`. -/
theorem log_add_two_le {n : ℕ} (hn : 3 ≤ n) : Real.log (n + 2 : ℝ) ≤ Real.log 2 + logScale n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.log_le_log (by linarith : 0 < (n : ℝ) + 2)
    (by linarith : (n : ℝ) + 2 ≤ 2 * n)
  rw [Real.log_mul (by norm_num) (by linarith)] at h
  exact h.trans (add_le_add_right (le_max_right ..) _)

/-- For `n ≥ 3`, the bit-length `(n + 2).size` is bounded above by `4 * logScale n`. -/
theorem size_le_logScale {n : ℕ} (hn : 3 ≤ n) : ((n + 2).size : ℝ) ≤ 4 * logScale n := by
  have hs := size_pos n
  have h : (2 : ℝ) ^ ((n + 2).size - 1) ≤ n + 2 := by
    exact_mod_cast (Nat.lt_size.mp (by omega : (n + 2).size - 1 < (n + 2).size))
  have he := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Nat.cast_sub (by omega), Nat.cast_one, sub_mul, one_mul] at he
  have hL := one_le_logScale n
  have hlog : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  -- Derive a contradiction if `(n + 2).size > 4 * logScale n` using `log 2 ≥ 1/2`.
  by_contra! hbig
  have ht := mul_lt_mul_of_pos_right hbig (Real.log_pos (by norm_num) : 0 < Real.log 2)
  have hprod := mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hlog)
  nlinarith only [ht, he, log_add_two_le hn, hL, hlog, hprod]

-- Upper bound on `log ((n + 2).size)` in terms of `swapP n + 1`, accounting for integer flooring.
private theorem log_size_le (n : ℕ) :
    Real.log ((n + 2).size : ℝ) ≤ (16 * ((swapP n : ℝ) + 1)) * Real.log 2 := by
  have hs : ((n + 2).size : ℝ) ≤ (2 : ℝ) ^ ((n + 2).size.log2 + 1) := by
    exact_mod_cast Nat.lt_log2_self.le
  have h := Real.log_le_log (show (0 : ℝ) < (n + 2).size by exact_mod_cast size_pos n) hs
  rw [Real.log_pow] at h
  have he : (n + 2).size.log2 + 1 ≤ 16 * (swapP n + 1) := by
    have := le_max_right 1 ((n + 2).size.log2 / 16)
    unfold swapP; omega
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast he) (Real.log_nonneg (by norm_num)))

/-- Lower bound on the integer walk exponent `swapP n` up to the single unit lost by flooring. -/
theorem swapP_lower (n : ℕ) :
    Real.log ((n + 2).size : ℝ) / (16 * Real.log 2) - 1 ≤ swapP n := by
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [log_size_le n]

/-- Amplification lower bound in terms of the bit-length `(n + 2).size`: the walk-repetition gain
`(32 / 31)^(2 * swapP n)` dominates `swapGainConst * ((n + 2).size)^swapGainPower`. -/
theorem swap_gain_lower_size (n : ℕ) : swapGainConst * ((n + 2).size : ℝ) ^ swapGainPower ≤
    (32 / 31 : ℝ) ^ (2 * swapP n) := by
  have hl := log_size_le n
  have hbase : 0 < Real.log (32 / 31 : ℝ) := Real.log_pos (by norm_num)
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : ℝ := (n + 2).size
  have hL : 0 < B := by dsimp [B]; exact_mod_cast size_pos n
  have he : Real.log B / (8 * Real.log 2) ≤ 2 * swapP n + 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    dsimp [B]; linarith only [hl]
  -- Compare logarithms to turn the additive exponent slack `+ 2` into `swapGainConst = (31/32)^2`.
  have hg : B ^ swapGainPower ≤ (32 / 31 : ℝ) ^ (2 * swapP n + 2) := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hL _) (by positivity)).mp
    rw [Real.log_rpow hL, Real.log_pow]
    push_cast
    unfold swapGainPower
    calc
      _ = Real.log B / (8 * Real.log 2) * Real.log (32 / 31 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he hbase.le
  calc
    _ ≤ swapGainConst * (32 / 31 : ℝ) ^ (2 * swapP n + 2) :=
      mul_le_mul_of_nonneg_left hg swapGainConst_pos.le
    _ = _ := by rw [pow_add, swapGainConst]; ring

/-- Amplification lower bound in terms of `logScale n` for all `n ≥ 3`:
`swapGainConst * (logScale n)^swapGainPower ≤ (32 / 31)^(2 * swapP n)`. -/
theorem swap_gain_lower {n : ℕ} (hn : 3 ≤ n) :
    swapGainConst * logScale n ^ swapGainPower ≤ (32 / 31 : ℝ) ^ (2 * swapP n) :=
  (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans (one_le_logScale n))
    (logScale_le_size hn) swapGainPower_pos.le) swapGainConst_pos.le).trans (swap_gain_lower_size n)

/-- Fourth-root upper bound on `swapL n` expressed directly in terms of `logScale n` for
`n ≥ 3`. -/
theorem swapL_le_logScale_root {n : ℕ} (hn : 3 ≤ n) :
    (swapL n : ℝ) ≤ max 16 ((4 * logScale n) ^ ((1 : ℝ) / 4)) :=
  (swapL_le_root n).trans (max_le_max_left _
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (size_le_logScale hn) (by norm_num)))

/-- Linear upper bound `swapL n ≤ 16 * logScale n` for `n ≥ 3`. -/
theorem swapL_le_logScale {n : ℕ} (hn : 3 ≤ n) : (swapL n : ℝ) ≤ 16 * logScale n := by
  apply (swapL_le_root n).trans (max_le (by linarith [one_le_logScale n]) ?_)
  exact (Real.rpow_le_self_of_one_le (by exact_mod_cast size_pos n) (by norm_num)).trans
    ((size_le_logScale hn).trans (by linarith [one_le_logScale n]))

/-- Linear upper bound `swapD n ≤ 17 * logScale n` on the binary-field extension degree for
`n ≥ 3`. -/
theorem swapD_le_logScale {n : ℕ} (hn : 3 ≤ n) : (swapD n : ℝ) ≤ 17 * logScale n := by
  have hp : swapP n ≤ (n + 2).size := max_le (size_pos n)
    ((Nat.div_le_self _ _).trans (Nat.log2_le_self _))
  have hp' : (swapP n : ℝ) ≤ (n + 2).size := by exact_mod_cast hp
  unfold swapD
  push_cast
  linarith only [hp', size_le_logScale hn, one_le_logScale n]

/-- Coarse bound `Real.log (n + 2) ≤ 2 * logScale n` for `n ≥ 3`. -/
theorem log_add_two_le_twice {n : ℕ} (hn : 3 ≤ n) : Real.log (n + 2 : ℝ) ≤ 2 * logScale n :=
  (log_add_two_le hn).trans (by linarith only [one_le_logScale n, Real.log_two_lt_d9])

/-- Monotonicity bound `Real.log (logScale n) ≤ max 1 (Real.log (logScale n))`. -/
theorem log_logScale_le_max (n : ℕ) : Real.log (logScale n) ≤ max 1 (Real.log (logScale n)) :=
  le_max_right ..

/-- Translate any quadratic estimate `C * (logScale n)^2` into an exponential-in-`log log n` upper
bound `2 ^ (2 * (max 1 C + 2) * max 1 (log (logScale n)))` matching the target rate envelope. -/
theorem quadratic_le_exp_logLog (C : ℝ) (n : ℕ) : C * logScale n ^ 2 ≤
    (2 : ℝ) ^ ((2 * (max 1 C + 2)) * max 1 (Real.log (logScale n))) := by
  let B := max 1 C
  let LL := max 1 (Real.log (logScale n))
  have hB : 1 ≤ B := le_max_left ..
  have hLL : 1 ≤ LL := le_max_left ..
  have hL : 0 < logScale n := zero_lt_one.trans_le (one_le_logScale n)
  apply (mul_le_mul_of_nonneg_right (le_max_right 1 C) (sq_nonneg _)).trans
  apply (Real.log_le_log_iff (mul_pos (zero_lt_one.trans_le hB) (sq_pos_of_pos hL))
    (Real.rpow_pos_of_pos (by norm_num) _)).mp
  rw [Real.log_mul (zero_lt_one.trans_le hB).ne' (sq_pos_of_pos hL).ne', Real.log_pow,
    Real.log_rpow (by norm_num)]
  change Real.log B + (2 : ℕ) * Real.log (logScale n) ≤ 2 * (B + 2) * LL * Real.log 2
  have hlog : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * (B + 2) * LL by positivity)
  have hb' := mul_le_mul_of_nonneg_left hLL (zero_le_one.trans hB)
  have hl' : Real.log (logScale n) ≤ LL := le_max_right ..
  norm_num only [Nat.cast_ofNat]
  calc
    _ ≤ B + 2 * LL := by linarith only [hl', Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hB)]
    _ ≤ 2 * (B + 2) * LL * (1 / 2) := by linarith only [hb']
    _ ≤ _ := h

end CombinatorialSoundness.SwapSampler

end
