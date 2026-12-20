/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Expanders.AffineSquare.Bound
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.ZMod.ValMinAbs

/-!
# 2D Fourier proof of the affine-square expander bound

This module gives a self-contained, unconditional proof of `HLWAffineExpander`,
showing that the normalized adjacency operator of the degree-8 affine-square multigraph on
`ZMod (t + 1) × ZMod (t + 1)` has mean-zero Rayleigh quotient at most `15 / 16` for every
`t : ℕ`.

## Role in the argument

`hlwAffineExpander` discharges the host-graph spectral expansion input consumed by
`CombinatorialSoundness.SwapSampler.Host.Walk` (and transitively by the lazy-walk variance bound in
`Host.Sampling` and the giant-component bound in `Host.Component`), relying only on Lean's
standard foundational axioms.

## Proof outline

We use the weighted Fourier argument for the Margulis graph presented by Hoory, Linial and
Wigderson (*Expander Graphs and Their Applications*, Section 8). The estimates below give the
constants used here. Set `n = t + 1` and work on the cyclic frequency square
`Square n = ZMod n × ZMod n`:

1. **Symmetry reduction**: pair the eight affine steps into four forward bijections
   (`shearX 0`, `shearX 1`, `shearY 0`, `shearY 1`) and their four inverses, reducing the
   8-step quadratic form to `(forwardPair f (shearX 0) (shearX 1) + forwardPair f (shearY 0)
   (shearY 1)) / 4` (`eight_steps`).
2. **2D Fourier diagonalization of translations**: taking `fourier f` against `ZMod.stdAddChar`
   turns each shear-plus-shift pair into a dual shear `q` weighted by `1 + ZMod.stdAddChar (k z)`,
   whose modulus is `2 * cos (π * radius (k z) / n)` (`forward_pair_fourier`, `norm_one_add_char`).
3. **Asymmetric radius-biased AM–GM**: bound each cross term using `bias a b` taking values
   `4 / 5` (outward move), `1` (equal radius), and `5 / 4` (inward move), then reindex the far
   endpoints (`weighted_squares`, `collect_edges`, `forward_pair_bound`).
4. **Central-diamond split (`local_weight`)**: for every nonzero frequency `(x, y)`:
   - inside `2 * (a + b) < n` for radii `a, b`, the plus shear can cross `n / 2`, but for
     `b > 0` both `a + 2b` and `n - (a + 2b)` exceed `a`. Comparing both shear directions gives
     `pairWeight x y + pairWeight y x ≤ 73 / 20` (`pair_cast_inside`, `inner_weight`);
   - outside the open diamond (`n ≤ 2 * (radius x + radius y)`), the two phase angles sum to at
     least `π / 2`, forcing `phaseCos x + phaseCos y ≤ 17 / 12` (`outer_cos`), and multiplying
     by `pairWeight ≤ 5 / 2` gives `85 / 24 ≤ 73 / 20`.
5. **Parseval closure**: since `f` has mean zero, `fourier f (0, 0) = 0`, so summing over all
   frequencies via `parseval_energy` yields `(73 / 20) / 4 = 73 / 80 ≤ 15 / 16` (`forward_bound`,
   `hlwAffineExpander`).

## Main declarations

- `CombinatorialSoundness.Expanders.AffineSquare.hlwAffineExpander`: unconditional proof of
  `CombinatorialSoundness.HLWAffineExpander`.
-/

public section

namespace CombinatorialSoundness.Expanders.AffineSquare

open Finset
open scoped Real ComplexConjugate

variable {n : ℕ} [NeZero n]

-- Cyclic square vertex/frequency carrier `ZMod n × ZMod n`.
private abbrev Square (n : ℕ) := ZMod n × ZMod n

-- Lee distance of a residue from `0` in `ZMod n`, lying in `[0, n / 2]`.
private def radius (x : ZMod n) : ℕ := x.valMinAbs.natAbs

omit [NeZero n] in
private lemma radius_neg (x : ZMod n) : radius (-x) = radius x :=
  ZMod.natAbs_valMinAbs_neg x

private lemma radius_cast {a : ℕ} (h : a < n) :
    radius (a : ZMod n) = min a (n - a) := by
  rw [radius, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_cast_of_lt h]

private lemma cast_radius_sign (x : ZMod n) :
    (radius x : ZMod n) = x ∨ (radius x : ZMod n) = -x := by
  rw [radius, ZMod.natCast_natAbs_valMinAbs]
  split <;> simp

-- Asymmetric AM–GM weight penalizing inward moves (`5 / 4`) and rewarding outward moves (`4 / 5`).
private noncomputable def bias (a b : ℕ) : ℝ :=
  if a < b then 4 / 5 else if b < a then 5 / 4 else 1

private lemma bias_nonneg (a b : ℕ) : 0 ≤ bias a b := by
  unfold bias
  split_ifs <;> norm_num

private lemma bias_le (a b : ℕ) : bias a b ≤ 5 / 4 := by
  unfold bias
  split_ifs <;> norm_num

-- Asymmetric AM–GM inequality using reciprocal weights `bias a b` and `bias b a`.
private lemma weighted_squares (a b : ℕ) (u v : ℝ) :
    2 * u * v ≤ bias a b * u ^ 2 + bias b a * v ^ 2 := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp only [bias, h, h.asymm, ite_false, ite_true]
    nlinarith only [sq_nonneg (4 * u - 5 * v)]
  · simp only [bias, lt_irrefl, ite_false, one_mul]
    nlinarith only [sq_nonneg (u - v)]
  · simp only [bias, h, h.asymm, ite_false, ite_true]
    nlinarith only [sq_nonneg (5 * u - 4 * v)]

-- Combined bias weight at `x` from both dual shear neighbors `x - 2y` and `x + 2y`.
private noncomputable def pairWeight (x y : ZMod n) : ℝ :=
  bias (radius x) (radius (x - 2 * y)) + bias (radius x) (radius (x + 2 * y))

omit [NeZero n] in
private lemma pair_neg_left (x y : ZMod n) : pairWeight (-x) y = pairWeight x y := by
  simp only [pairWeight, radius_neg, show -x - 2 * y = -(x + 2 * y) by ring,
    show -x + 2 * y = -(x - 2 * y) by ring, add_comm]

omit [NeZero n] in
private lemma pair_neg_right (x y : ZMod n) : pairWeight x (-y) = pairWeight x y := by
  simp only [pairWeight, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]

-- Sign symmetry reduces `pairWeight x y` to nonnegative integer representatives `radius x`,
-- `radius y`.
private lemma pair_at_radii (x y : ZMod n) :
    pairWeight (radius x : ZMod n) (radius y) = pairWeight x y := by
  rcases cast_radius_sign x with h | h <;> rcases cast_radius_sign y with g | g <;>
    simp only [h, g, pair_neg_left, pair_neg_right]

omit [NeZero n] in
private lemma pair_nonneg (x y : ZMod n) : 0 ≤ pairWeight x y :=
  add_nonneg (bias_nonneg ..) (bias_nonneg ..)

omit [NeZero n] in
private lemma pair_le (x y : ZMod n) : pairWeight x y ≤ 5 / 2 := by
  unfold pairWeight
  linarith only [bias_le (radius x) (radius (x - 2 * y)), bias_le (radius x) (radius (x + 2 * y))]

-- Paired shear cost upper bound inside the open diamond, ordered by `a` versus `b`.
private noncomputable def innerBudget (a b : ℕ) : ℝ :=
  if a < b then 8 / 5 else if a = b then 9 / 5 else 41 / 20

-- Inside `2 * (a + b) < n`, `a + 2b < n` cannot wrap below `a`, forcing the plus-shear outward
-- whenever `b > 0` and splitting the minus-shear by trichotomy on `a` versus `b`.
private lemma pair_cast_inside (a b : ℕ) (h : 2 * (a + b) < n) (hab : 0 < a + b) :
    pairWeight (a : ZMod n) (b : ZMod n) ≤ innerBudget a b := by
  have ha : radius (a : ZMod n) = a := by rw [radius_cast (by omega)]; omega
  by_cases hb : b = 0
  · subst b
    norm_num [pairWeight, innerBudget, bias, ha, show a ≠ 0 by omega]
  have hp : a < radius ((a : ZMod n) + 2 * (b : ZMod n)) := by
    rw [show (a : ZMod n) + 2 * (b : ZMod n) = ((a + 2 * b : ℕ) : ZMod n) by push_cast; rfl,
      radius_cast (by omega)]
    omega
  unfold pairWeight
  rw [ha, show bias a (radius ((a : ZMod n) + 2 * (b : ZMod n))) = 4 / 5 by simp [bias, hp]]
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hm : a < radius ((a : ZMod n) - 2 * (b : ZMod n)) := by
      have he : (a : ZMod n) - 2 * (b : ZMod n) = -((2 * b - a : ℕ) : ZMod n) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [he, radius_neg, radius_cast (by omega)]
      omega
    norm_num [bias, innerBudget, hm, hlt]
  · rw [show (a : ZMod n) - 2 * (a : ZMod n) = -(a : ZMod n) by ring, radius_neg, ha]
    norm_num [bias, innerBudget]
  · have hu := bias_le a (radius ((a : ZMod n) - 2 * (b : ZMod n)))
    simp only [innerBudget, hgt.not_gt, hgt.ne', ite_false]
    linarith

-- Summing the complementary budgets gives `8 / 5 + 41 / 20 = 73 / 20` (and `18 / 5 ≤ 73 / 20`
-- on the diagonal `radius x = radius y`).
private lemma inner_weight (x y : ZMod n) (h : 2 * (radius x + radius y) < n)
    (hxy : 0 < radius x + radius y) : pairWeight x y + pairWeight y x ≤ 73 / 20 := by
  have hx := pair_cast_inside (n := n) (radius x) (radius y) h hxy
  have hy := pair_cast_inside (n := n) (radius y) (radius x) (by omega) (by omega)
  rw [pair_at_radii] at hx hy
  rcases lt_trichotomy (radius x) (radius y) with hl | he | hg
  · simp only [innerBudget, hl, hl.asymm, hl.ne', ite_true, ite_false] at hx hy
    linarith
  · simp only [innerBudget, he, lt_irrefl, ite_false, ite_true] at hx hy
    linarith
  · simp only [innerBudget, hg, hg.asymm, hg.ne', ite_true, ite_false] at hx hy
    linarith

-- Half-angle `π * radius k / n ∈ [0, π / 2]` whose cosine gives `‖1 + stdAddChar k‖ / 2`.
private noncomputable def phaseAngle (k : ZMod n) : ℝ := π * radius k / n

private noncomputable def phaseCos (k : ZMod n) : ℝ := Real.cos (phaseAngle k)

private lemma phaseAngle_mem (k : ZMod n) : 0 ≤ phaseAngle k ∧ phaseAngle k ≤ π / 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hk : 2 * radius k ≤ n := by have := ZMod.natAbs_valMinAbs_le k; unfold radius; omega
  have hk' : (2 : ℝ) * radius k ≤ n := by exact_mod_cast hk
  unfold phaseAngle
  refine ⟨by positivity, (div_le_iff₀ hn).2 ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hk' Real.pi_pos.le]

private lemma phaseCos_nonneg (k : ZMod n) : 0 ≤ phaseCos k := by
  obtain ⟨h, h'⟩ := phaseAngle_mem k
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith only [h, Real.pi_pos], h'⟩

-- Beyond the open diamond, `phaseAngle x + phaseAngle y ≥ π / 2`, so
-- `cos θ₁ + cos θ₂ ≤ cos θ₁ + sin θ₁ ≤ √2 < 17 / 12`.
private lemma outer_cos (x y : ZMod n) (h : n ≤ 2 * (radius x + radius y)) :
    phaseCos x + phaseCos y ≤ 17 / 12 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hh : (n : ℝ) ≤ 2 * ((radius x : ℝ) + radius y) := by exact_mod_cast h
  have hsum : π / 2 ≤ phaseAngle x + phaseAngle y := by
    rw [phaseAngle, phaseAngle, ← add_div, le_div_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi
    (sub_nonneg.mpr (phaseAngle_mem x).2)
    (show phaseAngle y ≤ π by linarith only [(phaseAngle_mem y).2, Real.pi_pos])
    (show π / 2 - phaseAngle x ≤ phaseAngle y by linarith only [hsum])
  rw [Real.cos_pi_div_two_sub] at hc
  suffices hh' : Real.cos (phaseAngle x) + Real.sin (phaseAngle x) ≤ 17 / 12 by
    unfold phaseCos
    linarith only [hh', hc]
  nlinarith only [Real.sin_sq_add_cos_sq (phaseAngle x),
    sq_nonneg (Real.cos (phaseAngle x) - Real.sin (phaseAngle x)),
    sq_nonneg (Real.cos (phaseAngle x) + Real.sin (phaseAngle x) - 3 / 2)]

-- Uniform pointwise frequency bound `73 / 20` on every nonzero frequency `(x, y)`:
-- inside the diamond use `phaseCos ≤ 1` and `inner_weight`; outside use `pairWeight ≤ 5 / 2`
-- and `outer_cos` (`5 / 2 * 17 / 12 = 85 / 24 ≤ 73 / 20`).
private lemma local_weight (x y : ZMod n) (hxy : (x, y) ≠ (0, 0)) :
    phaseCos x * pairWeight y x + phaseCos y * pairWeight x y ≤ 73 / 20 := by
  by_cases h : 2 * (radius x + radius y) < n
  · have hpos : 0 < radius x + radius y := by
      by_contra! hz
      have hx : radius x = 0 := by omega
      have hy : radius y = 0 := by omega
      simp only [radius, Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero] at hx hy
      exact hxy (by simp [hx, hy])
    have hu := inner_weight x y h hpos
    have hx := mul_le_mul_of_nonneg_right (Real.cos_le_one (phaseAngle x)) (pair_nonneg y x)
    have hy := mul_le_mul_of_nonneg_right (Real.cos_le_one (phaseAngle y)) (pair_nonneg x y)
    unfold phaseCos
    linarith only [hx, hy, hu]
  · have hu := outer_cos x y (by omega)
    have hx := mul_le_mul_of_nonneg_left (pair_le y x) (phaseCos_nonneg x)
    have hy := mul_le_mul_of_nonneg_left (pair_le x y) (phaseCos_nonneg y)
    linarith only [hx, hy, hu]

private lemma char_conj (k : ZMod n) :
    conj (ZMod.stdAddChar k) = ZMod.stdAddChar (-k) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

private lemma char_re (k : ZMod n) :
    (ZMod.stdAddChar k).re = Real.cos (2 * phaseAngle k) := by
  have he : (ZMod.stdAddChar (radius k : ZMod n)).re = Real.cos (2 * phaseAngle k) := by
    rw [← Int.cast_natCast, ZMod.stdAddChar_coe, ← Complex.exp_ofReal_mul_I_re]
    congr 2
    unfold phaseAngle
    push_cast
    ring
  rcases cast_radius_sign k with h | h
  · rwa [h] at he
  · rwa [h, ← char_conj, Complex.conj_re] at he

-- Half-angle identity `‖1 + exp (2π i k / n)‖ = 2 * cos (π * radius k / n)`.
private lemma norm_one_add_char (k : ZMod n) : ‖1 + ZMod.stdAddChar k‖ = 2 * phaseCos k := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (phaseCos_nonneg k))).mp
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_one, one_mul, Complex.conj_re,
    char_re, Real.cos_two_mul, ZMod.stdAddChar_apply, Circle.normSq_coe, phaseCos]
  ring

-- Standard bilinear pairing and unnormalized 2D discrete Fourier transform on `Square n`.
private def dot (z v : Square n) : ZMod n := z.1 * v.1 + z.2 * v.2

private noncomputable def fourier (f : Square n → ℝ) (z : Square n) : ℂ :=
  ∑ v, ZMod.stdAddChar (-dot z v) * (f v : ℂ)

private lemma fourier_zero (f : Square n → ℝ) (hf : ∑ v, f v = 0) : fourier f (0, 0) = 0 := by
  simp [fourier, dot, ← Complex.ofReal_sum, hf]

-- Character orthogonality on `Square n`.
private lemma orthogonal (u v : Square n) :
    ∑ z : Square n, ZMod.stdAddChar (dot z u - dot z v) =
      if u = v then (n : ℂ) ^ 2 else 0 := by
  have he (z : Square n) :
      dot z u - dot z v = z.1 * (u.1 - v.1) + z.2 * (u.2 - v.2) := by unfold dot; ring
  simp_rw [he, AddChar.map_add_eq_mul]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, ← sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n),
    ZMod.card, sub_eq_zero]
  by_cases hx : u.1 = v.1 <;> by_cases hy : u.2 = v.2 <;>
    simp [Prod.ext_iff, hx, hy, sq]

-- Complex Plancherel identity on `Square n`.
private lemma parseval (f g : Square n → ℝ) :
    ∑ z, conj (fourier f z) * fourier g z = (n : ℂ) ^ 2 * ↑(∑ v, f v * g v) := by
  have he (z u v : Square n) :
      ZMod.stdAddChar (dot z u) * (f u : ℂ) * (ZMod.stdAddChar (-dot z v) * (g v : ℂ)) =
        (f u : ℂ) * (g v : ℂ) * ZMod.stdAddChar (dot z u - dot z v) := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp only [fourier, map_sum, map_mul, char_conj, neg_neg, Complex.conj_ofReal, sum_mul,
    mul_sum, he]
  rw [sum_comm]
  apply Eq.trans (sum_congr rfl fun u _ ↦ sum_comm ..)
  simp_rw [← mul_sum, orthogonal]
  simp [mul_ite, mul_zero, Complex.ofReal_sum, Complex.ofReal_mul, mul_sum, mul_comm]

private lemma parseval_real (f g : Square n → ℝ) :
    (n : ℝ) ^ 2 * (∑ v, f v * g v) = ∑ z, (conj (fourier f z) * fourier g z).re := by
  have h := congrArg Complex.re (parseval f g)
  rw [Complex.re_sum] at h
  simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re] using h.symm

private lemma parseval_energy (f : Square n → ℝ) :
    ∑ z, ‖fourier f z‖ ^ 2 = (n : ℝ) ^ 2 * ∑ v, (f v) ^ 2 := by
  simpa only [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    ← sq] using (parseval_real f f).symm

private lemma fourier_add (f g : Square n → ℝ) (z : Square n) :
    fourier (fun v ↦ f v + g v) z = fourier f z + fourier g z := by
  simp only [fourier, Complex.ofReal_add, mul_add, sum_add_distrib]

-- Precomposing by an affine bijection `p` transports frequency `z` to its dual image `w` up to a
-- character phase `stdAddChar k`.
private lemma fourier_affine (f : Square n → ℝ) (p : Square n ≃ Square n) (z w : Square n)
    (k : ZMod n) (hp : ∀ v, dot z (p.symm v) = dot w v - k) :
    fourier (fun v ↦ f (p v)) z = ZMod.stdAddChar k * fourier f w := by
  unfold fourier
  rw [mul_sum]
  apply Fintype.sum_equiv p
  intro v
  have h := hp (p v)
  rw [p.symm_apply_apply] at h
  rw [h, neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, mul_assoc]

-- Correlation of `f` against an unshifted shear `p` and its unit-shifted counterpart `t`.
private noncomputable def forwardPair (f : Square n → ℝ) (p t : Square n ≃ Square n) : ℝ :=
  ∑ v, f v * (f (p v) + f (t v))

-- Combining `p` and `t` on the Fourier side factors out `1 + stdAddChar (k z)` at the shared
-- dual frequency `q z`.
private lemma forward_pair_fourier (f : Square n → ℝ) (p t q : Square n ≃ Square n)
    (k : Square n → ZMod n)
    (hp : ∀ z v, dot z (p.symm v) = dot (q z) v)
    (ht : ∀ z v, dot z (t.symm v) = dot (q z) v - k z) :
    (n : ℝ) ^ 2 * forwardPair f p t =
      ∑ z, (conj (fourier f z) * ((1 + ZMod.stdAddChar (k z)) * fourier f (q z))).re := by
  unfold forwardPair
  rw [parseval_real]
  apply sum_congr rfl
  intro z _
  have hp' := fourier_affine f p z (q z) 0 (by simpa only [sub_zero] using hp z)
  rw [AddChar.map_zero_eq_one, one_mul] at hp'
  rw [fourier_add, hp', fourier_affine f t z (q z) (k z) (ht z), add_mul, one_mul]

private lemma frequency_edge_bound (k : ZMod n) (a b : ℕ) (u v : ℂ) :
    (conj u * ((1 + ZMod.stdAddChar k) * v)).re ≤
      phaseCos k * (bias a b * ‖u‖ ^ 2 + bias b a * ‖v‖ ^ 2) := by
  calc
    _ ≤ ‖conj u * ((1 + ZMod.stdAddChar k) * v)‖ := Complex.re_le_norm _
    _ = phaseCos k * (2 * ‖u‖ * ‖v‖) := by
      rw [norm_mul, norm_mul, Complex.norm_conj, norm_one_add_char]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_squares a b ..) (phaseCos_nonneg k)

-- Reindex the far endpoints of the dual shear `q`; valid because the phase `c` depends only on
-- the coordinate preserved by `q`.
private lemma collect_edges {V : Type*} [Fintype V] (q : V ≃ V) (c u : V → ℝ) (r : V → ℕ)
    (hc : ∀ z, c (q z) = c z) :
    ∑ z, c z * (bias (r z) (r (q z)) * u z ^ 2 + bias (r (q z)) (r z) * u (q z) ^ 2) =
      ∑ z, c z * (bias (r z) (r (q z)) + bias (r z) (r (q.symm z))) * u z ^ 2 := by
  simp only [mul_add, add_mul, sum_add_distrib, ← mul_assoc]
  apply congrArg₂ (· + ·) rfl
  exact Fintype.sum_equiv q _ _ fun z ↦ by rw [hc, q.symm_apply_apply]

private lemma forward_pair_bound (f : Square n → ℝ) (p t q : Square n ≃ Square n)
    (k : Square n → ZMod n) (r : Square n → ℕ) (hk : ∀ z, k (q z) = k z)
    (hp : ∀ z v, dot z (p.symm v) = dot (q z) v)
    (ht : ∀ z v, dot z (t.symm v) = dot (q z) v - k z) :
    (n : ℝ) ^ 2 * forwardPair f p t ≤
      ∑ z, phaseCos (k z) * (bias (r z) (r (q z)) + bias (r z) (r (q.symm z))) *
        ‖fourier f z‖ ^ 2 := by
  rw [forward_pair_fourier f p t q k hp ht,
    ← collect_edges q (fun z ↦ phaseCos (k z)) (fun z ↦ ‖fourier f z‖) r (fun z ↦ by rw [hk])]
  exact sum_le_sum fun z _ ↦ frequency_edge_bound (k z) (r z) (r (q z)) ..

-- Horizontal and vertical affine shears on `Square n`, with shift parameter `d`.
private def shearX (d : ZMod n) : Square n ≃ Square n where
  toFun v := (v.1 + 2 * v.2 + d, v.2)
  invFun v := (v.1 - 2 * v.2 - d, v.2)
  left_inv := by rintro ⟨x, y⟩; dsimp; congr 1; ring
  right_inv := by rintro ⟨x, y⟩; dsimp; congr 1; ring

private def shearY (d : ZMod n) : Square n ≃ Square n where
  toFun v := (v.1, v.2 + 2 * v.1 + d)
  invFun v := (v.1, v.2 - 2 * v.1 - d)
  left_inv := by rintro ⟨x, y⟩; dsimp; congr 1; ring
  right_inv := by rintro ⟨x, y⟩; dsimp; congr 1; ring

omit [NeZero n] in
private lemma dot_shearX (d : ZMod n) (z v : Square n) :
    dot z ((shearX d).symm v) = dot ((shearY 0).symm z) v - d * z.1 := by
  dsimp [dot, shearX, shearY]
  ring

omit [NeZero n] in
private lemma dot_shearY (d : ZMod n) (z v : Square n) :
    dot z ((shearY d).symm v) = dot ((shearX 0).symm z) v - d * z.2 := by
  dsimp [dot, shearX, shearY]
  ring

-- Apply `forward_pair_bound` to the horizontal pair `(shearX 0, shearX 1)` (dual `(shearY 0)⁻¹`)
-- and the vertical pair `(shearY 0, shearY 1)` (dual `(shearX 0)⁻¹`).
private lemma horizontal_bound (f : Square n → ℝ) :
    (n : ℝ) ^ 2 * forwardPair f (shearX 0) (shearX 1) ≤
      ∑ z, phaseCos z.1 * pairWeight z.2 z.1 * ‖fourier f z‖ ^ 2 := by
  have h := forward_pair_bound f (shearX 0) (shearX 1) (shearY 0).symm Prod.fst
    (fun z ↦ radius z.2) (fun _ ↦ rfl)
    (fun z v ↦ by simpa only [zero_mul, sub_zero] using dot_shearX 0 z v)
    (fun z v ↦ by simpa only [one_mul] using dot_shearX 1 z v)
  simpa [shearY, pairWeight] using h

private lemma vertical_bound (f : Square n → ℝ) :
    (n : ℝ) ^ 2 * forwardPair f (shearY 0) (shearY 1) ≤
      ∑ z, phaseCos z.2 * pairWeight z.1 z.2 * ‖fourier f z‖ ^ 2 := by
  have h := forward_pair_bound f (shearY 0) (shearY 1) (shearX 0).symm Prod.snd
    (fun z ↦ radius z.1) (fun _ ↦ rfl)
    (fun z v ↦ by simpa only [zero_mul, sub_zero] using dot_shearY 0 z v)
    (fun z v ↦ by simpa only [one_mul] using dot_shearY 1 z v)
  simpa [shearX, pairWeight] using h

-- Sum the horizontal and vertical Fourier bounds; the zero frequency vanishes by mean-zero `f`
-- and every nonzero frequency satisfies `local_weight ≤ 73 / 20`.
private lemma forward_bound (f : Square n → ℝ) (hf : ∑ v, f v = 0) :
    forwardPair f (shearX 0) (shearX 1) + forwardPair f (shearY 0) (shearY 1) ≤
      73 / 20 * ∑ v, (f v) ^ 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hn)).mp
  rw [mul_add, mul_left_comm _ (73 / 20), ← parseval_energy]
  apply (add_le_add (horizontal_bound f) (vertical_bound f)).trans
  rw [← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro z _
  rw [← add_mul]
  by_cases hz : z = (0, 0)
  · simp [hz, fourier_zero f hf]
  · exact mul_le_mul_of_nonneg_right (local_weight z.1 z.2 hz) (sq_nonneg _)

-- Every bijection contributes equally with its inverse to the symmetric quadratic form.
private lemma inverse_correlation (f : Square n → ℝ) (p : Square n ≃ Square n) :
    ∑ v, f v * f (p.symm v) = ∑ v, f v * f (p v) := by
  apply Fintype.sum_equiv p.symm
  intro v
  rw [p.apply_symm_apply, mul_comm]

private lemma eight_steps (f : Square n → ℝ) (p q s t : Square n ≃ Square n) :
    (∑ v, f v * ((f (p v) + f (q v) + f (s v) + f (t v) +
      f (p.symm v) + f (q.symm v) + f (s.symm v) + f (t.symm v)) / 8)) =
      (forwardPair f p s + forwardPair f q t) / 4 := by
  simp only [← mul_div_assoc, ← sum_div, forwardPair, mul_add, sum_add_distrib, inverse_correlation]
  ring

/-- Unconditional 2D Fourier proof of `CombinatorialSoundness.HLWAffineExpander`: the normalized
degree-8 affine-square walk on `ZMod (t + 1) × ZMod (t + 1)` has mean-zero Rayleigh quotient at
most `73 / 80 ≤ 15 / 16` for every `t : ℕ`. -/
theorem hlwAffineExpander : CombinatorialSoundness.HLWAffineExpander := by
  intro t
  dsimp only
  intro f hf
  have he := eight_steps f (shearX 0) (shearY 0) (shearX 1) (shearY 1)
  have hb := forward_bound f hf
  calc
    _ = (forwardPair f (shearX 0) (shearX 1) + forwardPair f (shearY 0) (shearY 1)) / 4 := by
      rw [← he]
      apply sum_congr rfl
      intro v _
      simp [Fin.sum_univ_succ, shearX, shearY, add_assoc]
    _ ≤ _ := by linarith only [hb, sum_nonneg (s := univ) (fun v _ ↦ sq_nonneg (f v))]

end CombinatorialSoundness.Expanders.AffineSquare

end
