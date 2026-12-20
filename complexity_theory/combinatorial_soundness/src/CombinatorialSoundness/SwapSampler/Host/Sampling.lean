/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.SwapSampler.Host.Walk
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lazy-walk share sampling and Chebyshev variance bound

This module counts length-`p` lazy walks whose endpoints lie in a sparse set of missing
addresses `T ⊆ Fin (s * s)`. A walk may visit `T` en route without losing its lane. A
second-moment bound controls the fraction of sources with too many missing lanes.

## Role in the argument

For each source `v`, at least three quarters of its `16 ^ p` lanes must end outside `T` for
`v` to be accessible. On an honest codeword these lanes suffice for erasure recovery. For a
dishonest state the proof uses the readout equations on those lanes, not an assumption that
they form a codeword. Here we use `lazyWalk_iterate_l2` from `SwapSampler.Host.Walk` to bound
the fraction of `inaccessible` vertices when `setDensity T ≤ 1 / 8`. The witness argument in
`SwapSampler.Host.Soundness` uses this bound (`sampler_variance_bound_le`).

## Mathematical model and key estimates

- `setIndicator T` and `setDensity T = T.card / n`: real-valued indicator and normalized density
  of a finite subset `T ⊆ Fin n`. Centering `g = setIndicator T - setDensity T` produces a
  mean-zero vector (`centered_indicator_sum`) of squared L² norm
  `n * setDensity T * (1 - setDensity T)` (`centered_indicator_norm`).
- `accessible s hs p T v` and `inaccessible s hs p T`: a vertex `v` is accessible if at least
  `16 ^ p - 16 ^ p / 4` of its `16 ^ p` walk words land outside `T`, equivalently if at most
  `16 ^ p / 4` land in `T` (`accessible_iff`).
- **Second-moment (Chebyshev) bound**: for `p > 0`, `4` divides `16 ^ p`, so every inaccessible
  vertex has `(lazyWalk)^[p] (setIndicator T) v > 1 / 4` (`inaccessible_quarter`). When
  `setDensity T ≤ 1 / 8`, shifting by the constant `setDensity T` (`lazyWalk_iterate_sub_const`)
  forces `((lazyWalk)^[p] g v)^2 ≥ 1 / 64` on `inaccessible`, so comparing against
  `lazyWalk_iterate_l2` gives
  `setDensity (inaccessible s hs p T) ≤ 64 * (31 / 32)^(2 * p) * setDensity T * (1 - setDensity T)`
  (`sampler_variance_bound`) and its simplified form without the `1 - setDensity T` factor
  (`sampler_variance_bound_le`).

## Main declarations

- `setIndicator`, `setDensity`: indicator function and density of a subset of `Fin n`.
- `lazyWalk_count`: probability that the endpoint after `p` steps of `lazyWalk` lies in `T`.
- `accessible`, `inaccessible`, `mem_inaccessible`, `accessible_iff`: three-quarter lane
  availability predicate and its complementary failure set.
- `centered_indicator_sum`, `centered_indicator_norm`: mean and squared L² norm of the
  centered indicator.
- `sampler_variance_bound`, `sampler_variance_bound_le`: exponential decay bounds on the density
  of inaccessible vertices.
-/

public section

namespace CombinatorialSoundness.SwapSampler

noncomputable section

variable {s : ℕ} (hs : 0 < s)

/-- Real-valued `0`–`1` indicator function of a finite subset `T ⊆ Fin n`. -/
@[expose] def setIndicator {n : ℕ} (T : Finset (Fin n)) (v : Fin n) : ℝ :=
  if v ∈ T then 1 else 0

/-- Normalized density `T.card / n` of a finite subset `T ⊆ Fin n`. -/
@[expose] def setDensity {n : ℕ} (T : Finset (Fin n)) : ℝ := T.card / n

/-- The `p`-step lazy walk applied to `setIndicator T` equals the fraction of the `16 ^ p` walk
words from `v` that terminate in `T`. -/
theorem lazyWalk_count (p : ℕ) (T : Finset (Fin (s * s))) (v : Fin (s * s)) :
    (lazyWalk s hs)^[p] (setIndicator T) v =
      ((Finset.univ.filter fun w : Fin (16 ^ p) ↦ walkFin s hs p w.val v ∈ T).card : ℝ) /
        16 ^ p := by
  rw [lazyWalk_iterate_words]
  simp only [setIndicator, Finset.sum_boole]

/-- Decoder lane-availability threshold: vertex `v` is accessible relative to missing set `T`
when at least `16 ^ p - 16 ^ p / 4` of the `16 ^ p` walk words from `v` land outside `T`
(counted with word multiplicity). -/
@[expose] def accessible (s : ℕ) (hs : 0 < s) (p : ℕ) (T : Finset (Fin (s * s)))
    (v : Fin (s * s)) : Prop :=
  16 ^ p - 16 ^ p / 4 ≤ (Finset.univ.filter fun w : Fin (16 ^ p) ↦ walkFin s hs p w.val v ∉ T).card

/-- Finite set of vertices in `Fin (s * s)` that fail the `accessible` lane threshold relative to
missing set `T`. -/
@[expose] def inaccessible (s : ℕ) (hs : 0 < s) (p : ℕ) (T : Finset (Fin (s * s))) :
    Finset (Fin (s * s)) := by
  classical exact Finset.univ.filter fun v ↦ ¬ accessible s hs p T v

/-- Membership characterization of `inaccessible` as failure of `accessible`. -/
theorem mem_inaccessible (p : ℕ) (T : Finset (Fin (s * s))) (v : Fin (s * s)) :
    v ∈ inaccessible s hs p T ↔ ¬ accessible s hs p T v := by simp [inaccessible]

/-- Complementary characterization of `accessible`: at most `16 ^ p / 4` walk words from `v`
hit the missing set `T`. -/
theorem accessible_iff (p : ℕ) (T : Finset (Fin (s * s))) (v : Fin (s * s)) :
    accessible s hs p T v ↔
      (Finset.univ.filter fun w : Fin (16 ^ p) ↦ walkFin s hs p w.val v ∈ T).card ≤ 16 ^ p / 4 := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun w : Fin (16 ^ p) ↦ walkFin s hs p w.val v ∈ T)
  rw [Finset.card_univ, Fintype.card_fin] at h
  unfold accessible
  omega

/-- The sum of `setIndicator T` over `Fin n` equals the cardinality of `T`. -/
theorem sum_setIndicator {n : ℕ} (T : Finset (Fin n)) : ∑ v, setIndicator T v = T.card := by
  simp [setIndicator]

-- Clearing the denominator in `setDensity` for nonempty `Fin n`.
private theorem density_mul {n : ℕ} (hn : 0 < n) (T : Finset (Fin n)) :
    (n : ℝ) * setDensity T = T.card := by
  unfold setDensity
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- Subtracting `setDensity T` from `setIndicator T` yields a mean-zero function on `Fin n`. -/
theorem centered_indicator_sum {n : ℕ} (hn : 0 < n) (T : Finset (Fin n)) :
    ∑ v, (setIndicator T v - setDensity T) = 0 := by
  simp [Finset.sum_sub_distrib, sum_setIndicator, density_mul hn]

/-- Exact squared L² norm `n * μ * (1 - μ)` of the centered indicator `setIndicator T - μ`,
where `μ = setDensity T`. -/
theorem centered_indicator_norm {n : ℕ} (hn : 0 < n) (T : Finset (Fin n)) :
    ∑ v, (setIndicator T v - setDensity T) ^ 2 = n * setDensity T * (1 - setDensity T) := by
  let t := setDensity T
  have h (v) : (setIndicator T v - t) ^ 2 = (1 - 2 * t) * setIndicator T v + t ^ 2 := by
    by_cases hv : v ∈ T <;> simp [setIndicator, hv]
    ring
  change (∑ v, (setIndicator T v - t) ^ 2) = _
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_setIndicator, ← density_mul hn]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [t]
  ring

/-- Because `lazyWalk` fixes constants, iterating it `p` times commutes with subtracting a
constant `c`. -/
theorem lazyWalk_iterate_sub_const (p : ℕ) (g : Fin (s * s) → ℝ) (c : ℝ) :
    (lazyWalk s hs)^[p] (fun v ↦ g v - c) = fun v ↦ (lazyWalk s hs)^[p] g v - c := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext v
    simp [lazyWalk, Finset.sum_sub_distrib, sub_div]

/-- For `p > 0`, a lazy walk from an inaccessible vertex ends in `T` after `p` steps with
probability strictly greater than `1 / 4`. -/
theorem inaccessible_quarter {p : ℕ} (hp : 0 < p) (T : Finset (Fin (s * s))) (v : Fin (s * s))
    (hv : v ∈ inaccessible s hs p T) : (1 / 4 : ℝ) < (lazyWalk s hs)^[p] (setIndicator T) v := by
  let m := (Finset.univ.filter fun w : Fin (16 ^ p) ↦ walkFin s hs p w.val v ∈ T).card
  have hm : 16 ^ p / 4 < m := lt_of_not_ge <|
    ((mem_inaccessible hs p T v).mp hv) ∘ (accessible_iff hs p T v).mpr
  -- Since `p > 0`, `4` divides `16 ^ p`, so integer division `16 ^ p / 4` is exact.
  have hd : 4 ∣ 16 ^ p := (by decide : 4 ∣ 16).trans (dvd_pow_self 16 hp.ne')
  have he : ((16 ^ p / 4 : ℕ) : ℝ) * 4 = (16 : ℝ) ^ p := by exact_mod_cast Nat.div_mul_cancel hd
  have hr : ((16 ^ p / 4 : ℕ) : ℝ) < m := by exact_mod_cast hm
  rw [lazyWalk_count, lt_div_iff₀ (by positivity)]
  change 1 / 4 * (16 : ℝ) ^ p < m
  linarith

/-- Sampler second-moment bound: whenever `setDensity T ≤ 1 / 8`, the fraction of vertices
inaccessible via length-`p` lazy walks is at most
`64 * (31 / 32)^(2 * p) * setDensity T * (1 - setDensity T)`. -/
theorem sampler_variance_bound {p : ℕ} (hp : 0 < p) (T : Finset (Fin (s * s)))
    (ht : setDensity T ≤ 1 / 8) :
    setDensity (inaccessible s hs p T) ≤
      64 * (31 / 32 : ℝ) ^ (2 * p) * setDensity T * (1 - setDensity T) := by
  let I := inaccessible s hs p T
  let g := fun v ↦ setIndicator T v - setDensity T
  let y := (lazyWalk s hs)^[p] g
  have hn := Nat.mul_pos hs hs
  -- On every inaccessible vertex, `y v ≥ 1 / 4 - 1 / 8 = 1 / 8`, so `(y v)^2 ≥ 1 / 64`.
  have hpt (v) : (1 / 64 : ℝ) * setIndicator I v ≤ (y v) ^ 2 := by
    by_cases hv : v ∈ I
    · have hq := inaccessible_quarter hs hp T v hv
      have hy : y v = (lazyWalk s hs)^[p] (setIndicator T) v - setDensity T :=
        congrFun (lazyWalk_iterate_sub_const hs p (setIndicator T) (setDensity T)) v
      have h : (1 / 8 : ℝ) ≤ y v := by linarith
      simp only [setIndicator, ite_eq_left hv, mul_one]
      nlinarith only [h, sq_nonneg (y v - 1 / 8)]
    · simpa only [setIndicator, ite_eq_right hv, mul_zero] using sq_nonneg (y v)
  have hlo := Finset.sum_le_sum (s := Finset.univ) (fun v _ ↦ hpt v)
  rw [← Finset.mul_sum, sum_setIndicator] at hlo
  have hhi := lazyWalk_iterate_l2 hs p g (centered_indicator_sum hn T)
  change ∑ v, (y v) ^ 2 ≤
    (31 / 32 : ℝ) ^ (2 * p) * ∑ v, (setIndicator T v - setDensity T) ^ 2 at hhi
  rw [centered_indicator_norm hn] at hhi
  change (I.card : ℝ) / ↑(s * s) ≤ _
  apply (div_le_iff₀ (by exact_mod_cast hn)).mpr
  linarith only [hlo.trans hhi]

/-- Simplified sampler variance bound dropping the `1 - setDensity T ≤ 1` factor:
`setDensity (inaccessible s hs p T) ≤ 64 * (31 / 32)^(2 * p) * setDensity T`. -/
theorem sampler_variance_bound_le {p : ℕ} (hp : 0 < p) (T : Finset (Fin (s * s)))
    (ht : setDensity T ≤ 1 / 8) :
    setDensity (inaccessible s hs p T) ≤ 64 * (31 / 32 : ℝ) ^ (2 * p) * setDensity T := by
  apply (sampler_variance_bound hs hp T ht).trans
  have ht₀ : 0 ≤ setDensity T := by unfold setDensity; positivity
  exact mul_le_of_le_one_right (by positivity) (by linarith)

end

end CombinatorialSoundness.SwapSampler

end
