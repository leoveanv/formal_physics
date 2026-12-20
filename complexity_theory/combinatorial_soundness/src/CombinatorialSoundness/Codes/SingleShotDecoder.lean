/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Basic.Real.Basic

/-!
# Single-shot noisy-syndrome decoder for CSS codes

This module specifies a single-shot decoder for a binary CSS code pair `(hx, hz)` that contracts
reduced error weight linearly in the presence of syndrome measurement noise.

## Role in the argument

In the comparison corollary, `NiceQLTC` requires a polynomial-time decoder (`η = 0`) and a
bounded-depth circuit applying a correction with `η = 1 / 100`. Both bounds allow residual
error from syndrome noise. Neither decoder is a premise of the main swap-sampler theorem.

## Mathematical model

Given noisy `Z`- and `X`-syndromes `hz * x + u` and `hx * z + v`, the map `propose`
outputs candidate `X`- and `Z`-corrections. For each component separately, whenever the reduced
error weight (minimum Hamming weight modulo the same-type stabilizer row space) plus `α` times
the syndrome noise weight lies within radius `δ * n`, applying the proposed correction yields a
residual reduced error weight bounded by `η` times the initial reduced weight plus `γ` times
the syndrome noise weight.

## Main declarations

- `SingleShotDecoder`: noisy-syndrome CSS decoder with linear weight contraction.
-/

@[expose] public section

namespace CombinatorialSoundness

/-- Single-shot noisy-syndrome decoder for orthogonal binary CSS check matrices `hx`, `hz` on
`n > 0` qubits with parameters `α, δ, γ > 0` and contraction factor `0 ≤ η < 1`. Whenever
reduced error weight (modulo the same-type stabilizer row space) plus `α` times syndrome noise is
at most `δ * n`, applying `propose` reduces the residual reduced weight to at most `η` times
the initial reduced weight plus `γ` times the syndrome noise. -/
structure SingleShotDecoder {n rx rz : ℕ}
    (hx : Matrix (Fin rx) (Fin n) (ZMod 2)) (hz : Matrix (Fin rz) (Fin n) (ZMod 2))
    (α δ γ η : ℝ) where
  n_pos : 0 < n
  css : hx * hz.transpose = 0
  alpha_pos : 0 < α
  delta_pos : 0 < δ
  gamma_pos : 0 < γ
  eta_range : 0 ≤ η ∧ η < 1
  propose : (Fin rz → ZMod 2) → (Fin rx → ZMod 2) → (Fin n → ZMod 2) × (Fin n → ZMod 2)
  -- X-error contraction modulo the row space of `hx` under noisy Z-syndrome `hz * x + u`.
  robust_x : ∀ (x z : Fin n → ZMod 2) (u : Fin rz → ZMod 2) (v : Fin rx → ZMod 2),
    (Finset.univ.inf' Finset.univ_nonempty
      (fun a : Fin rx → ZMod 2 ↦
        hammingNorm (x + Matrix.mulVec (Matrix.transpose hx) a)) : ℝ) +
      α * hammingNorm u ≤ δ * n →
    (Finset.univ.inf' Finset.univ_nonempty
      (fun a : Fin rx → ZMod 2 ↦
        hammingNorm (x + (propose (hz.mulVec x + u) (hx.mulVec z + v)).1 +
          Matrix.mulVec (Matrix.transpose hx) a)) : ℝ) ≤
      η * (Finset.univ.inf' Finset.univ_nonempty
        (fun a : Fin rx → ZMod 2 ↦
          hammingNorm (x + Matrix.mulVec (Matrix.transpose hx) a))) +
        γ * hammingNorm u
  -- Z-error contraction modulo the row space of `hz` under noisy X-syndrome `hx * z + v`.
  robust_z : ∀ (x z : Fin n → ZMod 2) (u : Fin rz → ZMod 2) (v : Fin rx → ZMod 2),
    (Finset.univ.inf' Finset.univ_nonempty
      (fun a : Fin rz → ZMod 2 ↦
        hammingNorm (z + Matrix.mulVec (Matrix.transpose hz) a)) : ℝ) +
      α * hammingNorm v ≤ δ * n →
    (Finset.univ.inf' Finset.univ_nonempty
      (fun a : Fin rz → ZMod 2 ↦
        hammingNorm (z + (propose (hz.mulVec x + u) (hx.mulVec z + v)).2 +
          Matrix.mulVec (Matrix.transpose hz) a)) : ℝ) ≤
      η * (Finset.univ.inf' Finset.univ_nonempty
        (fun a : Fin rz → ZMod 2 ↦
          hammingNorm (z + Matrix.mulVec (Matrix.transpose hz) a))) +
        γ * hammingNorm v

end CombinatorialSoundness

end
