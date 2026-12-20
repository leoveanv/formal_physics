/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Walk.PathLaw
import Mathlib.Tactic.Ring

/-!
# Reversing the first half of a stationary walk

For a fixed split, symmetry turns the initial segment into a forward walk from the
split vertex, independent of the final segment conditional on that vertex. Averaging
over two lengths then produces a pair of independent draws from a Cesàro row.

* `cesaro` averages positive powers, and `pairDamage` evaluates an arbitrary ordered
  endpoint cost against two copies of a row.
* `cesaro_mean_eq` identifies the uniform mean with the normalized ordered pair cost
  for the square of the averaged matrix.
* `sum_stationarySum_split` pairs the damage function with a test function at the
  split. Both sides retain the counting measure on initial vertices and lengths.
-/

public section

open Finset Matrix

namespace SpectralSoundness.Walk

variable {V : Type} [Fintype V]

/-- Expected cost of an ordered pair drawn independently from the row at `x`. -/
@[expose] noncomputable def pairDamage (Q : Matrix V V ℝ) (D : V → V → ℝ) (x : V) : ℝ :=
  ∑ y, ∑ z, Q x y * Q x z * D y z

variable [DecidableEq V] {P : Matrix V V ℝ} {G : ℕ}

/-- The length is uniform on the positive integers from one through `G`. -/
@[expose] noncomputable def cesaro (P : Matrix V V ℝ) (G : ℕ) : Matrix V V ℝ :=
  (G : ℝ)⁻¹ • ∑ i ∈ range G, P ^ (i + 1)

/-- Evaluate the average one transition probability at a time. -/
theorem cesaro_apply (P : Matrix V V ℝ) (G : ℕ) (x y : V) :
    cesaro P G x y = (G : ℝ)⁻¹ * ∑ i ∈ range G, (P ^ (i + 1)) x y := by
  rw [cesaro, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]

/-- Reversibility with uniform weights persists under averaging over the length. -/
theorem cesaro_isSymm (hs : P.IsSymm) (G : ℕ) : (cesaro P G).IsSymm := by
  refine IsSymm.ext fun x y ↦ ?_
  rw [cesaro_apply, cesaro_apply]
  exact congrArg (_ * ·) (sum_congr rfl fun i _ ↦ (hs.pow (i + 1)).apply x y)

/-- The normalized pair mass includes both orientations and the diagonal, with only
one division by the vertex count. The cost need not be symmetric. -/
theorem cesaro_mean_eq (hs : P.IsSymm) (G : ℕ) (D : V → V → ℝ) :
    (∑ x, pairDamage (cesaro P G) D x) / Fintype.card V =
      (∑ y, ∑ z, ((cesaro P G) ^ 2) y z * D y z) / Fintype.card V := by
  congr 1
  unfold pairDamage
  rw [sum_comm, sq]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [Matrix.mul_apply, sum_mul]
  exact sum_congr rfl fun x _ ↦ by rw [(cesaro_isSymm hs G).apply y x]

/-- The two endpoint kernels at a fixed split. Only the segment before the split
needs to be reversed; its orientation is immaterial by symmetry. -/
theorem stationarySum_split (hs : P.IsSymm) (hr : ∀ x, ∑ y, P x y = 1)
    (i j : ℕ) (D : V → V → ℝ) (h : V → ℝ) :
    stationarySum P (i + j) (fun y w ↦ D y (w (i + j)) * h (w i)) =
      ∑ x, ∑ y, ∑ z, (P ^ i) x y * (P ^ j) x z * D y z * h x := by
  unfold stationarySum
  rw [sum_comm (s := (univ : Finset V)) (f := fun x y ↦
    ∑ z, (P ^ i) x y * (P ^ j) x z * D y z * h x)]
  refine sum_congr rfl fun y _ ↦ ?_
  refine (pathSum_two hr y i j 0 (fun x z ↦ D y z * h x)).trans ?_
  simp only [mulVec, dotProduct, mul_sum]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun z _ ↦ ?_
  rw [(hs.pow i).apply x y]
  ring

-- Clearing the length normalization separately keeps both kernels independent.
private theorem sum_pow_apply (P : Matrix V V ℝ) (hG : 0 < G) (x y : V) :
    (∑ i ∈ range G, (P ^ (i + 1)) x y) = (G : ℝ) * cesaro P G x y := by
  have h : (G : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  rw [cesaro_apply, mul_inv_cancel_left₀ h]

/-- Sum the split pairing over the full square of length choices. A pair of
zero-based indices represents lengths one larger, so the path has at least two steps. -/
theorem sum_stationarySum_split (hs : P.IsSymm) (hr : ∀ x, ∑ y, P x y = 1)
    (hG : 0 < G) (D : V → V → ℝ) (h : V → ℝ) :
    (∑ p ∈ range G ×ˢ range G,
      stationarySum P (p.1 + 1 + (p.2 + 1))
        (fun y w ↦ D y (w (p.1 + 1 + (p.2 + 1))) * h (w (p.1 + 1)))) =
      (G : ℝ) ^ 2 * ∑ x, pairDamage (cesaro P G) D x * h x := by
  simp only [stationarySum_split hs hr, pairDamage, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [sum_product]
  simp only [← sum_mul, ← mul_sum, sum_pow_apply P hG]
  ring

end SpectralSoundness.Walk

end
