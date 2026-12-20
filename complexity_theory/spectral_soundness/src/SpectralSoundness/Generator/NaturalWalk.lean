/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Input
import SpectralSoundness.Amplification.Budget
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring

/-!
# Natural packet counts from the numbered walk

The adjacency counts labels, not just distinct destinations. For length i the entries
of its i-th power count paths. Padding the unused G − i steps with arbitrary labels
puts all positive lengths on the common denominator G d^G. The same computation thus
serves as an integer specification for the generator and as a bridge to the packet plan.

* `walkAdjacency` puts the square's multiplicities in packet address order.
* `weightedCounts` adds the positive powers, without any division or rounding.
* `walkCounts_eq_slotCount` identifies the result with the plan at every address.
* `cast_squareCounts` clears the two-step law used to price unordered pairs.
-/

public section

namespace SpectralSoundness.Generator

open Finset Input Schedule

/-- An integer table with one row and one column per padded site. -/
abbrev CountMatrix (N : ℕ) := Matrix (Fin N) (Fin N) ℕ

/-- Unused steps are free labels, not additional transitions of the endpoint. -/
@[expose] def weightedCounts {N : ℕ} (A : CountMatrix N) (d G : ℕ) : CountMatrix N :=
  Matrix.of fun x y ↦ ∑ i ∈ range G, d ^ (G - (i + 1)) * (A ^ (i + 1)) x y

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n)

/-- Read both endpoints through the inverse numbering, retaining loop and label repeats. -/
@[expose] def walkAdjacency : CountMatrix (activeSide H ^ 2) :=
  Matrix.of fun x y ↦ (walkGraph H).multiplicity (degree k Δ)
    ((squareIndex H).symm x) ((squareIndex H).symm y)

/-- Count candidate co-support tests inside the adjacency pass. Each membership
lookup builds a neighborhood; a diagonal query can build it again to count padding.
This counts tests, not the cost of scanning the input rows within one test. -/
@[expose] def adjacencySupportTests : ℕ :=
  ∑ x : Fin (activeSide H ^ 2), ∑ y : Fin (activeSide H ^ 2),
    (Fintype.card (SquareVertex H) + if x = y then Fintype.card (SquareVertex H) else 0)

/-- Even allowing the diagonal rebuild, only a cubic number of support tests is needed. -/
theorem adjacencySupportTests_eq :
    adjacencySupportTests H = (activeSide H ^ 2) ^ 3 + (activeSide H ^ 2) ^ 2 := by
  have hc := (Fintype.card_congr (squareIndex H)).trans (Fintype.card_fin _)
  simp only [adjacencySupportTests, hc, sum_add_distrib, sum_ite_eq, mem_univ, ite_true,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- One factor of the padded degree clears one transition. -/
theorem cast_walkAdjacency (x y : Fin (activeSide H ^ 2)) :
    (walkAdjacency H x y : ℝ) = degree k Δ * transition H x y :=
  ((walkGraph H).mul_kernel (degree_bound k Δ) _ _).symm

/-- Path multiplicities include all choices of edge labels at every step. -/
theorem cast_walkAdjacency_pow (i : ℕ) (x y : Fin (activeSide H ^ 2)) :
    ((walkAdjacency H ^ i) x y : ℝ) = (degree k Δ : ℝ) ^ i * (transition H ^ i) x y := by
  have ha : (walkAdjacency H).map (Nat.castRingHom ℝ) = (degree k Δ : ℝ) • transition H :=
    Matrix.ext fun u v ↦ cast_walkAdjacency H u v
  change ((walkAdjacency H ^ i).map (Nat.castRingHom ℝ)) x y = _
  rw [Matrix.map_pow, ha, smul_pow, Matrix.smul_apply, smul_eq_mul]

variable (j : ℕ)

/-- Slot table at the dyadic gain, with only natural arithmetic in its definition. -/
@[expose] def walkCounts : CountMatrix (activeSide H ^ 2) :=
  weightedCounts (walkAdjacency H) (degree k Δ) (2 ^ j)

/-- Every term of the average has the same denominator after padding. -/
theorem cast_walkCounts (x y : Fin (activeSide H ^ 2)) :
    (walkCounts H j x y : ℝ) = fieldSize k Δ j * walkLaw H j x y := by
  rw [walkCounts, weightedCounts, Matrix.of_apply, Nat.cast_sum, walkLaw,
    Walk.cesaro_apply, fieldSize_eq, Nat.cast_mul, Nat.cast_pow (degree k Δ)]
  -- Cancel the uniform length factor before comparing the individual terms.
  have hg : (↑(2 ^ j : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.two_pow_pos j)).ne'
  rw [mul_comm (↑(2 ^ j : ℕ) : ℝ), mul_assoc, ← mul_assoc (↑(2 ^ j : ℕ) : ℝ),
    mul_inv_cancel₀ hg, one_mul, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [Nat.cast_mul, Nat.cast_pow, cast_walkAdjacency_pow, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel (mem_range.mp hi)]

/-- The integer generator sends exactly the packets of the physical plan, entry by entry. -/
theorem walkCounts_eq_slotCount (x y : Fin (activeSide H ^ 2)) :
    walkCounts H j x y = slotCount H j x y :=
  Nat.cast_injective (R := ℝ) ((cast_walkCounts H j x y).trans (slotCount_eq H j x y).symm)

/-- The number of labels at one origin bounds any individual entry. -/
theorem walkCounts_le (x y : Fin (activeSide H ^ 2)) :
    walkCounts H j x y ≤ fieldSize k Δ j := by
  rw [walkCounts_eq_slotCount, ← sum_slotCount H j x]
  exact single_le_sum (fun z _ ↦ Nat.zero_le (slotCount H j x z)) (mem_univ y)

/-- Natural pair multiplicities before sorting the two destinations. -/
@[expose] def squareCounts : CountMatrix (activeSide H ^ 2) :=
  walkCounts H j * walkCounts H j

/-- The product table clears the square of the averaged law by the squared field size. -/
theorem cast_squareCounts (x y : Fin (activeSide H ^ 2)) :
    (squareCounts H j x y : ℝ) =
      (fieldSize k Δ j : ℝ) ^ 2 * (walkLaw H j * walkLaw H j) x y := by
  rw [squareCounts, Matrix.mul_apply, Nat.cast_sum, Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [Nat.cast_mul, cast_walkCounts, cast_walkCounts, sq, mul_mul_mul_comm]

/-- Squaring gives exactly one ordered pair of labels per unit of row mass. -/
theorem sum_squareCounts (x : Fin (activeSide H ^ 2)) :
    ∑ y, squareCounts H j x y = fieldSize k Δ j ^ 2 := by
  simp only [squareCounts, Matrix.mul_apply, walkCounts_eq_slotCount]
  rw [sum_comm]
  simp only [← mul_sum, sum_slotCount, ← sum_mul, sq]

/-- Pair multiplicities are bounded independently of the size of the square. -/
theorem squareCounts_le (x y : Fin (activeSide H ^ 2)) :
    squareCounts H j x y ≤ fieldSize k Δ j ^ 2 := by
  rw [← sum_squareCounts H j x]
  exact single_le_sum (fun z _ ↦ Nat.zero_le (squareCounts H j x z)) (mem_univ y)

/-- Support can be decided on integer entries, even for a repeated endpoint. -/
theorem squareCounts_pos_iff (x y : Fin (activeSide H ^ 2)) :
    0 < squareCounts H j x y ↔ 0 < (walkLaw H j * walkLaw H j) x y := by
  have hb : (0 : ℝ) < fieldSize k Δ j := Nat.cast_pos.mpr (Nat.two_pow_pos _)
  rw [← Nat.cast_pos (α := ℝ), cast_squareCounts, mul_pos_iff_of_pos_left (pow_pos hb _)]

end SpectralSoundness.Generator

end
