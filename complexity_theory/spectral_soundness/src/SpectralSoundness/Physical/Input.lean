/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Plan
public import SpectralSoundness.Amplification.Alphabet
public import SpectralSoundness.Walk.Integration
public import SpectralSoundness.Reduction.RowColor
import Mathlib.Algebra.Order.Floor.Ring

/-!
# From the padded input to one packet plan

Each positive-arity input occurrence keeps its place in the retained list. Its ports
now address the square in row-major order. The packet allocation comes from the same
averaged walk used to price pairs. Taking the natural floor is exact: the common field
size clears every entry, including diagonal entries.

* `slotCount_eq` gives the exact equation between slot multiplicity and walk mass.
* `plan` fixes the binary field, evaluation points, qubit inclusion and coloring.
* `plan_proper` transfers support disjointness to all occurrences of a single color.
-/

public section

namespace SpectralSoundness.Input

open Schedule Physical

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n)

/-- Number of packets of one role sent from x to w. -/
@[expose] noncomputable def slotCount (j : ℕ) (x w : Fin (activeSide H ^ 2)) : ℕ :=
  ⌊(fieldSize k Δ j : ℝ) * walkLaw H j x w⌋₊

/-- Slot counts are exact, with no rounding loss at any supported endpoint. -/
theorem slotCount_eq (j : ℕ) (x w : Fin (activeSide H ^ 2)) :
    (slotCount H j x w : ℝ) = fieldSize k Δ j * walkLaw H j x w := by
  obtain ⟨a, ha⟩ := walkLaw_integral H j x w
  rw [slotCount, ha, Nat.floor_natCast]

/-- Every wire has a full set of slots in each role, across all destination sites. -/
theorem sum_slotCount (j : ℕ) (x : Fin (activeSide H ^ 2)) :
    ∑ w, slotCount H j x w = fieldSize k Δ j := by
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_sum]
  simp only [slotCount_eq, sum_fieldSize_mul_walkLaw]

/-- The same count holds at a fixed destination, summed over all source wires. -/
theorem sum_slotCount_column (j : ℕ) (w : Fin (activeSide H ^ 2)) :
    ∑ x, slotCount H j x w = fieldSize k Δ j := by
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_sum]
  simp only [slotCount_eq, sum_fieldSize_mul_walkLaw_column]

/-- A site in a surviving component contains a slot of each role of its source. -/
theorem slotCount_pos {j : ℕ} {x w : Fin (activeSide H ^ 2)}
    (hw : 0 < walkLaw H j x w) : 0 < slotCount H j x w := by
  apply (Nat.cast_pos (α := ℝ)).mp
  rw [slotCount_eq]
  exact mul_pos (Nat.cast_pos.mpr (Nat.two_pow_pos _)) hw

/-- The nonempty occurrence in position i, with precisely its original port order. -/
@[expose] noncomputable def logicalRow (i : Fin (nonemptyIndices H).length) :
    Row (activeSide H ^ 2) where
  arity := (H.arity ((nonemptyIndices H).get i)).val
  positive := (mem_nonemptyIndices H _).mp (List.get_mem ..)
  ports := walkPlace H ((nonemptyIndices H).get i)
  reject := retainedLiteral H i

/-- Data of the physical block. The uniform seed ranges over two field coordinates;
it is not extra input to the plan. -/
@[expose] noncomputable def plan (j : ℕ) :
    Plan (activeSide H ^ 2) (2 ^ j) (fieldSize k Δ j) (Δ + 1) (alphabet k Δ j)
      (Fin (nonemptyIndices H).length) where
  count := slotCount H j
  rowSum := sum_slotCount H j
  colSum := sum_slotCount_column H j
  index := index k Δ j
  qubit := qubit k Δ j
  slope := slopes k Δ j
  row := logicalRow H
  color i := rowColor H ((nonemptyIndices H).get i)

/-- The port range of each retained occurrence agrees with its declared walk support. -/
theorem mem_logicalRow_iff (i : Fin (nonemptyIndices H).length) (x : Fin (activeSide H ^ 2)) :
    x ∈ Set.range (logicalRow H i).ports ↔
      x ∈ walkSupport H ((nonemptyIndices H).get i) := by
  rw [walkSupport_eq_map]
  change x ∈ Set.range (walkPlace H _) ↔ _
  simp only [Set.mem_range, Finset.mem_map, Finset.mem_univ, true_and]

/-- Keeping repeated rows as distinct indices is essential here. Greedy coloring on
the original list still separates the supports after removing scalar occurrences. -/
theorem plan_proper (j : ℕ) : (plan H j).Proper := by
  intro i i' hne hc
  have hn := (List.nodup_iff_injective_get.mp (nonemptyIndices_nodup H)).ne hne
  have hdis := disjoint_walkSupport_of_rowColor_eq H hn hc
  exact Set.disjoint_left.mpr fun x hx hx' ↦
    Finset.disjoint_left.mp hdis ((mem_logicalRow_iff H i x).mp hx)
      ((mem_logicalRow_iff H i' x).mp hx')

end SpectralSoundness.Input

end
