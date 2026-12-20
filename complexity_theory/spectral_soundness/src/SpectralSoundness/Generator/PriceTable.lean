/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.CountTable
public import SpectralSoundness.Walk.Enumeration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Enumerating and pricing the packet rows with natural arithmetic

A row address is a tagged pair of finite indices. First scan the full vertex rectangle,
then the endpoint square in the same row-major order. Retain the upper triangle,
including the diagonal, exactly where the integer square is positive. Enumeration
therefore needs neither a real comparison nor a sorting algorithm.

* `priceKeys_eq_rowIndex` proves that the two scans give the specified ordering.
* `priceTable` returns the count arrays and rows on the common grid 2 N J B².
  `priceTable_agrees` recovers the specified prices in that order.
* `priceTable_operations_le` includes the cubic count computation and the two scans.
  The charges measure integer operations and table visits, not a bit-machine runtime.
-/

public section

namespace SpectralSoundness.Generator

open Input Schedule

variable {N J : ℕ}

/-- A vertex and local index, or the two endpoints of a pair, in the specification order. -/
abbrev PriceKey (N J : ℕ) := (Fin N ×ₗ Fin J) ⊕ₗ (Fin N ×ₗ Fin N)

/-- Enumerate a rectangle by one counter, with its second coordinate varying fastest. -/
@[expose] def priceGrid (N J : ℕ) : List (Fin N ×ₗ Fin J) :=
  List.ofFn fun i : Fin (N * J) ↦ toLex (finProdFinEquiv.symm i)

/-- The counter visits the entire rectangle without padding the last row. -/
theorem length_priceGrid (N J : ℕ) : (priceGrid N J).length = N * J :=
  List.length_ofFn

-- A larger first coordinate already spans at least one full row of the rectangle.
private theorem lex_lt_of_counter_lt (p q : Fin N × Fin J)
    (h : finProdFinEquiv p < finProdFinEquiv q) : toLex p < toLex q := by
  change p.2.val + J * p.1.val < q.2.val + J * q.1.val at h
  rw [Prod.Lex.toLex_lt_toLex]
  rcases lt_trichotomy p.1 q.1 with h₁ | h₁ | h₁
  · exact Or.inl h₁
  · rw [h₁] at h
    exact Or.inr ⟨h₁, Nat.lt_of_add_lt_add_right h⟩
  · have hs := Nat.mul_le_mul_left J (show q.1.val + 1 ≤ p.1.val from h₁)
    rw [Nat.mul_add, Nat.mul_one] at hs
    omega

-- The same order argument serves both rectangular scans, including an empty grid.
private theorem pairwise_priceGrid (N J : ℕ) : (priceGrid N J).Pairwise (· < ·) := by
  apply List.pairwise_ofFn.mpr
  intro i j h
  apply lex_lt_of_counter_lt
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem mem_priceGrid (p : Fin N ×ₗ Fin J) : p ∈ priceGrid N J := by
  apply List.mem_ofFn.mpr
  exact ⟨finProdFinEquiv (ofLex p), by rw [Equiv.symm_apply_apply, toLex_ofLex]⟩

/-- Weak endpoint order retains loops. The other test consults just the natural square. -/
@[expose] def keepPair (C : CountMatrix N) (p : Fin N ×ₗ Fin N) : Bool :=
  decide ((ofLex p).1 ≤ (ofLex p).2 ∧ 0 < C (ofLex p).1 (ofLex p).2)

/-- Emit all vertex checks before the supported unordered pairs, with no dummy entries. -/
@[expose] def priceKeys (C : CountMatrix N) (J : ℕ) : List (PriceKey N J) :=
  (priceGrid N J).map (fun v ↦ toLex (.inl v)) ++
    ((priceGrid N N).filter (keepPair C)).map (fun p ↦ toLex (.inr p))

/-- Strict order excludes duplicate keys. The pair filter already fixed the orientation. -/
theorem pairwise_priceKeys (C : CountMatrix N) (J : ℕ) :
    (priceKeys C J).Pairwise (· < ·) := by
  apply List.pairwise_append.mpr
  refine ⟨(pairwise_priceGrid N J).map _ (fun _ _ h ↦ Sum.Lex.inl_lt_inl_iff.mpr h),
    ((pairwise_priceGrid N N).filter _).map _ (fun _ _ h ↦ Sum.Lex.inr_lt_inr_iff.mpr h), ?_⟩
  intro a ha b hb
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hb
  exact Sum.Lex.inl_lt_inr v p

/-- Filtering never increases the number of candidates visited by the two counters. -/
theorem length_priceKeys_le (C : CountMatrix N) (J : ℕ) :
    (priceKeys C J).length ≤ N * J + N ^ 2 := by
  rw [priceKeys, List.length_append, List.length_map, List.length_map, length_priceGrid, sq]
  exact Nat.add_le_add_left ((List.length_filter_le _ _).trans_eq (length_priceGrid N N)) _

/-- Common denominator of both families, without cancellation of individual fractions. -/
@[expose] def priceDenominator (N J B : ℕ) : ℕ := 2 * N * J * B ^ 2

/-- A vertex takes B² units. Pairs take J times their mass count per orientation. -/
@[expose] def priceNumerator (C : CountMatrix N) (B : ℕ) (key : PriceKey N J) : ℕ :=
  match ofLex key with
  | .inl _ => B ^ 2
  | .inr p =>
    let (x, y) := ofLex p
    (if x = y then 1 else 2) * J * C x y

/-- An emitted row keeps the address separate from its integer price. -/
structure PriceRow (N J : ℕ) where
  /-- Tag and ordered port or local-index data. -/
  key : PriceKey N J
  /-- Number of units on the common grid. -/
  numerator : ℕ

/-- The walk geometry and the rational price list share the same count computation. -/
structure PriceTable (N J : ℕ) where
  /-- Materialized arrays, available for later slot and support lookups. -/
  counts : CountTables N
  /-- Positive on the scheduled square, shared by every emitted row. -/
  denominator : ℕ
  /-- Vertex and pair checks in the packet enumeration order. -/
  rows : List (PriceRow N J)

/-- Attach a numerator to each emitted key, reusing the array that decided support. -/
@[expose] def buildPrices (T : CountTables N) (J B : ℕ) : PriceTable N J :=
  let C := T.pairs.matrix
  ⟨T, priceDenominator N J B, (priceKeys C J).map fun key ↦ ⟨key, priceNumerator C B key⟩⟩

/-- Retained table entries: both dense arrays and one record per emitted check. -/
@[expose] def PriceTable.entries (T : PriceTable N J) : ℕ :=
  T.counts.slots.entries + T.counts.pairs.entries + T.rows.length

/-- Charge one visit per candidate, two comparisons per pair, up to three scalar
operations per emitted price and four products for the denominator. -/
@[expose] def PriceTable.operations (T : PriceTable N J) : ℕ :=
  T.counts.operations + (priceGrid N J).length + 3 * (priceGrid N N).length +
    3 * T.rows.length + 4

/-- The materialized price list has at most one entry per visited candidate. -/
theorem length_buildPrices_rows_le (T : CountTables N) (J B : ℕ) :
    (buildPrices T J B).rows.length ≤ N * J + N ^ 2 := by
  rw [buildPrices, List.length_map]
  exact length_priceKeys_le _ _

/-- The two row scans and price arithmetic add only quadratic work to the table pass. -/
theorem buildPrices_operations_le (A : CountMatrix N) (d G J B : ℕ) :
    (buildPrices (countTables A d G) J B).operations ≤
      (2 * G + 2) * N ^ 3 + (2 * G + 9) * N ^ 2 + 4 * N * J + 4 := by
  rw [PriceTable.operations, length_priceGrid, length_priceGrid]
  have h := length_buildPrices_rows_le (countTables A d G) J B
  refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 3 h) _) 4).trans_eq ?_
  change (countTables A d G).operations + _ + _ + _ + _ = _
  rw [countTables_operations]
  ring

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n) (j : ℕ)

/-- Run the generator at the scheduled field size and number of vertex rows. -/
@[expose] def priceTable : PriceTable (activeSide H ^ 2) (Δ + 2) :=
  buildPrices (walkTables H j) (Δ + 2) (fieldSize k Δ j)

/-- The quoted unit is well-defined even when all original rows were scalar. -/
theorem priceTable_denominator_pos : 0 < (priceTable H j).denominator := by
  have hn := walkSites_pos H
  have hb : 0 < fieldSize k Δ j := Nat.two_pow_pos _
  change 0 < priceDenominator _ _ _
  unfold priceDenominator
  positivity

/-- Retaining both arrays and every priced row still takes only quadratic space in cells. -/
theorem priceTable_entries_le :
    (priceTable H j).entries ≤
      3 * (activeSide H ^ 2) ^ 2 + activeSide H ^ 2 * (Δ + 2) := by
  rw [PriceTable.entries, CountTable.entries_eq, CountTable.entries_eq, priceTable]
  refine (Nat.add_le_add_left (length_buildPrices_rows_le _ _ _) _).trans_eq ?_
  ring

/-- Count and price tables cost cubic work at fixed parameters with unit adjacency queries. -/
theorem priceTable_operations_le :
    (priceTable H j).operations ≤
      (2 * 2 ^ j + 2) * (activeSide H ^ 2) ^ 3 +
        (2 * 2 ^ j + 9) * (activeSide H ^ 2) ^ 2 + 4 * activeSide H ^ 2 * (Δ + 2) + 4 :=
  buildPrices_operations_le (walkAdjacency H) (degree k Δ) (2 ^ j) (Δ + 2) (fieldSize k Δ j)

/-- Adding the co-support tests inside the adjacency pass leaves the estimate cubic.
The cost of evaluating one co-support predicate on the supplied input is separate. -/
theorem priceTable_operations_add_supportTests_le :
    (priceTable H j).operations + adjacencySupportTests H ≤
      (2 * 2 ^ j + 3) * (activeSide H ^ 2) ^ 3 +
        (2 * 2 ^ j + 10) * (activeSide H ^ 2) ^ 2 + 4 * activeSide H ^ 2 * (Δ + 2) + 4 := by
  rw [adjacencySupportTests_eq]
  refine (Nat.add_le_add_right (priceTable_operations_le H j) _).trans_eq ?_
  ring

/-- Exactly the sorted positive pairs pass the test on the stored natural array. -/
theorem keepPair_walkTables_iff (p : Fin (activeSide H ^ 2) × Fin (activeSide H ^ 2)) :
    keepPair (walkTables H j).pairs.matrix (toLex p) = true ↔
      p.1 ≤ p.2 ∧ 0 < (walkLaw H j * walkLaw H j) p.1 p.2 := by
  rw [keepPair, walkTables_pairs, ofLex_toLex, decide_eq_true_eq, squareCounts_pos_iff]

-- The support test translates without any rounding, in both directions.
private theorem mem_priceKeys_iff (key : PriceKey (activeSide H ^ 2) J) :
    key ∈ priceKeys (squareCounts H j) J ↔
      ∃ r, Walk.rowKey (walkLaw H j) J r = key := by
  rw [priceKeys, List.mem_append]
  constructor
  · rintro (hv | hp)
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hv
      exact ⟨.inl (ofLex v), rfl⟩
    · obtain ⟨p, h, rfl⟩ := List.mem_map.mp hp
      have hh := of_decide_eq_true (List.mem_filter.mp h).2
      exact ⟨.inr ⟨ofLex p, hh.1, (squareCounts_pos_iff H j _ _).mp hh.2⟩, rfl⟩
  · rintro ⟨v | p, rfl⟩
    · exact Or.inl (List.mem_map.mpr ⟨toLex v, mem_priceGrid _, rfl⟩)
    · refine Or.inr (List.mem_map.mpr ⟨toLex p.val, List.mem_filter.mpr
        ⟨mem_priceGrid _, ?_⟩, rfl⟩)
      exact decide_eq_true ⟨p.property.1, (squareCounts_pos_iff H j _ _).mpr p.property.2⟩

/-- The complete address list is the specified enumeration, not just a permutation of it. -/
theorem priceKeys_eq_rowIndex (J : ℕ) :
    priceKeys (squareCounts H j) J =
      List.ofFn fun i ↦ Walk.rowKey (walkLaw H j) J (Walk.rowIndex (walkLaw H j) J i) := by
  apply (pairwise_priceKeys _ _).eq_of_mem_iff
  · apply List.pairwise_ofFn.mpr
    intro i i' h
    rwa [← Walk.rowIndex_symm_lt_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · intro key
    rw [List.mem_ofFn, mem_priceKeys_iff]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨(Walk.rowIndex _ _).symm r, by rw [Equiv.apply_symm_apply]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, rfl⟩

/-- Before any division, the stored rows are indexed by the exact specified checks. -/
theorem priceTable_rows_eq :
    (priceTable H j).rows = List.ofFn fun i ↦
      let key := Walk.rowKey (walkLaw H j) (Δ + 2) (Walk.rowIndex (walkLaw H j) (Δ + 2) i)
      ⟨key, priceNumerator (squareCounts H j) (fieldSize k Δ j) key⟩ := by
  simp only [priceTable, buildPrices, walkTables_pairs, priceKeys_eq_rowIndex,
    List.map_ofFn, Function.comp_def]

/-- Every stored numerator is bounded by the fixed price scale, independent of site count. -/
theorem priceTable_numerator_le (r : PriceRow (activeSide H ^ 2) (Δ + 2))
    (hr : r ∈ (priceTable H j).rows) :
    r.numerator ≤ 2 * (Δ + 2) * fieldSize k Δ j ^ 2 := by
  rw [priceTable, buildPrices, walkTables_pairs] at hr
  obtain ⟨key, _, rfl⟩ := List.mem_map.mp hr
  obtain ⟨v | p, rfl⟩ := toLex.surjective key
  · exact Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * (Δ + 2))
  · have hm : (if (ofLex p).1 = (ofLex p).2 then 1 else 2) ≤ 2 := by split <;> decide
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) (squareCounts_le H j _ _)

/-- Clearing every row by the same denominator gives its exact natural numerator.
Only the off-diagonal pair branch combines two orientations. -/
theorem cast_priceNumerator (r : Walk.PacketRow (walkLaw H j) (Δ + 2)) :
    (priceNumerator (squareCounts H j) (fieldSize k Δ j)
      (Walk.rowKey (walkLaw H j) (Δ + 2) r) : ℝ) =
    (↑(priceTable H j).denominator : ℝ) * Walk.rowPrice (walkLaw H j) (Δ + 2) r := by
  have hn : (↑(activeSide H ^ 2 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (walkSites_pos H)).ne'
  have hj : (↑(Δ + 2 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos _)).ne'
  cases r with
  | inl v =>
    change (↑(fieldSize k Δ j ^ 2 : ℕ) : ℝ) = ↑(priceDenominator _ _ _) * _
    rw [Walk.rowPrice, Fintype.card_fin, priceDenominator, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  | inr p =>
    change (↑((if p.val.1 = p.val.2 then 1 else 2) * (Δ + 2) *
      squareCounts H j p.val.1 p.val.2 : ℕ) : ℝ) = ↑(priceDenominator _ _ _) * _
    rw [Walk.rowPrice, Fintype.card_fin, priceDenominator]
    simp only [Nat.cast_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_ofNat, cast_squareCounts,
      Nat.cast_pow (fieldSize k Δ j)]
    field_simp

/-- The numerators use the entire grid once, without an extra normalization step. -/
theorem sum_priceTable_numerators :
    ((priceTable H j).rows.map PriceRow.numerator).sum = (priceTable H j).denominator := by
  apply Nat.cast_injective (R := ℝ)
  simp only [priceTable_rows_eq, List.map_ofFn, Function.comp_def, List.sum_ofFn, Nat.cast_sum,
    cast_priceNumerator, ← Finset.mul_sum,
    (Walk.rowIndex (walkLaw H j) (Δ + 2)).sum_comp (Walk.rowPrice (walkLaw H j) (Δ + 2)),
    sum_walkLaw_rowPrice, mul_one]

/-- Divide only in the correctness statement: emitted addresses and prices coincide
position by position with the real walk specification. -/
theorem priceTable_agrees :
    (priceTable H j).rows.map (fun r ↦
      (r.key, (r.numerator : ℝ) / (priceTable H j).denominator)) =
    List.ofFn fun i ↦
      let r := Walk.rowIndex (walkLaw H j) (Δ + 2) i
      (Walk.rowKey (walkLaw H j) (Δ + 2) r, Walk.rowPrice (walkLaw H j) (Δ + 2) r) := by
  have hd : (↑(priceTable H j).denominator : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (priceTable_denominator_pos H j)).ne'
  simp only [priceTable_rows_eq, List.map_ofFn, Function.comp_def,
    cast_priceNumerator, mul_div_cancel_left₀ _ hd]

end SpectralSoundness.Generator

end
