/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.SupportScan
public import SpectralSoundness.Generator.PriceTable
public import Mathlib.Algebra.Polynomial.Eval.Degree
import SpectralSoundness.Amplification.Budget
import Mathlib.Tactic.GCongr

/-!
# Bit-weighted work of the typed graph generator

The port cache feeds both the forward greedy pass and the integer adjacency pass.
The latter feeds the dense power loop, square and sorted price scans. A common word
width covers original names, matrix indices, intermediate walk values and unreduced
rational prices. We bill a square of this width per scheduled operation, including
table visits, and count the bits of the resulting tables separately.

* `graphRun` shares the two caches and returns the specified colors and price table.
* `powerLoop_size_le` bounds all stages by the fixed label budget, not the site count.
* `graphWork_le` gives one natural polynomial for fixed locality, overlap and gain index.

This is an explicit work measure on typed data, not a compilation or a bit-RAM time
theorem for the graph algorithm. Only the dictionary producer has a bit-RAM clock.
No cost for interpreting literals or constructing the local packet tests is asserted.
-/

public section

namespace SpectralSoundness.Generator

open Input Schedule Finset

variable {Γ : LocalLiteralLanguage} {k Δ n M N J : ℕ} (H : InputHamiltonianSpec Γ k Δ n) (j : ℕ)

/-- Outputs of the graph phase, retaining the charges of the two discarded auxiliary tables. -/
structure GraphRun (M N Δ : ℕ) where
  /-- One greedy color per original position, including scalar positions. -/
  coloring : ColorCache M Δ
  /-- Both count arrays, sorted checks and their shared grid. -/
  prices : PriceTable N (Δ + 2)
  /-- Construction of the port cache and the adjacency array. -/
  setup : ℕ

/-- Tabulate each support once; use cached adjacency cells as the input to the powers. -/
@[expose] def graphRun : GraphRun H.M (activeSide H ^ 2) Δ :=
  let T := supportTable H
  let colors := greedyLoop T Δ (palette_nonempty H) H.M
  let A := T.scannedAdjacency (squareIndex H) (degree k Δ)
  let counts := countTables A.matrix (degree k Δ) (2 ^ j)
  ⟨colors, buildPrices counts (Δ + 2) (fieldSize k Δ j), T.operations + A.operations⟩

/-- Reading this run gives the specified greedy colors, not just some proper coloring. -/
theorem graphRun_colors : (graphRun H j).coloring.read = rowColor H :=
  greedyLoop_eq_rowColor H

/-- The scan-based computation agrees as a whole table, including operation counts. -/
theorem graphRun_prices : (graphRun H j).prices = priceTable H j := by
  simp only [graphRun, scannedAdjacency_matrix]
  rfl

/-- The emitted keys are strictly increasing, including across the vertex/pair boundary. -/
theorem graphRun_sorted :
    ((graphRun H j).prices.rows.map PriceRow.key).Pairwise (· < ·) := by
  rw [graphRun_prices]
  simp only [priceTable, buildPrices, List.map_map, Function.comp_def, List.map_id']
  exact pairwise_priceKeys _ _

/-- Positivity holds on the stored natural numerators, before division. -/
theorem graphRun_numerator_pos {r : PriceRow (activeSide H ^ 2) (Δ + 2)}
    (hr : r ∈ (graphRun H j).prices.rows) : 0 < r.numerator := by
  rw [graphRun_prices, priceTable_rows_eq] at hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  let : Nonempty (Fin (activeSide H ^ 2)) := ⟨⟨0, walkSites_pos H⟩⟩
  apply (Nat.cast_pos (α := ℝ)).mp
  dsimp only
  rw [cast_priceNumerator]
  exact mul_pos (Nat.cast_pos.mpr (priceTable_denominator_pos H j))
    (Walk.rowPrice_pos (Nat.succ_pos _) _)

/-- The numerators returned by the shared computation consume the whole grid once. -/
theorem graphRun_numerators_sum :
    ((graphRun H j).prices.rows.map PriceRow.numerator).sum =
      (graphRun H j).prices.denominator := by
  rw [graphRun_prices]
  exact sum_priceTable_numerators H j

/-- A partial dot product never needs more bits than the finished natural cell.
Singleton subsets cover individual multiplications as well. -/
theorem partial_dot_size_le (A B : CountMatrix N) (x y : Fin N) (s : Finset (Fin N)) :
    (∑ z ∈ s, A x z * B z y).size ≤ ((A * B) x y).size := by
  rw [Matrix.mul_apply]
  exact Nat.size_le_size (sum_le_sum_of_subset (subset_univ _))

-- The stochastic transition matrix gives the mass of each individual integer power.
private theorem power_cell_le (i : ℕ) (x y : Fin (activeSide H ^ 2)) :
    (walkAdjacency H ^ i) x y ≤ degree k Δ ^ i := by
  have mass : ∑ z, (walkAdjacency H ^ i) x z = degree k Δ ^ i := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_sum, Nat.cast_pow]
    simp only [cast_walkAdjacency_pow, ← mul_sum,
      Matrix.sum_row_of_mem_rowStochastic (pow_mem (transition_mem_rowStochastic H) i), mul_one]
  rw [← mass]
  exact single_le_sum (fun z _ ↦ Nat.zero_le ((walkAdjacency H ^ i) x z)) (mem_univ y)

-- At stage i, each of the i lengths has at most d^i labeled paths after padding.
private theorem total_cell_le (i : ℕ) (x y : Fin (activeSide H ^ 2)) :
    weightedCounts (walkAdjacency H) (degree k Δ) i x y ≤ i * degree k Δ ^ i := by
  rw [weightedCounts, Matrix.of_apply]
  calc
    _ ≤ ∑ _u ∈ range i, degree k Δ ^ i := by
      refine sum_le_sum fun u hu ↦ ?_
      refine (Nat.mul_le_mul_left _ (power_cell_le H (u + 1) x y)).trans_eq ?_
      rw [← pow_add, Nat.sub_add_cancel (mem_range.mp hu)]
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

/-- Every intermediate power and padded sum fits the fixed label budget. The multiplication
by the padding degree is no larger, since the following addition is natural. -/
theorem powerLoop_size_le {i : ℕ} (hi : i ≤ 2 ^ j) (x y : Fin (activeSide H ^ 2)) :
    let s := powerLoop (.load (walkAdjacency H)) (degree k Δ) i
    (s.power.matrix x y).size ≤ (fieldSize k Δ j).size ∧
      (s.total.matrix x y).size ≤ (fieldSize k Δ j).size := by
  dsimp only
  obtain ⟨hp, ht⟩ := powerLoop_eq (.load (walkAdjacency H)) (degree k Δ) i
  rw [hp, ht, CountTable.matrix_load, fieldSize_eq]
  have hd : 1 ≤ degree k Δ := (show 1 ≤ 16 by decide).trans (degree_ge k Δ)
  have he := Nat.pow_le_pow_right hd hi
  exact ⟨Nat.size_le_size ((power_cell_le H i x y).trans
    (he.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j)))),
    Nat.size_le_size ((total_cell_le H i x y).trans (Nat.mul_le_mul hi he))⟩

/-- Every partial dot product and the padding multiplication fit before the next addition. -/
theorem powerLoop_step_size_le {i : ℕ} (hi : i < 2 ^ j)
    (x y : Fin (activeSide H ^ 2)) (s : Finset (Fin (activeSide H ^ 2))) :
    let a := CountTable.load (walkAdjacency H)
    let t := powerLoop a (degree k Δ) i
    (∑ z ∈ s, t.power.matrix x z * a.matrix z y).size ≤ (fieldSize k Δ j).size ∧
      (degree k Δ * t.total.matrix x y).size ≤ (fieldSize k Δ j).size := by
  obtain ⟨hp, ht⟩ := powerLoop_size_le H j (i := i + 1) hi x y
  rw [powerLoop, CountTable.matrix_multiply] at hp
  rw [powerLoop, CountTable.matrix_extend] at ht
  exact ⟨(partial_dot_size_le _ _ _ _ _).trans hp,
    (Nat.size_le_size (Nat.le_add_right ..)).trans ht⟩

-- Binary width is subadditive under multiplication, even when the value is zero.
private theorem size_square_le (v : ℕ) : (v ^ 2).size ≤ 2 * v.size := by
  rw [sq, two_mul]
  exact size_mul_bound _ _

/-- Slots take one label budget, ordered pairs two. These bounds cover repeated endpoints. -/
theorem walkTables_size_le (x y : Fin (activeSide H ^ 2)) :
    ((walkTables H j).slots.matrix x y).size ≤ (fieldSize k Δ j).size ∧
      ((walkTables H j).pairs.matrix x y).size ≤ 2 * (fieldSize k Δ j).size := by
  rw [walkTables_slots, ← walkCounts_eq_slotCount, walkTables_pairs]
  exact ⟨Nat.size_le_size (walkCounts_le H j x y),
    (Nat.size_le_size (squareCounts_le H j x y)).trans (size_square_le _)⟩

/-- The final square uses at most two label words, also during each dot product. -/
theorem square_partial_size_le (x y : Fin (activeSide H ^ 2))
    (s : Finset (Fin (activeSide H ^ 2))) :
    let slots := (walkTables H j).slots.matrix
    (∑ z ∈ s, slots x z * slots z y).size ≤ 2 * (fieldSize k Δ j).size := by
  refine (partial_dot_size_le _ _ _ _ s).trans ?_
  have h := (walkTables_size_le H j x y).2
  rw [walkTables_pairs, squareCounts] at h
  simp only [walkTables, countTables_slots]
  exact h

/-- The factor two for orientations and the vertex palette cost only fixed extra bits. -/
theorem priceTable_numerator_size_le {r : PriceRow (activeSide H ^ 2) (Δ + 2)}
    (hr : r ∈ (priceTable H j).rows) :
    r.numerator.size ≤ 2 + (Δ + 2).size + 2 * (fieldSize k Δ j).size := by
  refine (Nat.size_le_size (priceTable_numerator_le H j r hr)).trans ?_
  exact (size_mul_bound _ _).trans (Nat.add_le_add (size_mul_bound _ _) (size_square_le _))

/-- The one common denominator needs only the site-count width beyond the numerator bound. -/
theorem priceTable_denominator_size_le :
    (priceTable H j).denominator.size ≤
      2 + (activeSide H ^ 2).size + (Δ + 2).size + 2 * (fieldSize k Δ j).size := by
  change (priceDenominator _ _ _).size ≤ _
  unfold priceDenominator
  refine (size_mul_bound _ _).trans (Nat.add_le_add ?_ (size_square_le _))
  exact (size_mul_bound _ _).trans (Nat.add_le_add_right (size_mul_bound _ _) _)

/-- Fixed width reserve for the schedule, two labels, a palette and arithmetic scratch. -/
@[expose] def graphFixedBits (k Δ j : ℕ) : ℕ :=
  32 + k.size + (Δ + 2).size + (degree k Δ).size + (2 ^ j : ℕ).size +
    2 * (fieldSize k Δ j).size

/-- Add one tape-length word for original names and two site indices for flattened grids. -/
@[expose] def graphWordBits : ℕ :=
  graphFixedBits k Δ j + (encodeInput H).length + 2 * (activeSide H ^ 2).size

/-- Original wire comparisons, the row counter and both pricing grids fit the billed word. -/
theorem graphWordBits_counters :
    let w := graphWordBits H j
    n.size ≤ w ∧ H.M.size ≤ w ∧ ((activeSide H ^ 2) * (Δ + 2)).size ≤ w ∧
      ((activeSide H ^ 2) ^ 2).size ≤ w := by
  have hn := ambient_size_le_length H
  have hm := (size_le_self _).trans (occurrences_le_length H)
  have hv := size_mul_bound (activeSide H ^ 2) (Δ + 2)
  have hp := size_square_le (activeSide H ^ 2)
  dsimp only [graphWordBits, graphFixedBits]
  omega

/-- At fixed parameters, even the conservative uniform word grows at most linearly. -/
theorem graphWordBits_le :
    graphWordBits H j ≤ graphFixedBits k Δ j + (encodeInput H).length +
      2 * (4 * (encodeInput H).length) :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ ((size_le_self _).trans
    (siteCount_le_four_length H))) _

/-- One tag bit, the binary address components and the unreduced numerator. -/
@[expose] def PriceRow.payloadBits (r : PriceRow N J) : ℕ :=
  let keyBits := match ofLex r.key with
    | .inl v => (ofLex v).1.val.size + (ofLex v).2.val.size
    | .inr p => (ofLex p).1.val.size + (ofLex p).2.val.size
  1 + keyBits + r.numerator.size

/-- Raw binary payload, without framing or cost bookkeeping. Both dense arrays count,
but the common denominator is stored just once. -/
@[expose] def PriceTable.payloadBits (T : PriceTable N J) : ℕ :=
  T.denominator.size +
    (∑ x, ∑ y, ((T.counts.slots.matrix x y).size + (T.counts.pairs.matrix x y).size)) +
    (T.rows.map PriceRow.payloadBits).sum

-- One charge per component works for either tag; no assumption about the pair support.
private theorem row_bits_le (r : PriceRow N J) {w : ℕ}
    (hn : N.size ≤ w) (hj : J.size ≤ w) (hc : r.numerator.size ≤ w) :
    r.payloadBits ≤ 4 * w + 1 := by
  refine le_trans (b := 1 + (w + w) + w) ?_ (by omega)
  dsimp only [PriceRow.payloadBits]
  refine Nat.add_le_add (Nat.add_le_add_left ?_ _) hc
  split
  · rename_i v _
    exact Nat.add_le_add ((Nat.size_le_size (ofLex v).1.isLt.le).trans hn)
      ((Nat.size_le_size (ofLex v).2.isLt.le).trans hj)
  · rename_i p _
    exact Nat.add_le_add ((Nat.size_le_size (ofLex p).1.isLt.le).trans hn)
      ((Nat.size_le_size (ofLex p).2.isLt.le).trans hn)

-- A common record width bounds the sum without replacing the filtered length by a guess.
private theorem list_bits_le {rs : List (PriceRow N J)} {w : ℕ}
    (h : ∀ r ∈ rs, r.payloadBits ≤ w) :
    (rs.map PriceRow.payloadBits).sum ≤ rs.length * w := by
  induction rs with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, zero_mul, le_refl]
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, add_comm _ w]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih fun a ha ↦ h a (List.mem_cons_of_mem _ ha))

-- Billing actual slots and pairs together gives a single area term.
private theorem count_bits_le :
    (∑ x, ∑ y, (((walkTables H j).slots.matrix x y).size +
      ((walkTables H j).pairs.matrix x y).size)) ≤
      (activeSide H ^ 2) ^ 2 * (2 * graphWordBits H j) := by
  calc
    _ ≤ ∑ _x : Fin (activeSide H ^ 2), ∑ _y : Fin (activeSide H ^ 2),
        2 * graphWordBits H j := by
      refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_
      obtain ⟨hs, hp⟩ := walkTables_size_le H j x y
      unfold graphWordBits graphFixedBits
      omega
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sq, mul_assoc]

/-- Every stored count costs at most one word and every row at most four words plus a tag. -/
theorem priceTable_payloadBits_le :
    (priceTable H j).payloadBits ≤
      graphWordBits H j + (priceTable H j).entries * (4 * graphWordBits H j + 1) := by
  let w := graphWordBits H j
  have den : (priceTable H j).denominator.size ≤ w := by
    have := priceTable_denominator_size_le H j
    unfold w graphWordBits graphFixedBits
    omega
  have rows : ((priceTable H j).rows.map PriceRow.payloadBits).sum ≤
      (priceTable H j).rows.length * (4 * w + 1) := by
    apply list_bits_le
    intro r hr
    have := priceTable_numerator_size_le H j hr
    apply row_bits_le <;> unfold w graphWordBits graphFixedBits <;> omega
  rw [PriceTable.payloadBits, PriceTable.entries, CountTable.entries_eq, CountTable.entries_eq]
  refine (Nat.add_le_add (Nat.add_le_add den (count_bits_le H j)) rows).trans ?_
  rw [add_mul, ← add_assoc]
  refine Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul ?_ ?_) _) _
  · exact Nat.le_add_right ..
  · omega

/-- Binary payload of the greedy cache, including the colors of scalar rows. -/
@[expose] def ColorCache.payloadBits (s : ColorCache M Δ) : ℕ :=
  ∑ i, (s.read i).val.size

/-- Each final color fits the fixed palette width, even on a repeated occurrence. -/
theorem colorCache_payloadBits_le (s : ColorCache M Δ) :
    s.payloadBits ≤ M * (Δ + 1).size := by
  unfold ColorCache.payloadBits
  calc
    _ ≤ ∑ _i : Fin M, (Δ + 1).size :=
      sum_le_sum fun i _ ↦ Nat.size_le_size (s.read i).isLt.le
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Total scheduled visits and arithmetic operations of the graph passes before bit weighting. -/
@[expose] def GraphRun.operations (r : GraphRun M N Δ) : ℕ :=
  r.setup + r.coloring.operations + r.prices.operations

/-- Charge the preprocessing clock, a tape visit per input bit and the actual graph schedule.
Every visit or arithmetic operation gets a quadratic word charge, not unit cost.
Final binary payload is charged separately. This does not model a RAM instruction trace. -/
@[expose] def graphWork : ℕ :=
  let L := (encodeInput H).length
  let r := graphRun H j
  dictionaryClock k L + (L + r.operations) * graphWordBits H j ^ 2 +
    (r.coloring.payloadBits + r.prices.payloadBits)

open Polynomial

/-- A natural polynomial for the schedule before bit charges. The quartic term allows
each of the cubic number of neighborhood tests to inspect the full input row list. -/
@[expose] noncomputable def graphOperationsPolynomial (k Δ j : ℕ) : Polynomial ℕ :=
  let sites : Polynomial ℕ := 4 * X
  let ports := 4 * (X + 2) + X * (1 + C k * (X + 1))
  let adjacency := sites ^ 2 * 64 + (sites ^ 3 + sites ^ 2) * (12 + X * C (4 + 2 * k))
  let colors := X + X * (X + 1 + C (Δ + 1) * (2 + X * C (3 + k * (1 + k))))
  let prices := C (2 * 2 ^ j + 2) * sites ^ 3 + C (2 * 2 ^ j + 9) * sites ^ 2 +
    4 * sites * C (Δ + 2) + 4
  ports + adjacency + colors + prices

/-- The measured operation count fits the same polynomial for every ambient register size. -/
theorem graphRun_operations_le :
    (graphRun H j).operations ≤
      (graphOperationsPolynomial k Δ j).eval (encodeInput H).length := by
  have ha := (active_lt_length H).le
  have hm := occurrences_le_length H
  have hs := siteCount_le_four_length H
  rw [GraphRun.operations, graphRun_prices]
  simp only [graphOperationsPolynomial, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one,
    eval_ofNat]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_
  · refine (supportTable_operations_le H).trans ?_
    gcongr
  · rw [scannedAdjacency_operations, adjacencySupportTests_eq]
    have he := edgeTestOperations_le H
    refine Nat.add_le_add ?_ (Nat.mul_le_mul ?_ (he.trans ?_)) <;> gcongr
  · refine (greedyLoop_operations_le H H.M).trans ?_
    gcongr
  · refine (priceTable_operations_le H j).trans ?_
    gcongr

/-- Tape polynomial with nonnegative integer coefficients. The graph terms have degree
at most six; the preprocessing exponent is that of the separate fixed compiler. -/
@[expose] noncomputable def graphPolynomial (k Δ j : ℕ) : Polynomial ℕ :=
  let clock := C (tableCompiler k).C * (X + 1) ^ (tableCompiler k).d
  let sites : Polynomial ℕ := 4 * X
  let width := C (graphFixedBits k Δ j) + X + 2 * sites
  let entries := 3 * sites ^ 2 + sites * C (Δ + 2)
  clock + (X + graphOperationsPolynomial k Δ j) * width ^ 2 +
    (X * C (Δ + 1).size + (width + entries * (4 * width + 1)))

/-- The same polynomial in the actual tape length works on every typed input, including
scalar branches, repetitions and exponentially many idle wires. -/
theorem graphWork_le :
    graphWork H j ≤ (graphPolynomial k Δ j).eval (encodeInput H).length := by
  have hw := graphWordBits_le H j
  have hs := siteCount_le_four_length H
  have ho := graphRun_operations_le H j
  simp only [graphWork, graphPolynomial, dictionaryClock, eval_add, eval_mul, eval_pow, eval_C,
    eval_X, eval_one, eval_ofNat, graphRun_prices]
  refine Nat.add_le_add (Nat.add_le_add_left ?_ _)
    (Nat.add_le_add ((colorCache_payloadBits_le _).trans ?_)
      ((priceTable_payloadBits_le H j).trans ?_))
  · gcongr
  · exact Nat.mul_le_mul_right _ (occurrences_le_length H)
  · refine Nat.add_le_add hw (Nat.mul_le_mul ((priceTable_entries_le H j).trans ?_) ?_) <;>
      gcongr

/-- The same bound in clock form. The coefficient is the sum of coefficients and the
exponent is the degree, so neither depends on the instance or on the literal language. -/
theorem graphWork_le_pow :
    let p := graphPolynomial k Δ j
    graphWork H j ≤ p.eval 1 * ((encodeInput H).length + 1) ^ p.natDegree := by
  refine (graphWork_le H j).trans ?_
  rw [eval_eq_sum_range, eval_eq_sum_range, sum_mul]
  refine sum_le_sum fun i hi ↦ ?_
  rw [one_pow, mul_one]
  refine Nat.mul_le_mul_left _ ?_
  exact (Nat.pow_le_pow_left (Nat.le_succ _) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt_succ (mem_range.mp hi)))

end SpectralSoundness.Generator

end
