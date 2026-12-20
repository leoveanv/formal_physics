/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.LinearInput
public import SpectralSoundness.Generator.CountTable

/-!
# Shared port lists, greedy colors and co-support scans

Both graph passes use one vector of dense port lists, including empty lists for scalars.
The lists are built by looking up only named wires in the sorted dictionary. The cost
model bills complete scans even when a Boolean test could finish early. It counts
comparisons, visits, vector copies and scalar operations; bit charges come later.

* `supportTable` materializes the ordered lists; membership agrees with `walkSupport`.
* `greedyLoop` stores all colors in a vector. Each step reads the preceding vector once
  as a state, scans it for conflicts and writes one cell. The induction identifying it
  with `rowColorPrefix` is a correctness proof, not another loop in the algorithm.
* `scannedAdjacency` tests distinct pairs by scanning the rows, deduplicating witnesses
  by a Boolean existence test. The base moves and diagonal padding are unchanged.
-/

public section

namespace SpectralSoundness.Generator

open Input Schedule Finset

variable {Γ : LocalLiteralLanguage} {k Δ n M N : ℕ} (H : InputHamiltonianSpec Γ k Δ n)

/-- One support per occurrence. Rows are lists because the port order matters elsewhere. -/
structure PortTable (M N : ℕ) where
  /-- All addresses fit the padded register. -/
  rows : Vector (List (Fin N)) M
  /-- Work of constructing these rows, not their later use. -/
  operations : ℕ

/-- Count a row visit and one full dictionary search plus a write per operand.
The leading term reserves a linear search for the smallest admissible side. -/
@[expose] def supportTable : PortTable H.M (activeSide H ^ 2) :=
  let names := (inputTables H).active
  let place := fun (i : Fin H.M) (p : Fin (H.arity i).val) ↦
    (⟨names.idxOf (H.layout.wires i p).val,
      (reindexedPlace H i p).isLt.trans_le (activeWires_le_activeSide_sq H)⟩ :
      Fin (activeSide H ^ 2))
  ⟨Vector.ofFn fun i ↦ List.ofFn (place i),
    4 * (names.length + 2) + ∑ i, (1 + (H.arity i).val * (names.length + 1))⟩

/-- The order on the tape is the order of the stored ports, without any padding holes. -/
theorem supportTable_row (i : Fin H.M) :
    (supportTable H).rows[i.val] = List.ofFn (walkPlace H i) := by
  rw [supportTable, Vector.getElem_ofFn]
  apply congrArg List.ofFn
  funext p
  change _ = squareIndex H (squareWire H (reindexedPlace H i p))
  rw [squareIndex_squareWire]
  rfl

/-- The cached addresses are exactly the sites used by the physical layout. -/
theorem mem_supportTable (i : Fin H.M) (x : Fin (activeSide H ^ 2)) :
    x ∈ (supportTable H).rows[i.val] ↔ x ∈ walkSupport H i := by
  simp only [supportTable_row, List.mem_ofFn, walkSupport_eq_map, mem_map, mem_univ, true_and]

/-- Every stored list, including a scalar list, respects the locality limit. -/
theorem length_supportTable_row_le (i : Fin H.M) :
    (supportTable H).rows[i.val].length ≤ k := by
  rw [supportTable_row, List.length_ofFn]
  exact Nat.le_of_lt_succ (H.arity i).isLt

-- A common worst-case bill suffices for any full pass over the occurrence vector.
private theorem sum_rows_le {f : Fin M → ℕ} {b : ℕ} (h : ∀ i, f i ≤ b) :
    ∑ i, f i ≤ M * b := by
  refine (sum_le_sum (s := univ) (fun i _ ↦ h i)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Port materialization uses no more than one full dictionary scan per declared port. -/
theorem supportTable_operations_le :
    (supportTable H).operations ≤ 4 * ((activeWires H).length + 2) +
      H.M * (1 + k * ((activeWires H).length + 1)) := by
  refine Nat.add_le_add_left (sum_rows_le fun i ↦ ?_) _
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (H.arity i).isLt)) _

/-- Prefix colors and the cumulative charge of the single forward pass. -/
structure ColorCache (M Δ : ℕ) where
  /-- Unprocessed cells contain zeros and never exclude a color. -/
  colors : Vector (Fin (Δ + 1)) M
  /-- Initialization and all completed steps. -/
  operations : ℕ

/-- Read an occurrence color directly, not by replaying the prefix computation. -/
@[expose] def ColorCache.read (s : ColorCache M Δ) (i : Fin M) : Fin (Δ + 1) :=
  s.colors[i.val]

namespace PortTable

variable (T : PortTable M N)

/-- Check for a shared wire by scanning the Cartesian product of the two port lists. -/
@[expose] def overlap (i j : Fin M) : Bool :=
  T.rows[i.val].any T.rows[j.val].contains

/-- For each candidate color, search for an earlier conflicting occurrence of that color. -/
@[expose] def palette (i : Fin M) (s : ColorCache M Δ) : Finset (Fin (Δ + 1)) :=
  univ.filter fun c ↦ ¬ ∃ j, (j < i ∧ T.overlap i j = true) ∧ s.read j = c

/-- Charge a vector copy and a write, and for each candidate a visit and minimum comparison
plus predecessor, color and port tests against every row. -/
@[expose] def colorStepOperations (Δ : ℕ) (i : Fin M) : ℕ :=
  M + 1 + (Δ + 1) * (2 + ∑ j : Fin M,
    (3 + T.rows[i.val].length * (1 + T.rows[j.val].length)))

end PortTable

-- A single-port witness passes in either direction through both layout injections.
private theorem overlap_iff (i j : Fin H.M) :
    (supportTable H).overlap i j = true ↔ ¬ Disjoint (termWires H i) (termWires H j) := by
  rw [← disjoint_squareSupport_iff H, ← disjoint_map (squareIndex H).toEmbedding,
    not_disjoint_iff]
  simp only [PortTable.overlap, List.any_eq_true, List.contains_iff_mem, mem_supportTable,
    walkSupport]

/-- Scanning the cached port lists excludes exactly the colors in the specification. -/
theorem palette_eq_availableColors (i : Fin H.M) (s : ColorCache H.M Δ) :
    (supportTable H).palette i s = availableColors H i s.read := by
  ext c
  simp only [PortTable.palette, mem_filter, mem_univ, true_and, overlap_iff, availableColors,
    mem_sdiff, mem_image, earlierOverlaps]

/-- The input overlap promise makes the scanned palette nonempty for every cache. -/
theorem palette_nonempty (i : Fin H.M) (s : ColorCache H.M Δ) :
    ((supportTable H).palette i s).Nonempty := by
  rw [palette_eq_availableColors]
  exact availableColors_nonempty H i _

/-- The previous vector is shared by the entire step. No recursive call occurs in a lookup. -/
@[expose] def greedyLoop (T : PortTable M N) (Δ : ℕ)
    (ready : ∀ i (s : ColorCache M Δ), (T.palette i s).Nonempty) : ℕ → ColorCache M Δ
  | 0 => ⟨Vector.replicate M 0, M⟩
  | t + 1 =>
    let s := greedyLoop T Δ ready t
    if h : t < M then
      let i := (⟨t, h⟩ : Fin M)
      let c := (T.palette i s).min' (ready i s)
      ⟨s.colors.set t c, s.operations + T.colorStepOperations Δ i⟩
    else s

/-- The array implements the entire prefix function, including unused zero cells. -/
theorem greedyLoop_read (t : ℕ) :
    (greedyLoop (supportTable H) Δ (palette_nonempty H) t).read = rowColorPrefix H t := by
  induction t with
  | zero =>
    funext i
    simp only [greedyLoop, ColorCache.read, Vector.getElem_replicate, rowColorPrefix]
  | succ t ih =>
    rw [greedyLoop, rowColorPrefix]
    by_cases h : t < H.M
    · simp only [dite_eq_left h]
      let i : Fin H.M := ⟨t, h⟩
      let s := greedyLoop (supportTable H) Δ (palette_nonempty H) t
      have hc : ((supportTable H).palette i s).min' (palette_nonempty H i s) =
          (availableColors H i (rowColorPrefix H t)).min' (availableColors_nonempty H i _) := by
        congr 1
        exact (palette_eq_availableColors H i s).trans (congrArg (availableColors H i) ih)
      funext a
      by_cases ha : a = i
      · subst a
        rw [Function.update_self]
        exact (Vector.getElem_set_self h).trans hc
      · rw [Function.update_of_ne ha]
        have hne : t ≠ a.val := fun he ↦ ha (Fin.ext he.symm)
        exact (Vector.getElem_set_ne h a.isLt hne).trans (congrFun ih a)
    · simpa only [dite_eq_right h] using ih

/-- Executing one step per occurrence implements the original greedy coloring. -/
theorem greedyLoop_eq_rowColor :
    (greedyLoop (supportTable H) Δ (palette_nonempty H) H.M).read = rowColor H :=
  greedyLoop_read H H.M

-- The two port loops have lengths bounded by k independently of the input register.
private theorem color_step_le (i : Fin H.M) :
    (supportTable H).colorStepOperations Δ i ≤
      H.M + 1 + (Δ + 1) * (2 + H.M * (3 + k * (1 + k))) := by
  unfold PortTable.colorStepOperations
  refine Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (sum_rows_le fun j ↦ ?_) _)) _
  exact Nat.add_le_add_left (Nat.mul_le_mul (length_supportTable_row_le H i)
    (Nat.add_le_add_left (length_supportTable_row_le H j) _)) _

/-- The number of charged steps grows linearly in the prefix length, not recursively
in the number of earlier overlaps. Initialization writes one zero per original row. -/
theorem greedyLoop_operations_le (t : ℕ) :
    (greedyLoop (supportTable H) Δ (palette_nonempty H) t).operations ≤
      H.M + t * (H.M + 1 + (Δ + 1) * (2 + H.M * (3 + k * (1 + k)))) := by
  induction t with
  | zero => simp only [greedyLoop, zero_mul, add_zero, le_refl]
  | succ t ih =>
    rw [greedyLoop, Nat.succ_mul, ← add_assoc]
    dsimp only
    split
    · exact Nat.add_le_add ih (color_step_le H _)
    · exact ih.trans (Nat.le_add_right ..)

namespace PortTable

variable (T : PortTable M N) {m : ℕ}

/-- Only one bit is needed per candidate, even if several rows witness the same edge. -/
@[expose] def adjacent (x y : Fin N) : Bool :=
  decide (x ≠ y ∧ ∃ i : Fin M, x ∈ T.rows[i.val] ∧ y ∈ T.rows[i.val])

/-- Scan the padded square, not the original register, for distinct co-support neighbors. -/
@[expose] def neighbors (index : Walk.Vertex m ≃ Fin N) (x : Walk.Vertex m) :
    Finset (Walk.Vertex m) :=
  univ.filter fun y ↦ T.adjacent (index x) (index y)

/-- Per candidate: address conversion and distinctness, insertion and membership visits,
plus two membership scans and row overhead for each possible witness. -/
@[expose] def edgeTestOperations : ℕ :=
  12 + ∑ i : Fin M, (4 + 2 * T.rows[i.val].length)

/-- Cache adjacency values, allowing for a second neighborhood scan to pad the diagonal.
The fixed charge per cell includes address decoding, eight base labels and padding math. -/
@[expose] def scannedAdjacency (index : Walk.Vertex m ≃ Fin N) (d : ℕ) : CountTable N :=
  let test := T.edgeTestOperations
  CountTable.tabulate fun x y ↦
    let u := index.symm x
    let v := index.symm y
    let s := T.neighbors index u
    (Walk.squareMultiplicity u v + (if v ∈ s then 1 else 0) +
      (if u = v then d - (8 + s.card) else 0),
      64 + (N + if x = y then N else 0) * test)

end PortTable

/-- Boolean co-incidence on the materialized rows is precisely the square edge predicate. -/
theorem adjacent_iff_coSupport (x y : SquareVertex H) :
    (supportTable H).adjacent (squareIndex H x) (squareIndex H y) = true ↔ CoSupport H x y := by
  simp only [PortTable.adjacent, decide_eq_true_eq, ne_eq, (squareIndex H).injective.eq_iff,
    mem_supportTable, mem_walkSupport, Equiv.symm_apply_apply, CoSupport]

/-- Every distinct neighbor is counted once, independently of occurrence multiplicity. -/
theorem neighbors_eq_walkGraph (x : SquareVertex H) :
    (supportTable H).neighbors (squareIndex H) x = (walkGraph H).neighbors x := by
  ext y
  simp only [PortTable.neighbors, walkGraph, mem_filter, adjacent_iff_coSupport]

/-- The scan implements all labeled steps, including the exact number of padding loops. -/
theorem scannedAdjacency_matrix :
    ((supportTable H).scannedAdjacency (squareIndex H) (degree k Δ)).matrix =
      walkAdjacency H := by
  ext x y
  rw [PortTable.scannedAdjacency, CountTable.matrix_tabulate]
  simp only [neighbors_eq_walkGraph, walkAdjacency, Matrix.of_apply, Walk.CoSupport.multiplicity]

/-- Looking for an edge uses at most two locality-bounded searches in every occurrence. -/
theorem edgeTestOperations_le :
    (supportTable H).edgeTestOperations ≤ 12 + H.M * (4 + 2 * k) := by
  refine Nat.add_le_add_left (sum_rows_le fun i ↦ ?_) _
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (length_supportTable_row_le H i)) _

/-- The number of neighborhood tests is the one counted by the natural walk schedule.
Here each such test also pays for examining the supplied occurrences. -/
theorem scannedAdjacency_operations :
    ((supportTable H).scannedAdjacency (squareIndex H) (degree k Δ)).operations =
      (activeSide H ^ 2) ^ 2 * 64 +
        adjacencySupportTests H * (supportTable H).edgeTestOperations := by
  simp only [PortTable.scannedAdjacency, CountTable.operations, CountTable.tabulate,
    Vector.getElem_ofFn, sum_add_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, adjacencySupportTests, card_squareVertex, pow_two (activeSide H ^ 2)]

end SpectralSoundness.Generator

end
