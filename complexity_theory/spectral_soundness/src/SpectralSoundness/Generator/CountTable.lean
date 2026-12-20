/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.NaturalWalk
public import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Ring

/-!
# Tabulating powers and packet multiplicities

Store dense tables rather than recomputing a power separately at each leaf of the
next matrix product. A cell carries its natural value and a local operation count.
The cost model charges one cell initialization or adjacency query, then one unit per
scalar multiplication or addition, including addition into a zero accumulator.
It counts arithmetic on the walk tables, not bit costs or preprocessing a query.

* `CountTable.multiply` tabulates dot products, marking each summand with two units.
* `powerLoop` keeps the last power and the padded sum. One more step pads all earlier
  lengths by d and adds the new power. Thus G stages suffice for the entire sum.
* `countTables` also squares the resulting slot table to decide pair support.
  `countTables_operations` gives the cubic polynomial for this whole schedule.
-/

public section

namespace SpectralSoundness.Generator

open Finset Input Schedule

variable {N : ℕ}

/-- Dense rows indexed by site, storing the result and local cost of each cell. -/
structure CountTable (N : ℕ) where
  /-- Read by row and column; the second component accounts only for this pass. -/
  cells : Vector (Vector (ℕ × ℕ) N) N

namespace CountTable

/-- Materialize all cells so the next pass reads each value by index. -/
@[expose] def tabulate (f : Fin N → Fin N → ℕ × ℕ) : CountTable N :=
  ⟨Vector.ofFn fun x ↦ Vector.ofFn (f x)⟩

/-- Forgetting bookkeeping gives the ordinary natural matrix. -/
@[expose] def matrix (T : CountTable N) : CountMatrix N :=
  Matrix.of fun x y ↦ T.cells[x.val][y.val].1

/-- Number of cells in the materialized rows, including zero entries. -/
@[expose] def entries (T : CountTable N) : ℕ :=
  ∑ x : Fin N, T.cells[x.val].toArray.size

/-- Every pass stores the same quadratic number of cells regardless of support. -/
theorem entries_eq (T : CountTable N) : T.entries = N ^ 2 := by
  simp only [entries, Vector.size_toArray, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, sq]

/-- Add the local work over the actual stored cells of this pass. -/
@[expose] def operations (T : CountTable N) : ℕ :=
  ∑ x : Fin N, ∑ y : Fin N, T.cells[x.val][y.val].2

/-- Reading a tabulated value preserves both endpoint addresses. -/
theorem matrix_tabulate (f : Fin N → Fin N → ℕ × ℕ) (x y : Fin N) :
    (tabulate f).matrix x y = (f x y).1 := by
  simp only [tabulate, matrix, Matrix.of_apply, Vector.getElem_ofFn]

-- A uniform charge per cell is multiplied by the area of the dense table.
private theorem operations_tabulate (f : Fin N → Fin N → ℕ × ℕ) (c : ℕ)
    (h : ∀ x y, (f x y).2 = c) : (tabulate f).operations = N ^ 2 * c := by
  simp only [operations, tabulate, Vector.getElem_ofFn, h, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, sq, mul_assoc]

/-- Load every cell once, even when the underlying matrix is an expensive function. -/
@[expose] def load (A : CountMatrix N) : CountTable N :=
  tabulate fun x y ↦ (A x y, 1)

/-- The array stores exactly the values supplied by the initial matrix. -/
theorem matrix_load (A : CountMatrix N) : (load A).matrix = A :=
  Matrix.ext fun x y ↦ matrix_tabulate _ x y

/-- A load issues one query per ordered pair of sites. -/
theorem operations_load (A : CountMatrix N) : (load A).operations = N ^ 2 := by
  exact (operations_tabulate _ 1 (fun _ _ ↦ rfl)).trans (mul_one _)

/-- One multiplication and one accumulation for every intermediate site. -/
@[expose] def multiply (A B : CountTable N) : CountTable N :=
  tabulate fun x y ↦ ∑ z, (A.matrix x z * B.matrix z y, 2)

/-- The dot-product pass implements ordinary matrix multiplication. -/
theorem matrix_multiply (A B : CountTable N) :
    (A.multiply B).matrix = A.matrix * B.matrix := by
  ext x y
  rw [multiply, matrix_tabulate, Prod.fst_sum, Matrix.mul_apply]

/-- Counting both scalar operations in every summand gives two cubic terms. -/
theorem operations_multiply (A B : CountTable N) :
    (A.multiply B).operations = 2 * N ^ 3 := by
  unfold multiply
  refine (operations_tabulate _ (N * 2) ?_).trans (by ring)
  intro x y
  rw [Prod.snd_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Carry all earlier lengths forward by one free label and add the latest power. -/
@[expose] def extend (Z P : CountTable N) (d : ℕ) : CountTable N :=
  tabulate fun x y ↦ (d * Z.matrix x y + P.matrix x y, 2)

/-- Entrywise recurrence for the padded positive-length sum. -/
theorem matrix_extend (Z P : CountTable N) (d : ℕ) (x y : Fin N) :
    (Z.extend P d).matrix x y = d * Z.matrix x y + P.matrix x y :=
  matrix_tabulate _ x y

/-- Each accumulator update multiplies and adds once per cell. -/
theorem operations_extend (Z P : CountTable N) (d : ℕ) :
    (Z.extend P d).operations = 2 * N ^ 2 := by
  unfold extend
  exact (operations_tabulate _ 2 (fun _ _ ↦ rfl)).trans (mul_comm _ _)

end CountTable

/-- Live state after all lengths through the current one have been incorporated. -/
structure PowerState (N : ℕ) where
  /-- Last power, starting with the identity. -/
  power : CountTable N
  /-- Padded sum, starting with no positive lengths. -/
  total : CountTable N
  /-- Work of all superseded tables, not of the live ones. -/
  prior : ℕ

/-- Historical work plus that of the two live tables. -/
@[expose] def PowerState.operations (s : PowerState N) : ℕ :=
  s.prior + s.power.operations + s.total.operations

/-- Each iteration reads only the cached adjacency and the two previous tables. -/
@[expose] def powerLoop (A : CountTable N) (d : ℕ) : ℕ → PowerState N
  | 0 => ⟨.load 1, .load 0, 0⟩
  | i + 1 =>
    let s := powerLoop A d i
    let P := s.power.multiply A
    ⟨P, s.total.extend P d, s.operations⟩

-- The old exponents all increase by one; the new term needs no padding.
private theorem weightedCounts_succ (A : CountMatrix N) (d G : ℕ) (x y : Fin N) :
    weightedCounts A d (G + 1) x y =
      d * weightedCounts A d G x y + (A ^ (G + 1)) x y := by
  rw [weightedCounts, Matrix.of_apply, sum_range_succ, Nat.sub_self, pow_zero, one_mul,
    weightedCounts, Matrix.of_apply, mul_sum]
  refine congrArg (· + _) (sum_congr rfl fun i hi ↦ ?_)
  have := mem_range.mp hi
  rw [show G + 1 - (i + 1) = G - (i + 1) + 1 by omega, pow_succ', mul_assoc]

/-- Both live arrays realize their mathematical matrices after every iteration. -/
theorem powerLoop_eq (A : CountTable N) (d G : ℕ) :
    (powerLoop A d G).power.matrix = A.matrix ^ G ∧
    (powerLoop A d G).total.matrix = weightedCounts A.matrix d G := by
  induction G with
  | zero =>
    simp only [powerLoop, CountTable.matrix_load, pow_zero, true_and]
    ext x y
    rw [weightedCounts, Matrix.of_apply, range_zero, sum_empty, Matrix.zero_apply]
  | succ G ih =>
    have hp : ((powerLoop A d G).power.multiply A).matrix = A.matrix ^ (G + 1) := by
      rw [CountTable.matrix_multiply, ih.1, pow_succ]
    refine ⟨hp, ?_⟩
    ext x y
    rw [powerLoop, CountTable.matrix_extend, ih.2, hp, weightedCounts_succ]

/-- Two initial tables and one product and one accumulator pass for each length. -/
theorem powerLoop_operations (A : CountTable N) (d G : ℕ) :
    (powerLoop A d G).operations = 2 * N ^ 2 + G * (2 * N ^ 3 + 2 * N ^ 2) := by
  induction G with
  | zero =>
    simp only [powerLoop, PowerState.operations, CountTable.operations_load]
    ring
  | succ G ih =>
    rw [powerLoop, PowerState.operations]
    simp only [ih, CountTable.operations_multiply, CountTable.operations_extend]
    ring

/-- Both output arrays, with the work of the entire walk computation. -/
structure CountTables (N : ℕ) where
  /-- Packet counts per source and destination. -/
  slots : CountTable N
  /-- Pair multiplicities before removing unsupported and reversed pairs. -/
  pairs : CountTable N
  /-- Query, initialization and arithmetic charges of this run. -/
  operations : ℕ

/-- Read the adjacency once, accumulate all powers and square the result once. -/
@[expose] def countTables (A : CountMatrix N) (d G : ℕ) : CountTables N :=
  let T := CountTable.load A
  let s := powerLoop T d G
  let C := s.total.multiply s.total
  ⟨s.total, C, T.operations + s.operations + C.operations⟩

/-- The first output is the padded positive-power sum. -/
theorem countTables_slots (A : CountMatrix N) (d G : ℕ) :
    (countTables A d G).slots.matrix = weightedCounts A d G := by
  simpa only [countTables, CountTable.matrix_load] using (powerLoop_eq (.load A) d G).2

/-- The second output uses precisely two copies of the integer slot table. -/
theorem countTables_pairs (A : CountMatrix N) (d G : ℕ) :
    (countTables A d G).pairs.matrix = weightedCounts A d G * weightedCounts A d G := by
  have h := countTables_slots A d G
  unfold countTables at h ⊢
  rw [CountTable.matrix_multiply, h]

/-- For fixed gain the full table computation is cubic in the number of sites. -/
theorem countTables_operations (A : CountMatrix N) (d G : ℕ) :
    (countTables A d G).operations = (2 * G + 2) * N ^ 3 + (2 * G + 3) * N ^ 2 := by
  simp only [countTables, CountTable.operations_load, powerLoop_operations,
    CountTable.operations_multiply]
  ring

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n) (j : ℕ)

/-- Run the dense algorithm on the actual square and scheduled degree. -/
@[expose] def walkTables : CountTables (activeSide H ^ 2) :=
  countTables (walkAdjacency H) (degree k Δ) (2 ^ j)

/-- Reading a materialized slot recovers the plan's multiplicity without rounding. -/
theorem walkTables_slots (x y : Fin (activeSide H ^ 2)) :
    (walkTables H j).slots.matrix x y = slotCount H j x y := by
  rw [walkTables, countTables_slots]
  exact walkCounts_eq_slotCount H j x y

/-- Reading the pair array recovers the integer square, including diagonal entries. -/
theorem walkTables_pairs : (walkTables H j).pairs.matrix = squareCounts H j :=
  countTables_pairs _ _ _

end SpectralSoundness.Generator

end
