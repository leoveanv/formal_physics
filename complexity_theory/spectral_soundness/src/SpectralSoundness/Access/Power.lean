/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Active
import SpectralSoundness.Compute.FinSum

/-!
# Binary cell access to walk counts

A request contains the original tape and the ordered endpoint tallies. The only
variable loop bound is the computed number of sites. Walk multiplicities stay in
binary, even when many labels or paths have the same endpoints.

* `multiply_cells` pairs the requested row and column with each intermediate site.
* `power_cells` starts with the diagonal test and multiplies on the right.
* `weighted_cells` unrolls the fixed sum of padded powers for the slot table.
  Multiplying this table by itself gives the ordered counts for pair prices.
-/

public section

namespace SpectralSoundness.Access

open Compute Generator Input Reduction

variable {I : Type} {N : I → ℕ} {x : I → Bits}
    {A B : (i : I) → CountMatrix (N i)}

/-- Sum products over all intermediate sites, preserving the row and column order. -/
theorem multiply_cells (hn : Feasible x (fun i ↦ tally (N i)))
    (ha : Feasible (cellInput x) (cellOutput A))
    (hb : Feasible (cellInput x) (cellOutput B)) :
    Feasible (cellInput x) (cellOutput (fun i ↦ A i * B i)) := by
  have request := Feasible.id (cellInput (size := N) x)
  have size := request.fst.trans (hn.reindex fun c : Cell N ↦ c.1)
  unfold cellOutput
  simp only [Matrix.mul_apply]
  refine size.sum_bits ?_
  -- Both calls retain the source tape and share the same intermediate counter.
  have step := Feasible.id (fun v : (c : Cell N) × Fin (N c.1) ↦
    pack (cellInput x v.1) (tally v.2.val))
  have tape := step.fst.fst
  have indices := step.fst.snd
  have left := tape.pair (indices.fst.pair step.snd)
  have right := tape.pair (step.snd.pair indices.snd)
  refine Feasible.mul (left.trans ?_) (right.trans ?_)
  · exact ha.reindex fun v : (c : Cell N) × Fin (N c.1) ↦ ⟨v.1.1, v.1.2.1, v.2⟩
  · exact hb.reindex fun v : (c : Cell N) × Fin (N c.1) ↦ ⟨v.1.1, v.2, v.1.2.2⟩

/-- Compute a fixed power by appending one transition at a time to the identity walk. -/
theorem power_cells (hn : Feasible x (fun i ↦ tally (N i)))
    (ha : Feasible (cellInput x) (cellOutput A)) (d : ℕ) :
    Feasible (cellInput x) (cellOutput (fun i ↦ A i ^ d)) := by
  induction d with
  | zero =>
    have indices := (Feasible.id (cellInput (size := N) x)).snd
    have diagonal := indices.fst.tally_eq indices.snd
    refine (diagonal.ite (.const _ (1 : ℕ).bits) (.const _ (0 : ℕ).bits)).congr fun c ↦ ?_
    simp only [cellOutput, pow_zero, Matrix.one_apply, apply_ite Nat.bits,
      decide_eq_true_eq, Fin.val_inj]
  | succ d ih =>
    simp only [pow_succ]
    exact multiply_cells hn ih ha

-- A fixed sum can use a separate program for each term, unlike a sum over the sites.
private theorem fixed_sum {f : I → ℕ → ℕ}
    (term : ∀ t, Feasible x (fun i ↦ (f i t).bits)) (n : ℕ) :
    Feasible x (fun i ↦ (∑ t ∈ Finset.range n, f i t).bits) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact .const _ (0 : ℕ).bits
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (term n)

/-- Count all positive lengths through the fixed gain, padding unused steps by free labels. -/
theorem weighted_cells (hn : Feasible x (fun i ↦ tally (N i)))
    (ha : Feasible (cellInput x) (cellOutput A)) (d G : ℕ) :
    Feasible (cellInput x) (cellOutput (fun i ↦ weightedCounts (A i) d G)) := by
  refine fixed_sum (fun t ↦ ?_) G
  exact Feasible.mul (.const _ (d ^ (G - (t + 1))).bits) (power_cells hn ha (t + 1))

end SpectralSoundness.Access

end
