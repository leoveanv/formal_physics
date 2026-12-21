/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Numbers

/-!
# Uniform sums of natural numbers

A computed tally gives the number of terms. Each call receives the original input
and the index tally, so a single program supplies all terms across all instances.

* `Feasible.sum_bits` accumulates binary prefix sums. The step's output bound and
  one possible carry per term control every visit, including the terminal one.
* `Feasible.sum_tally` measures concatenated unary replies. Their length is exactly
  the desired sum, even for an empty family.
-/

public section

namespace SpectralSoundness.Compute.Feasible

open Reduction Complexity Generator

variable {I : Type} {x : I → Bits} {n : I → ℕ} {f : (i : I) → Fin (n i) → ℕ}

-- The elapsed tally indexes exactly the next summand of the prefix.
private theorem prefix_sum_succ {m : ℕ} (g : Fin m → ℕ) {k : ℕ} (hk : k < m) :
    ((List.ofFn g).take (k + 1)).sum = ((List.ofFn g).take k).sum + g ⟨k, hk⟩ := by
  have pos : k < (List.ofFn g).length := by rwa [List.length_ofFn]
  rw [List.take_succ_eq_append_getElem pos, List.sum_append, List.sum_singleton,
    List.getElem_ofFn]

-- A single carry per addition suffices, even if every summand has the maximum width.
private theorem prefix_sum_size {m B : ℕ} (g : Fin m → ℕ)
    (bound : ∀ j, (g j).size ≤ B) {k : ℕ} (hk : k ≤ m) :
    ((List.ofFn g).take k).sum.size ≤ B + k := by
  induction k with
  | zero => simp only [List.take_zero, List.sum_nil, Nat.size_zero, Nat.zero_le]
  | succ k ih =>
    rw [prefix_sum_succ g hk, Nat.size_le, ← Nat.add_assoc, Nat.pow_succ, Nat.mul_two]
    exact Nat.add_lt_add (Nat.size_le.mp (ih (Nat.le_of_lt hk)))
      (Nat.size_le.mp ((bound _).trans (Nat.le_add_right B k)))

/-- Compute a binary sum over the supplied tally, without a bound on summand values. -/
theorem sum_bits (h : Feasible x (fun i ↦ tally (n i)))
    (step : Feasible (fun v : (i : I) × Fin (n i) ↦ pack (x v.1) (tally v.2.val))
      (fun v ↦ (f v.1 v.2).bits)) :
    Feasible x (fun i ↦ (∑ j, f i j).bits) := by
  let cfg (i : I) (k : ℕ) := ((List.ofFn (f i)).take k).sum.bits
  suffices done : Feasible x (fun i ↦ cfg i (n i)) by
    refine done.congr fun i ↦ ?_
    have full : (List.ofFn (f i)).length ≤ n i := List.length_ofFn.le
    simp only [cfg, List.take_of_length_le full, List.sum_ofFn]
  refine repeat_with cfg h (const x (0 : ℕ).bits) ?_ ?_
  · -- Every step input fits in the original word paired with the full count.
    have calls : Small (fun v : (i : I) × Fin (n i) ↦ (x v.1).length)
        (width fun v ↦ pack (x v.1) (tally v.2.val)) := by
      refine (((id x).pair h).growth.reindex fun v : (i : I) × Fin (n i) ↦ v.1).of_le ?_
      intro v
      simp only [width, pack_length, tally_length]
      exact Nat.add_le_add_left v.2.isLt.le _
    obtain ⟨K, d, bound⟩ := step.bits_bound.comp calls
    have budget := ((Small.self (width x)).clock K d).add h.tally_bound
    refine (budget.reindex fun v : Visit n ↦ v.1).of_le fun v ↦ ?_
    simp only [cfg, Nat.size_eq_bits_len]
    exact (prefix_sum_size (f v.1) (fun j ↦ bound ⟨v.1, j⟩) v.2.is_le).trans
      (Nat.add_le_add_left v.2.is_le _)
  · -- The summand program sees only the original word and elapsed tally.
    have current := id (fun v : (i : I) × Fin (n i) ↦
      pack (x v.1) (pack (tally v.2.val) (cfg v.1 v.2.val)))
    have next := (current.fst.pair current.snd.fst).trans step
    refine (current.snd.snd.add next).congr fun v ↦ ?_
    simp only [cfg, prefix_sum_succ _ v.2.isLt]

/-- Summing tallies costs no separate size hypothesis: the joined replies pay for the sum. -/
theorem sum_tally (h : Feasible x (fun i ↦ tally (n i)))
    (step : Feasible (fun v : (i : I) × Fin (n i) ↦ pack (x v.1) (tally v.2.val))
      (fun v ↦ tally (f v.1 v.2))) :
    Feasible x (fun i ↦ tally (∑ j, f i j)) := by
  refine (h.concatenate (f := fun i j ↦ tally (f i j)) step).length.congr fun i ↦ ?_
  simp only [List.length_flatten, List.map_ofFn, Function.comp_def, tally_length, List.sum_ofFn]

end SpectralSoundness.Compute.Feasible

end
