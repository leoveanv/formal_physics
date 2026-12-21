/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Choice
public import SpectralSoundness.Compute.Prefix

/-!
# Restricting a binary value to a feasible counter

A wire name may be exponentially large. No general conversion to a tally
is allowed. If the numerical value is bounded by a fixed polynomial of
the operand length, compute that polynomial in unary and count up to the
smaller of the bound and the requested integer. Tests compare binary words.
The size proof guarantees that the counter stops at the requested value.

The same capped conversion also implements an input-tape lookup at a
possibly much larger binary address by stopping at the end of the tape.

* `to_tally` turns a numerically bounded counter into a unary word.
* `drop_bits` uses a computed counter to advance on a tape.
-/

public section

namespace SpectralSoundness.Compute.Feasible

variable {I : Type} {x y : I → Bits} {a b : I → ℕ}

/-- A fixed power of a unary count can be realized by finitely many multiplications. -/
theorem tally_pow (h : Feasible x (fun i ↦ tally (a i))) (d : ℕ) :
    Feasible x (fun i ↦ tally (a i ^ d)) := by
  induction d with
  | zero => exact const _ (tally 1)
  | succ d ih => exact (ih.tally_mul h).congr fun _ ↦ by rw [pow_succ]

/-- Count up to a binary value, stopping no later than the given unary allowance. -/
theorem tally_min (value : Feasible x (fun i ↦ (a i).bits))
    (cap : Feasible x (fun i ↦ tally (b i))) :
    Feasible x (fun i ↦ tally (min (a i) (b i))) := by
  let cfg := fun i j ↦ tally (min (a i) j)
  refine repeat_with cfg cap ((nil x).congr fun _ ↦ by simp [cfg, tally]) ?_ ?_
  · refine (cap.growth.reindex (fun v : Visit b ↦ v.1)).of_le ?_
    intro v
    simp only [cfg, width, tally_length]
    exact (Nat.min_le_right ..).trans (Nat.le_of_lt_succ v.2.isLt)
  · let domain := fun v : (i : I) × Fin (b i) ↦
      pack (x v.1) (pack (tally v.2.val) (cfg v.1 v.2.val))
    have current := (id domain).snd.snd
    have target := (id domain).fst.trans (value.reindex (fun v : (i : I) × Fin (b i) ↦ v.1))
    have eq := (current.binary).bits_eq target
    refine (eq.select current (current.cons true)).congr ?_
    intro v
    dsimp only [cfg]
    split
    · congr 1
      omega
    · rw [← tally_succ]
      congr 1
      omega

/-- Only polynomially small data can be used as unary counts in the general interface. -/
theorem to_tally (h : Feasible x (fun i ↦ (a i).bits)) (size : Small (width x) a) :
    Feasible x (fun i ↦ tally (a i)) := by
  obtain ⟨K, d, small⟩ := size
  have n := (id x).length
  have bound := (const x (tally K)).tally_mul ((n.tally_add (const x (tally 1))).tally_pow d)
  exact (h.tally_min bound).congr fun i ↦ congrArg tally (Nat.min_eq_left (small i))

/-- The suffix at a binary address is computed by scanning at most the tape length. -/
theorem drop_bits (tape : Feasible x y) (addr : Feasible x (fun i ↦ (a i).bits)) :
    Feasible x (fun i ↦ (y i).drop (a i)) := by
  refine (tape.drop (addr.tally_min tape.length)).congr ?_
  intro i
  rcases Nat.le_total (a i) (y i).length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.drop_length, List.drop_eq_nil_of_le h]

end SpectralSoundness.Compute.Feasible

end
