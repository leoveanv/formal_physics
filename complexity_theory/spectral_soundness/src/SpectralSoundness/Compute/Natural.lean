/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Gamma
public import SpectralSoundness.Compute.Calls
public import SpectralSoundness.Generator.Runtime
import SpectralSoundness.Compute.ArithmeticTape

/-!
# Reusing integer arithmetic inside framed programs

Emit the gamma encodings of the operands and invoke the clocked arithmetic
program for the desired operation. Parse the answer back into a binary
word. This is a genuine call even for division, not an assignment of an
abstract price to division. No argument is converted to a unary count.

* `read_gamma` recovers an encoded counter; `op` lifts binary operations.
* `root` computes the ceiling square root used by the catalog reader.
-/

public section

namespace SpectralSoundness.Compute.Feasible

open Generator Complexity

variable {I : Type} {x : I → Bits} {a b : I → ℕ}

/-- A single field can be read with the ordinary suffix rule. -/
theorem read_gamma (h : Feasible x (fun i ↦ gammaEncode (a i))) :
    Feasible x (fun i ↦ (a i).bits) :=
  (h.append (nil x)).gamma_split.fst

/-- All of the original binary arithmetic operations are available on arbitrary
computed words. The intermediate tape is a pair of gamma codes. -/
theorem op (f : GeneratorBinary) (ha : Feasible x (fun i ↦ (a i).bits))
    (hb : Feasible x (fun i ↦ (b i).bits)) :
    Feasible x (fun i ↦ (f.value (a i) (b i)).bits) := by
  obtain ⟨S, run⟩ := binary_tape f
  apply read_gamma
  exact (ha.gamma.append hb.gamma).trans
    (of_machine S fun i ↦ run (a i) (b i))

/-- The ceiling of the square root uses the physical integer-root routine. -/
theorem root (h : Feasible x (fun i ↦ (a i).bits)) :
    Feasible x (fun i ↦ (ceilRoot (a i)).bits) := by
  obtain ⟨S, run⟩ := root_tape
  exact read_gamma (h.gamma.trans (of_machine S fun i ↦ run (a i)))

/-- Binary addition with a final carry. -/
theorem add (ha : Feasible x (fun i ↦ (a i).bits)) (hb : Feasible x (fun i ↦ (b i).bits)) :
    Feasible x (fun i ↦ (a i + b i).bits) := op .add ha hb

/-- Natural subtraction truncated at zero. -/
theorem sub (ha : Feasible x (fun i ↦ (a i).bits)) (hb : Feasible x (fun i ↦ (b i).bits)) :
    Feasible x (fun i ↦ (a i - b i).bits) := op .sub ha hb

/-- Binary multiplication by shift and add. -/
theorem mul (ha : Feasible x (fun i ↦ (a i).bits)) (hb : Feasible x (fun i ↦ (b i).bits)) :
    Feasible x (fun i ↦ (a i * b i).bits) := op .mul ha hb

/-- Binary quotient, with the same zero-divisor convention as natural division. -/
theorem div (ha : Feasible x (fun i ↦ (a i).bits)) (hb : Feasible x (fun i ↦ (b i).bits)) :
    Feasible x (fun i ↦ (a i / b i).bits) := op .div ha hb

/-- Binary remainder, including a zero divisor. -/
theorem mod (ha : Feasible x (fun i ↦ (a i).bits)) (hb : Feasible x (fun i ↦ (b i).bits)) :
    Feasible x (fun i ↦ (a i % b i).bits) := op .mod ha hb

/-- Comparing two binary data values returns one Boolean bit. -/
theorem lt (ha : Feasible x (fun i ↦ (a i).bits)) (hb : Feasible x (fun i ↦ (b i).bits)) :
    Feasible x (fun i ↦ [decide (a i < b i)]) := by
  refine (op .lt ha hb).head.congr ?_
  intro i
  simp only [GeneratorBinary.value]
  cases decide (a i < b i) <;> rfl

/-- A fixed power uses only a fixed number of multiplications. -/
theorem pow (h : Feasible x (fun i ↦ (a i).bits)) (d : ℕ) :
    Feasible x (fun i ↦ (a i ^ d).bits) := by
  induction d with
  | zero => exact const _ (1 : ℕ).bits
  | succ d ih => exact (ih.mul h).congr fun _ ↦ by rw [pow_succ]

/-- A power of two with a unary exponent needs only one final high bit. -/
theorem two_pow (h : Feasible x (fun i ↦ tally (a i))) :
    Feasible x (fun i ↦ (2 ^ a i : ℕ).bits) := by
  have cap := h.tally_bound
  refine repeat_with (fun _ j ↦ (2 ^ j : ℕ).bits) h (const _ (1 : ℕ).bits) ?_ ?_
  · refine ((cap.reindex (fun v : Visit a ↦ v.1)).add (.const _ 1)).of_le ?_
    intro v
    rw [Nat.size_eq_bits_len, Nat.size_pow]
    exact Nat.succ_le_succ (Nat.le_of_lt_succ v.2.isLt)
  · let domain := fun v : (i : I) × Fin (a i) ↦ pack (x v.1)
      (pack (tally v.2.val) (2 ^ v.2.val : ℕ).bits)
    exact (id domain).snd.snd.twice.congr fun _ ↦ by rw [pow_succ']

end SpectralSoundness.Compute.Feasible

end
