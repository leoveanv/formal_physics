/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Numbers

/-!
# Exact rational pairs on the bit tape

The external word puts both signs first, whereas the working representation
keeps each sign with its numerator. Each magnitude has a unary length field,
so even a zero numerator with no payload leaves the next field unambiguous.

* `emit_pair` writes the canonical word from the two working fractions.
* `read_pair` consumes one word and returns the untouched suffix alongside the pair.
* `import_pair` reads a standalone word.
-/

public section

namespace SpectralSoundness.Compute.Feasible

open Reduction Complexity Generator

variable {I : Type} {x y : I → Bits} {z : I → RatPair}

-- Measuring the binary payload gives exactly the unary prefix of the external block.
private theorem block_eq_sized (a : ℕ) : RatPair.block a = sized a.bits := by
  rw [sized, Nat.size_eq_bits_len]
  rfl

/-- Write both signs, then the numerator and denominator magnitudes of each part. -/
theorem emit_pair (h : Feasible x (fun i ↦ components (z i))) :
    Feasible x (fun i ↦ (z i).word) := by
  have re : Feasible x (fun i ↦ fraction (z i).re) := h.fst
  have im : Feasible x (fun i ↦ fraction (z i).im) := h.snd
  have signs := re.numerator.sign.cons_bit im.numerator.sign
  have real := (signs.append re.numerator.magnitude.sized_word).append re.denominator.sized_word
  simpa only [RatPair.word, block_eq_sized] using
    (real.append im.numerator.magnitude.sized_word).append im.denominator.sized_word

-- The zero terminator is part of the length field, not part of the payload.
private theorem read_sized {u : I → Bits} (h : Feasible x (fun i ↦ sized (u i) ++ y i)) :
    Feasible x (fun i ↦ pack (u i) (y i)) := by
  apply unary_block
  exact h.congr fun i ↦ by rw [sized, List.append_assoc, List.cons_append]

/-- Read one canonical pair and preserve the exact suffix, including an empty suffix. -/
theorem read_pair (h : Feasible x (fun i ↦ (z i).word ++ y i)) :
    Feasible x (fun i ↦ pack (components (z i)) (y i)) := by
  simp only [RatPair.word, block_eq_sized, List.append_assoc, List.cons_append,
    List.nil_append] at h
  have real_num := read_sized h.tail.tail
  have real_den := read_sized real_num.snd
  have imag_num := read_sized real_den.snd
  have imag_den := read_sized imag_num.snd
  have re := (h.head.cons_bit real_num.fst).pair real_den.fst
  have im := (h.tail.head.cons_bit imag_num.fst).pair imag_den.fst
  exact (re.pair im).pair imag_den.snd

/-- Recover both working fractions from an entire canonical word. -/
theorem import_pair (h : Feasible x (fun i ↦ (z i).word)) :
    Feasible x (fun i ↦ components (z i)) :=
  (read_pair (h.append (nil x))).fst

end SpectralSoundness.Compute.Feasible

end
