/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.List.Induction
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Linarith

/-!
# Compact integer bit-packing and ceiling square roots

This module collects two small, self-contained natural-number encodings used by the swap-sampler
specification serializer and decoder:

- **Sentinel-prefixed bit-word packing (`packedWord`)**: start at `1` and append the bits of the
  word in order. Even leading `false` bits survive: the position of the highest `1` gives the
  word length. The resulting binary strings are not prefix-free; the wire format frames the
  packed natural with an Elias-gamma code.
- **Integer ceiling square root (`ceilRoot`)**: computes `⌈√a⌉` cleanly in `ℕ`, used to pick the
  side length of the padded square grid of active wires in the swap-sampler host and small-instance
  branch.

## Role in the argument

`SwapSampler.Preprocessing`, `SwapSampler.Fallback`, and the bit-RAM check generator serialize
local-literal words with `packedWord` and size the active-wire square grid with `ceilRoot`. The
roundtrip theorem `packedWord_roundtrip` matches the exact decoding formula inside
`SwapSampler.Decode`, and `le_ceilRoot_sq` / `ceilRoot_sq_le` bound the grid padding overhead by at
most a factor of `4`.

## Main declarations

- `packedWord`: sentinel-prefixed natural-number encoding of a `List Bool`.
- `packedWord_pos`: every packed word is strictly positive (`0 < packedWord w`).
- `packedWord_roundtrip`: extracting bits `log2 - 1` down to `0` recovers the original word.
- `ceilRoot`: integer ceiling square root `⌈√a⌉`.
- `le_ceilRoot_sq`, `ceilRoot_sq_le`: sharp lower bound `a ≤ ceilRoot a ^ 2` and factor-4 upper
  bound `ceilRoot a ^ 2 ≤ 4 * a` for `0 < a`.
-/

public section

namespace CombinatorialSoundness.Complexity

/-- Encode a bit string `w : List Bool` as a strictly positive natural number by prepending a
highest-bit sentinel `1` followed by the bits of `w` in most-significant-bit first order. -/
@[expose] def packedWord (w : List Bool) : ℕ :=
  w.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) 1

-- Appending one bit shifts the accumulated integer left by one bit and inserts the new LSB.
private theorem pack_append (w : List Bool) (b : Bool) :
    packedWord (w ++ [b]) = 2 * packedWord w + if b then 1 else 0 := by
  simp [packedWord, List.foldl_append]

/-- Every `packedWord w` is strictly positive because of its leading sentinel bit `1`. -/
theorem packedWord_pos (w : List Bool) : 0 < packedWord w := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w b ih => rw [pack_append]; omega

-- Appending one bit to a positive integer increments `log2` by `1` and places `b` at bit `0`.
private theorem unpack_append (u : ℕ) (hu : 0 < u) (b : Bool) :
    let t := 2 * u + if b then 1 else 0
    (List.range t.log2).reverse.map t.testBit =
      (List.range u.log2).reverse.map u.testBit ++ [b] := by
  intro t
  have hd : t / 2 = u := by dsimp [t]; split <;> omega
  have hl : t.log2 = u.log2 + 1 := by
    rw [Nat.log2_def t, ite_eq_left (show 2 ≤ t by dsimp [t]; split <;> omega), hd]
  have hb : t.testBit 0 = b := by cases b <;> simp [t, Nat.testBit_zero]
  rw [hl, List.range_succ_eq_map]
  simp [← List.map_reverse, List.map_map, Function.comp_def, Nat.testBit_succ, hd, hb]

/-- Reading the `log2` bits strictly below the sentinel bit in MSB-first order recovers `w`
exactly, matching the literal-word unpacking formula in `decodeSwapSampler`. -/
theorem packedWord_roundtrip (w : List Bool) :
    (List.range (packedWord w).log2).reverse.map (packedWord w).testBit = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => rw [pack_append, unpack_append _ (packedWord_pos w), ih]

/-- Integer ceiling square root `⌈√a⌉`, matching the swap-sampler decoder's grid side-length
convention. -/
@[expose] def ceilRoot (a : ℕ) : ℕ := if a.sqrt * a.sqrt = a then a.sqrt else a.sqrt + 1

/-- Lower bound: the square of `ceilRoot a` is at least `a`. -/
theorem le_ceilRoot_sq (a : ℕ) : a ≤ ceilRoot a ^ 2 := by
  unfold ceilRoot
  split
  · rename_i h; rw [sq, h]
  · exact (Nat.lt_succ_sqrt' a).le

/-- Upper bound: for positive `a`, rounding up to a perfect square multiplies `a` by at most
`4`. -/
theorem ceilRoot_sq_le (a : ℕ) (ha : 0 < a) : ceilRoot a ^ 2 ≤ 4 * a := by
  have ht := Nat.sqrt_pos.mpr ha
  have hs := Nat.sqrt_le a
  unfold ceilRoot
  split
  · nlinarith only [hs]
  · have h : a.sqrt + 1 ≤ 2 * a.sqrt := by omega
    nlinarith only [Nat.mul_self_le_mul_self h, hs]

end CombinatorialSoundness.Complexity

end
