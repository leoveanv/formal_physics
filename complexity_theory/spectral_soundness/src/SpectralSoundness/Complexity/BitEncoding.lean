/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Bitwise

/-!
# Bit strings in the input, output and registers

A packet construction can name a wire by its binary index. A string of such indices needs
boundaries, not one bit per possible wire. The streaming macros use the following conventions.

* `gammaEncode` writes the binary digits of `a + 1` most significant first, preceded by one
  zero for each digit after the first. Thus zero takes one bit. `gammaEncode_length` gives
  the exact length `2 * (a + 1).size - 1`, and `readGammaBits_append` shows that decoding
  consumes just that prefix, even if another field follows.
* `appendBits` builds an integer from left to right. In contrast, `bitStack` puts the next
  bit at the low end and uses the sentinel `1` for the empty stack.
* `taggedBits` pairs each bit with a continuation tag. A zero tag exposes the old register
  contents. By `packedNat_size_le`, saving `a` this way adds at most `1 + 2 * a.size` bits.

Source: `combinatorial_soundness` version 0.1.0, `Complexity/BitEncoding.lean`.
-/

public section

namespace SpectralSoundness.Complexity

/-- Canonical Elias-gamma encoding of `a : ℕ`: `(a + 1).size - 1` leading `false` bits followed
by the MSB-first binary expansion of `a + 1`, whose leading bit is `true`. -/
@[expose] def gammaEncode (a : ℕ) : List Bool :=
  let v := (a + 1).bits.reverse
  List.replicate (v.length - 1) false ++ v

/-- Length bounds for `gammaEncode a`: every codeword has length at least `1`, equals
`2 * (a + 1).size - 1` exactly, and is bounded above by `2 * (a + 1).size`. -/
theorem gammaEncode_length (a : ℕ) :
    1 ≤ (gammaEncode a).length ∧ (gammaEncode a).length = 2 * (a + 1).size - 1 ∧
      (gammaEncode a).length ≤ 2 * (a + 1).size := by
  have hs : 0 < (a + 1).size := Nat.size_pos.mpr (Nat.succ_pos a)
  simp only [gammaEncode, List.length_append, List.length_replicate, List.length_reverse,
    Nat.size_eq_bits_len]
  generalize (a + 1).size = w at hs ⊢
  omega

/-- Prefix decoder for the shifted Elias-gamma code used by `gammaEncode`: counts leading
`false` bits `z`, requires a `true` delimiter followed by at least `z` payload bits, and returns
the decoded natural number together with the remaining suffix. -/
@[expose] def readGammaBits (bs : List Bool) : Option (ℕ × List Bool) :=
  let z := (bs.takeWhile (· == false)).length
  match bs.drop z with
  | true :: rest =>
    if z ≤ rest.length then
      let a := (rest.take z).foldl (fun v t ↦ 2 * v + (if t then 1 else 0)) 1
      some (a - 1, rest.drop z)
    else none
  | _ => none

-- Every positive integer's MSB-first binary expansion begins with `true`, and folding its suffix
-- from initial accumulator `1` reconstructs the integer.
private theorem msb_suffix {a : ℕ} (ha : a ≠ 0) : ∃ tail : List Bool,
    a.bits.reverse = true :: tail ∧
    tail.foldl (fun v t ↦ 2 * v + (if t then 1 else 0)) 1 = a := by
  induction a using Nat.binaryRec' with
  | zero => contradiction
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn, List.reverse_cons]
    by_cases h : n = 0
    · subst n
      obtain rfl := hn rfl
      exact ⟨[], rfl, rfl⟩
    · obtain ⟨tail, ht, hv⟩ := ih h
      refine ⟨tail ++ [b], by simp [ht], ?_⟩
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, hv]
      cases b <;> rfl

-- Exactly `n` leading `false` bits precede a `true` delimiter.
private theorem zero_prefix (n : ℕ) (s : List Bool) :
    ((List.replicate n false ++ true :: s).takeWhile (· == false)).length = n := by
  induction n with
  | zero => simp
  | succ n _ => simp [List.replicate_succ]

/-- Prefix-free round-trip law: `readGammaBits` recovers `a` and leaves any trailing bit string
`rest` untouched. -/
theorem readGammaBits_append (a : ℕ) (rest : List Bool) :
    readGammaBits (gammaEncode a ++ rest) = some (a, rest) := by
  obtain ⟨tl, ht, hv⟩ := msb_suffix (Nat.succ_ne_zero a)
  simp only [gammaEncode, ht, List.length_cons, Nat.add_sub_cancel, List.append_assoc,
    List.cons_append, readGammaBits, zero_prefix]
  rw [List.drop_left' (List.length_replicate ..)]
  simp [hv]

/-- Sentinel-terminated binary bit stack: stores the head of the list at bit `0` and terminates
the empty stack with the strictly positive sentinel `1`. -/
@[expose] def bitStack : List Bool → ℕ
  | [] => 1
  | b :: bs => Nat.bit b (bitStack bs)

/-- Every sentinel-terminated `bitStack` is strictly positive. -/
theorem bitStack_pos (bs : List Bool) : 0 < bitStack bs := by
  induction bs with
  | nil => decide
  | cons b bs ih => rw [bitStack, Nat.bit_val]; omega

/-- Accumulate a big-endian list of bits `bs` onto a binary prefix `acc`, shifting left by one
bit per element. -/
@[expose] def appendBits (acc : ℕ) (bs : List Bool) : ℕ := bs.foldl (fun n b ↦ Nat.bit b n) acc

/-- Unfolding `appendBits` on a cons cell appends the head bit to the accumulator first. -/
@[simp] theorem appendBits_cons (n : ℕ) (b : Bool) (bs : List Bool) :
    appendBits n (b :: bs) = appendBits (Nat.bit b n) bs := rfl

/-- Appending two bit lists to `appendBits` folds them sequentially from left to right. -/
@[simp] theorem appendBits_append (n : ℕ) (a b : List Bool) :
    appendBits n (a ++ b) = appendBits (appendBits n a) b := List.foldl_append

/-- Feeding the MSB-first binary digits `n.bits.reverse` into `appendBits 0` recovers `n`. -/
theorem appendBits_reverse_bits (n : ℕ) : appendBits 0 n.bits.reverse = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih => rw [Nat.bits_append_bit n b hn, List.reverse_cons, appendBits_append, ih]; rfl

/-- On a nonzero prefix `a`, appending `bs` adds exactly `bs.length` to the binary bit length. -/
theorem appendBits_size (bs : List Bool) (a : ℕ) (ha : a ≠ 0) :
    (appendBits a bs).size = a.size + bs.length := by
  induction bs generalizing a with
  | nil => simp [appendBits]
  | cons b bs ih =>
    rw [appendBits_cons, ih _ (Nat.bit_ne_zero _ ha), Nat.size_bit (Nat.bit_ne_zero _ ha)]
    simp only [List.length_cons]
    omega

/-- Explicit payload formula for `readGammaBits` after stripping `z` leading `false` bits and the
`true` delimiter, expressed in terms of `appendBits`. -/
theorem readGammaBits_replicate_false (z : ℕ) (bs : List Bool) :
    readGammaBits (List.replicate z false ++ true :: bs) = if z ≤ bs.length then
      some (appendBits 1 (bs.take z) - 1, bs.drop z) else none := by
  simp only [readGammaBits, zero_prefix, List.drop_left' (List.length_replicate ..)]
  split
  · congr 2
    have f (v : ℕ) (t : Bool) : 2 * v + (if t then 1 else 0) = Nat.bit t v := by cases t <;> rfl
    simp only [f, appendBits]
  · rfl

/-- Self-delimiting register stack storing `bs` above an unmodified `tail`: a low `0` bit marks
the boundary of `tail`, while each pushed bit is wrapped with an odd continuation tag `1`. -/
@[expose] def taggedBits (tail : ℕ) : List Bool → ℕ
  | [] => 2 * tail
  | b :: bs => 2 * Nat.bit b (taggedBits tail bs) + 1

/-- Push the MSB-first binary expansion of `a` onto a delimiter-tagged register stack above
`tail`. -/
@[expose] def packedNat (a tail : ℕ) : ℕ := taggedBits tail a.bits.reverse

-- Doubling increases binary bit length by at most `1` (including at `x = 0`).
private theorem size_twice_le (x : ℕ) : (2 * x).size ≤ x.size + 1 :=
  Nat.le_trans (Nat.size_le_size (Nat.le_succ (2 * x)))
    (Nat.le_of_eq (Nat.size_bit (b := true) (n := x) (by simp)))

/-- Pushing `bs` onto a tagged register stack adds at most `1 + 2 * bs.length` bits to `tail`. -/
theorem taggedBits_size_le (tail : ℕ) (bs : List Bool) :
    (taggedBits tail bs).size ≤ tail.size + 1 + 2 * bs.length := by
  induction bs with
  | nil => exact size_twice_le _
  | cons b bs ih =>
    have hb : (Nat.bit b (taggedBits tail bs)).size ≤ (taggedBits tail bs).size + 1 := by
      cases b with
      | false => exact size_twice_le _
      | true => exact Nat.le_of_eq (Nat.size_bit (b := true) (by simp))
    have hi := Nat.size_bit (b := true) (n := Nat.bit b (taggedBits tail bs)) (by simp)
    change (Nat.bit true (Nat.bit b (taggedBits tail bs))).size ≤ _
    rw [hi, List.length_cons]
    omega

/-- Packing `a` above `tail` increases bit length by at most `1 + 2 * a.size`. -/
theorem packedNat_size_le (a tail : ℕ) : (packedNat a tail).size ≤ tail.size + 1 + 2 * a.size := by
  simpa [packedNat, Nat.size_eq_bits_len] using taggedBits_size_le tail a.bits.reverse

end SpectralSoundness.Complexity

end
