/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Complexity.BitEncoding
public import SpectralSoundness.Reduction.EvaluationCost

/-!
# Binary interface for reading one literal entry

A query names one word, not a row of the derived Hamiltonian. Its arity fixes the lengths
of the two basis strings. Unary precision makes the request itself pay for every requested
bit. A unary length lets the word contain arbitrary bits, including no bits at all.

* `LiteralQuery.encode_append_inj` recovers the query and its boundary uniquely. The exact
  length in `LiteralQuery.encode_length` gives the input to the clock in `LiteralClock`.
* `RatPair.parseWord_word` reads the existing two-sign, four-magnitude output format.
  Each magnitude has a unary length and low bit first. Parsing reverses its payload before
  the big-endian fold. Re-encoding checks canonical form, including reduced denominators.
* `RatPair.fits_word_length` supplies the width budget from the emitted bits alone.
-/

@[expose] public section

namespace SpectralSoundness.Reduction

/-- One entry of a positive-arity literal when used on the input promise. The format itself
also covers arity zero so that serialization never needs a validity decision. -/
structure LiteralQuery where
  /-- Number of ports, in the order used by the literal. -/
  arity : ℕ
  /-- Original literal payload, with no row or instance data attached. -/
  word : List Bool
  /-- Output basis assignment, indexing the matrix row. -/
  out : Fin arity → Fin 2
  /-- Input basis assignment, indexing the matrix column. -/
  src : Fin arity → Fin 2
  /-- Number of bits of absolute precision requested. -/
  precision : ℕ

namespace LiteralQuery

/-- Unary natural with a terminating zero, shared by requests and magnitude lengths. -/
def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]

/-- Consume one terminated unary count, failing if the delimiter is missing. -/
def readUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: tail => some (0, tail)
  | true :: bits => (readUnary bits).map fun t ↦ (t.1 + 1, t.2)

/-- The first zero ends the count even if more zeros immediately follow. -/
theorem readUnary_append (n : ℕ) (tail : List Bool) :
    readUnary (unary n ++ tail) = some (n, tail) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step : unary (n + 1) = true :: unary n := by rw [unary, List.replicate_succ]; rfl
    rw [step, List.cons_append, readUnary, ih]
    rfl

/-- One bit per port, from port zero upwards. -/
def basis {a : ℕ} (x : Fin a → Fin 2) : List Bool := List.ofFn fun i ↦ decide (x i = 1)

/-- Send arity, both assignments, precision, payload length and payload in that order. -/
def encode (q : LiteralQuery) : List Bool :=
  unary q.arity ++ basis q.out ++ basis q.src ++ unary q.precision ++
    unary q.word.length ++ q.word

/-- Three terminators are needed regardless of the number of ports and requested bits. -/
theorem encode_length (q : LiteralQuery) :
    q.encode.length = 3 * q.arity + q.precision + 2 * q.word.length + 3 := by
  simp only [encode, unary, basis, List.length_append, List.length_replicate,
    List.length_ofFn, List.length_cons, List.length_nil]
  omega

-- The suffix law, not just injectivity of isolated counts, separates adjacent fields.
private theorem unary_append_inj {m n : ℕ} {xs ys : List Bool}
    (h : unary m ++ xs = unary n ++ ys) : m = n ∧ xs = ys := by
  have eq := congrArg readUnary h
  rwa [readUnary_append, readUnary_append, Option.some.injEq, Prod.mk.injEq] at eq

-- Once both arities agree, the next boundary is fixed. Each bit determines its Fin 2 value.
private theorem basis_append_inj {a : ℕ} {x y : Fin a → Fin 2} {xs ys : List Bool}
    (h : basis x ++ xs = basis y ++ ys) : x = y ∧ xs = ys := by
  obtain ⟨hb, ht⟩ := List.append_inj h (by simp only [basis, List.length_ofFn])
  refine ⟨?_, ht⟩
  have bit : ∀ i j : Fin 2, decide (i = 1) = decide (j = 1) → i = j := by decide
  exact funext fun i ↦ bit _ _ (congrFun (List.ofFn_injective hb) i)

/-- A query is self-delimiting even when followed by an arbitrary continuation. -/
theorem encode_append_inj {q r : LiteralQuery} {xs ys : List Bool}
    (h : q.encode ++ xs = r.encode ++ ys) : q = r ∧ xs = ys := by
  obtain ⟨a, w, x, y, p⟩ := q
  obtain ⟨b, v, u, z, t⟩ := r
  simp only [encode, List.append_assoc] at h
  obtain ⟨rfl, ha⟩ := unary_append_inj h
  obtain ⟨rfl, hx⟩ := basis_append_inj ha
  obtain ⟨rfl, hy⟩ := basis_append_inj hx
  obtain ⟨rfl, hp⟩ := unary_append_inj hy
  obtain ⟨hlen, hw⟩ := unary_append_inj hp
  obtain ⟨rfl, ht⟩ := List.append_inj hw hlen
  exact ⟨rfl, ht⟩

/-- No two entry requests, even at different arities, share a machine input. -/
theorem encode_injective : Function.Injective encode := by
  intro q r h
  exact (encode_append_inj (xs := []) (ys := []) (by rw [h])).1

end LiteralQuery

namespace RatPair

open Complexity LiteralQuery

/-- Read the unary length and exactly that many low-bit-first digits of one magnitude. -/
def readBlock (bits : List Bool) : Option (ℕ × List Bool) := do
  let (n, rest) ← readUnary bits
  if n ≤ rest.length then some (appendBits 0 (rest.take n).reverse, rest.drop n) else none

-- A zero magnitude has empty payload. The same length argument covers that case.
private theorem readBlock_append (n : ℕ) (tail : List Bool) :
    readBlock (block n ++ tail) = some (n, tail) := by
  have h : block n ++ tail = unary n.size ++ (n.bits ++ tail) := by
    simp only [block, unary, List.append_assoc, List.cons_append, List.nil_append]
  have hl : n.size ≤ (n.bits ++ tail).length := by
    rw [List.length_append, Nat.size_eq_bits_len]
    exact Nat.le_add_right _ _
  rw [h, readBlock, readUnary_append]
  simp only [Option.bind_eq_bind, Option.bind_some, ite_eq_left hl,
    List.take_left' (Nat.size_eq_bits_len n), List.drop_left' (Nat.size_eq_bits_len n),
    appendBits_reverse_bits]

/-- Restore a signed numerator and its denominator from consecutive magnitude blocks. -/
def readFraction (negative : Bool) (bits : List Bool) : Option (ℚ × List Bool) := do
  let (n, bits) ← readBlock bits
  let (d, bits) ← readBlock bits
  return (mkRat (if negative then -(n : ℤ) else n) d, bits)

-- The two signs are stored at the front of the record, not inside the magnitude blocks.
private theorem readFraction_append (q : ℚ) (tail : List Bool) :
    readFraction (decide (q.num < 0)) (block q.num.natAbs ++ (block q.den ++ tail)) =
      some (q, tail) := by
  have sign : (if decide (q.num < 0) then -(q.num.natAbs : ℤ) else q.num.natAbs) = q.num := by
    simp only [decide_eq_true_iff]
    split <;> omega
  simp only [readFraction, readBlock_append, Option.bind_eq_bind, Option.bind_some, sign,
    Rat.mkRat_self]
  rfl

/-- Recover both rational components and the suffix following the fourth magnitude. -/
def readWord : List Bool → Option (RatPair × List Bool)
  | r :: i :: bits => do
    let (re, bits) ← readFraction r bits
    let (im, bits) ← readFraction i bits
    return (⟨re, im⟩, bits)
  | _ => none

/-- The two signs and four blocks determine the pair and the boundary of its record. -/
theorem readWord_append (z : RatPair) (tail : List Bool) :
    readWord (z.word ++ tail) = some (z, tail) := by
  simp only [word, List.append_assoc, List.cons_append, List.nil_append, readWord,
    readFraction_append, Option.bind_eq_bind, Option.bind_some]
  rfl

/-- Accept exactly one canonical pair. Re-encoding rejects, for example, a zero denominator. -/
def parseWord (bits : List Bool) : Option RatPair := do
  let (z, []) ← readWord bits | none
  if bits = z.word then some z else none

/-- Whole-tape decoding recovers a machine's exact answer, without a rounding step. -/
theorem parseWord_word (z : RatPair) : parseWord z.word = some z := by
  have h : readWord z.word = some (z, []) := by simpa using readWord_append z []
  rw [parseWord, h]
  simp

/-- A successful parse certifies the exact tape, excluding padding and noncanonical forms. -/
theorem parseWord_eq_some_iff {bits : List Bool} {z : RatPair} :
    parseWord bits = some z ↔ bits = z.word := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.symm ▸ parseWord_word z⟩
  unfold parseWord at h
  obtain ⟨⟨w, tail⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
  cases tail with
  | cons => contradiction
  | nil =>
    change (if bits = w.word then some w else none) = some z at he
    split at he
    · cases he
      assumption
    · contradiction

/-- The two numerator magnitudes and both denominators fit the single emitted record. -/
theorem fits_word_length (z : RatPair) : z.fits z.word.length := by
  have h := scan_fits [z] ⟨0, Nat.zero_lt_succ 0⟩
  rw [scan_value] at h
  simpa [tableWord] using h

end RatPair

end SpectralSoundness.Reduction

end
