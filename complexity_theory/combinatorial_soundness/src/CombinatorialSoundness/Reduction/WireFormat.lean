/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Complexity.BitEncoding
public import CombinatorialSoundness.Reduction.EncodeInput
public import CombinatorialSoundness.Reduction.ParseHamiltonianSpec

/-!
# Length-prefixed wire format for Hamiltonian specifications and inputs

This module defines the canonical bit-level framing for version-one `HamiltonianSpec` streams,
proves exact inversion against `parseHamiltonianSpec`, and provides the row-wise decomposition
and length lower bounds for `encodeInput`.

## Role in the argument

The polynomial-time swap-sampler generator emits a bit string equal to `encodeSpecBits s` for
its target specification `s : HamiltonianSpec`. `parseHamiltonianSpec_encodeSpecBits` certifies
that the parser recovers `s` verbatim, closing the wire-format interface between the bit-RAM
generator and `decodeSwapSampler`. On the input side, `encodeInput_eq_rows` and
`encodeInput_size_bounds` tie the canonical input bit tape to per-check rows and guarantee that
the check count `H.M` and ambient site-count bit width `(n + 1).size` never exceed the input
tape length.

## Mathematical objects and key invariants

- **Counted list framing (`encodeFrame`, `readFrame`)**: encodes a list `xs` as its Elias-gamma
  length followed by the concatenated item encodings. Whenever every item encoding is nonempty
  and prefix-decodable, `readFrame_append` recovers `xs` and preserves any trailing suffix.
- **Specification envelope (`encodeSpecBits`)**: serializes version tag `1`, mode selector
  `s.mode.val` (in `Fin 4`), and three nested counted levels of Elias-gamma natural numbers
  `s.blocks`, with no trailing padding.
- **Input row layout (`encodeInputRow`)**: isolates the wire encoding of a single check `i`
  (arity, ordered wire indices, word length, and raw literal bits) so `encodeInput H` factors
  definitionally as `gammaEncode n ++ gammaEncode H.M ++ (List.ofFn (encodeInputRow H)).flatten`.

## Main declarations

- `encodeFrame`, `readFrame`, `readFrame_append`: generic length-prefixed framing and round-trip.
- `encodeSpecBits`, `parseHamiltonianSpec_encodeSpecBits`: canonical `HamiltonianSpec` wire
  encoding and exact parser inversion.
- `encodeInputRow`, `encodeInput_eq_rows`, `encodeInput_size_bounds`: per-check input encoding
  and input-length lower bounds.
-/

public section

namespace CombinatorialSoundness.Reduction

open Complexity

/-- Length-prefixed serialization of a list `xs`, emitting an Elias-gamma count (including for
the empty list) followed by the concatenated encodings `f` of its elements. -/
@[expose] def encodeFrame {α : Type} (f : α → List Bool) (xs : List α) : List Bool :=
  gammaEncode xs.length ++ (xs.map f).flatten

/-- Canonical wire-format bit string for a version-one `HamiltonianSpec`: version `1`, mode
selector `s.mode.val`, and three nested length-prefixed levels of Elias-gamma naturals with no
trailing padding. -/
@[expose] def encodeSpecBits (s : HamiltonianSpec) : List Bool :=
  gammaEncode 1 ++ gammaEncode s.mode.val ++
    encodeFrame (encodeFrame (encodeFrame gammaEncode)) s.blocks

/-- Length-prefixed frame decoder matching the internal `frame` combinator of
`parseHamiltonianSpec`: reads an Elias-gamma item count `n`, checks `n ≤ rest.length`, and runs
`parseHamiltonianSpec.many p n`. -/
@[expose] def readFrame {α : Type} (p : List Bool → Option (α × List Bool))
    (x : List Bool) : Option (List α × List Bool) := do
  let (n, rest) ← readGammaBits x
  if n ≤ rest.length then parseHamiltonianSpec.many p n rest else none

-- Repeating a prefix-free item decoder `xs.length` times recovers `xs` and the trailing suffix.
private theorem many_encode {α : Type} {p : List Bool → Option (α × List Bool)}
    {f : α → List Bool} (h : ∀ a tl, p (f a ++ tl) = some (a, tl))
    (xs : List α) (tl : List Bool) :
    parseHamiltonianSpec.many p xs.length ((xs.map f).flatten ++ tl) = some (xs, tl) := by
  induction xs generalizing tl with
  | nil => rfl
  | cons a xs ih => simp [parseHamiltonianSpec.many, List.append_assoc, h, ih]

-- Nonempty item encodings ensure the flattened payload is at least as long as the item count.
private theorem count_le_flatten {α : Type} {f : α → List Bool}
    (h : ∀ a, 1 ≤ (f a).length) (xs : List α) : xs.length ≤ (xs.map f).flatten.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_cons, List.length_append]
    have := h a
    omega

-- Every framed list is nonempty because its leading Elias-gamma length prefix has length ≥ 1.
private theorem encodeFrame_pos {α : Type} (f : α → List Bool) (xs : List α) :
    1 ≤ (encodeFrame f xs).length :=
  (gammaEncode_length _).1.trans (List.length_append .. ▸ Nat.le_add_right ..)

/-- Prefix-free round-trip law for counted frames: if `p` inverts `f` on any suffix and every
`f a` is nonempty, then `readFrame p` recovers `xs` and preserves any trailing suffix `tl`. -/
theorem readFrame_append {α : Type} {p : List Bool → Option (α × List Bool)}
    {f : α → List Bool} (h : ∀ a tl, p (f a ++ tl) = some (a, tl))
    (hf : ∀ a, 1 ≤ (f a).length) (xs : List α) (tl : List Bool) :
    readFrame p (encodeFrame f xs ++ tl) = some (xs, tl) := by
  have hc : xs.length ≤ ((xs.map f).flatten ++ tl).length :=
    (count_le_flatten hf xs).trans (by simp)
  simp only [readFrame, encodeFrame, List.append_assoc, readGammaBits_append]
  change (if _ then parseHamiltonianSpec.many p xs.length _ else none) = _
  rw [ite_eq_left hc, many_encode h]

/-- Exact wire-format round-trip: `parseHamiltonianSpec` decodes `encodeSpecBits s` back to
`some s` for every `HamiltonianSpec`. -/
theorem parseHamiltonianSpec_encodeSpecBits (s : HamiltonianSpec) :
    parseHamiltonianSpec (encodeSpecBits s) = some s := by
  obtain ⟨m, bs⟩ := s
  -- Compose the three nested counted-frame round-trip laws from inner naturals outward.
  have h₁ := readFrame_append readGammaBits_append (fun a ↦ (gammaEncode_length a).1)
  have h₂ := readFrame_append h₁ (encodeFrame_pos _)
  have h₃ := readFrame_append h₂ (encodeFrame_pos _) bs []
  simp only [List.append_nil] at h₃
  unfold parseHamiltonianSpec
  -- Re-express the local `readNat`/`frame` let-bindings as `readGammaBits` and `readFrame`.
  change (do
    let (version, w₁) ← readGammaBits (encodeSpecBits ⟨m, bs⟩)
    let (mode, w₂) ← readGammaBits w₁
    let (sections, rest) ← readFrame (readFrame (readFrame readGammaBits)) w₂
    if version = 1 ∧ rest = [] then
      if hm : mode < 4 then some (HamiltonianSpec.mk ⟨mode, hm⟩ sections)
      else none
    else none) = _
  simp [encodeSpecBits, List.append_assoc, readGammaBits_append, h₃, m.isLt]

section Input

variable {Γ : LocalLiteralLanguage} {k din n : ℕ} (H : InputHamiltonianSpec Γ k din n)

/-- Canonical bit-string encoding of a single check `i : Fin H.M`: its Elias-gamma arity,
ordered wire indices, literal-word length, and raw literal bits. -/
@[expose] def encodeInputRow (i : Fin H.M) : List Bool :=
  gammaEncode (H.arity i).val ++
    (List.ofFn (fun j : Fin (H.arity i).val ↦ gammaEncode (H.layout.wires i j).val)).flatten ++
    gammaEncode (H.word i).length ++ H.word i

/-- Definitional decomposition of `encodeInput H` into the two header fields (`n` and `H.M`)
followed by the flattened check rows `encodeInputRow H`. -/
theorem encodeInput_eq_rows : encodeInput H = gammaEncode n ++ gammaEncode H.M ++
    (List.ofFn (encodeInputRow H)).flatten := rfl

-- Flattening `m` nonempty lists produces a list of length at least `m`.
private theorem count_le_ofFn {α : Type} {m : ℕ} {f : Fin m → List α}
    (hf : ∀ i, 1 ≤ (f i).length) : m ≤ (List.ofFn f).flatten.length := by
  generalize hs : List.ofFn f = xs
  have hl : xs.length = m := hs ▸ List.length_ofFn
  have hp (s) (h : s ∈ xs) : 1 ≤ s.length := by
    subst xs
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    exact hf i
  rw [← hl]
  clear hs hl
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h₁ := hp a (.head _)
    have h₂ := ih fun s h ↦ hp s (.tail _ h)
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

/-- Basic input-length lower bounds: both the check count `H.M` and the site-count bit width
`(n + 1).size` are bounded above by `(encodeInput H).length`. -/
theorem encodeInput_size_bounds : H.M ≤ (encodeInput H).length ∧
    (n + 1).size ≤ (encodeInput H).length := by
  have hc := count_le_ofFn (f := encodeInputRow H) fun i ↦ by
    have := (gammaEncode_length (H.arity i).val).1
    simp only [encodeInputRow, List.length_append]
    omega
  rw [encodeInput_eq_rows]
  simp only [List.length_append]
  have := gammaEncode_length n
  omega

end Input

end CombinatorialSoundness.Reduction

end
