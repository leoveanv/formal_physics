/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Served
public import SpectralSoundness.Compute.Fibers
public import SpectralSoundness.Physical.SymmetryEntry
public import SpectralSoundness.Packets.Alphabet

/-!
# Bounded views of a large routing table

At one site the actual packet positions are numbered from zero in
increasing source order. The source name at such an offset may grow
with the input. Its equality pattern, in contrast, is bounded by the
fixed slot count. Across two selected sites this comparison must use
the same source names.

For a symmetry row keep one joint mask per visible source, in source
order. For a color factor the row mask instead records, in operand order,
the positions occupied by each port of that particular input row.
An absent port produces an empty mask, never removal of the row.

* `owner`, `profile` and `rowMask` retain precisely the relevant source comparisons.
* `address` and `payloadBasis` enumerate all data registers, including spectators.
-/

@[expose] public section

namespace SpectralSoundness.Access

open Packets Compute Physical

/-- All label coordinates of a site at fixed packet parameters. -/
abbrev Labels (G B : ℕ) (F : Type) := Fin (2 * G - 1) × Fin B → F

/-- Payload position in a fixed alphabet, without the unbounded source name. -/
abbrev Position (G B : ℕ) (F : Type) := Fin (2 * G - 1) × Fin B × F

/-- An entire payload including inactive cells. -/
abbrev Payload (G B : ℕ) (F : Type) := Position G B F → F

/-- Dimension of one block in the fixed site coordinates. -/
abbrev dim (G B : ℕ) : ℕ := (B * B ^ B) ^ ((2 * G - 1) * B)

/-- A Boolean mask for every port and slot. The two axes are not transposed. -/
abbrev Mask (a B : ℕ) := Fin a → Fin B → Bool

/-- Concatenated rows of Boolean data. The framing preserves even empty rows. -/
def maskBits {a B : ℕ} (u : Mask a B) : Bits :=
  words (List.ofFn fun i ↦ List.ofFn (u i))

/-- The mask has a packet at at least one of the selected positions. -/
def visible {a B : ℕ} (u : Mask a B) : Bool := decide (∃ i j, u i j = true)

variable {N G B g a : ℕ} {F I : Type} (p : Plan N G B g F I)

/-- Number a physical slot by its column offset. -/
def offset (w : Fin N) : SiteSlots p.count w ≃ Fin B :=
  siteSlotsEquiv p.count p.colSum w

/-- Recover the source at a given offset. This ignores just its within-source ordinal. -/
def owner (w : Fin N) (b : Fin B) : Fin N := ((offset p w).symm b).1

/-- Track one source jointly across the selected symmetry sites. -/
def sourceMask (u : Fin a → Fin N) (x : Fin N) : Mask a B :=
  fun i b ↦ decide (owner p (u i) b = x)

/-- Nonempty blocks in the original source order. -/
def profile (u : Fin a → Fin N) : List (Mask a B) :=
  (List.ofFn (sourceMask p u)).filter visible

/-- Track the equality classes of sources at a single site. -/
def partition (w : Fin N) : Mask B B :=
  fun b c ↦ decide (owner p w b = owner p w c)

/-- A separate row mask for each original occurrence in the selected color. -/
def rowMask (w : Fin N) (i : I) : Mask (p.row i).arity B :=
  fun j b ↦ decide (owner p w b = (p.row i).ports j)

/-- Flatten the slot coordinate, retaining the role and register. -/
def address (w : Fin N) : p.Address w ≃ Position G B F :=
  (Equiv.refl _).prodCongr ((offset p w).prodCongr (Equiv.refl _))

/-- Read fixed-coordinate labels on the actual site. -/
def labelsAt (w : Fin N) (l : Labels G B F) : p.Labels w :=
  fun z ↦ l (z.1, offset p w z.2)

/-- Read fixed-coordinate payloads on the actual site. -/
def payloadAt (w : Fin N) (z : Payload G B F) : p.Payload w :=
  z ∘ address p w

/-- One complete packet in role-major order. -/
def packet {G B : ℕ} (e : F ≃ Fin B) (v : Fin (dim G B)) (j : Fin (2 * G - 1)) (b : Fin B) :
    F × (F → F) :=
  (packetEquiv e).symm (finFunctionFinEquiv.symm v (finProdFinEquiv (j, b)))

/-- The labels of a basis word do not depend on the layout of other sites. -/
def labels {G B : ℕ} (e : F ≃ Fin B) (v : Fin (dim G B)) : Labels G B F :=
  fun jb ↦ (packet e v jb.1 jb.2).1

/-- All data digits, in precisely the same order as the labels. -/
def payload {G B : ℕ} (e : F ≃ Fin B) (v : Fin (dim G B)) : Payload G B F :=
  fun jbr ↦ (packet e v jbr.1 jbr.2.1).2 jbr.2.2

/-- Intermediates for arithmetic matrix multiplication, with field mask as
the innermost address coordinate. -/
def payloadBasis {G B : ℕ} (e : F ≃ Fin B) :
    Fin (Physical.Plan.colorPayloadDimension G B) ≃ Payload G B F :=
  let slots := (Equiv.refl (Fin B)).prodCongr e
  let addr := ((Equiv.refl (Fin (2 * G - 1))).prodCongr
    (slots.trans finProdFinEquiv)).trans finProdFinEquiv
  ((addr.arrowCongr e).trans finFunctionFinEquiv).symm

end SpectralSoundness.Access

end
