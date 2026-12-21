/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Natural
public import SpectralSoundness.Compute.Batch
public import SpectralSoundness.Compute.Enumerate
public import SpectralSoundness.Compute.Estimates
public import SpectralSoundness.Compute.Index
public import SpectralSoundness.Compute.Fold
public import SpectralSoundness.Reduction.LiteralQuery

/-!
# Working encodings of signed and rational values

Integers carry a sign and a low-bit-first magnitude, so zero has a
single encoding. A rational is represented by its actual numerator and
positive denominator. This format is used only inside the framed machine;
the external reader and dense output use the existing rational-pair word,
with both signs before the four delimited magnitudes.

* `signed`, `fraction` and `components` encode the nested working data.
* `numerator` and `denominator` project the two fraction fields.
-/

@[expose] public section

namespace SpectralSoundness.Compute

open Reduction

/-- Sign bit followed by the canonical binary magnitude. -/
def signed (z : ℤ) : Bits := decide (z < 0) :: z.natAbs.bits

/-- Reduced signed numerator and unsigned denominator. -/
def fraction (q : ℚ) : Bits := pack (signed q.num) q.den.bits

/-- Paired real and imaginary parts in working format. -/
def components (z : RatPair) : Bits := pack (fraction z.re) (fraction z.im)

namespace Feasible

variable {I : Type} {x : I → Bits} {z : I → ℤ} {q : I → ℚ}

/-- Extract the sign of a signed operand. -/
theorem sign (h : Feasible x (fun i ↦ signed (z i))) :
    Feasible x (fun i ↦ [decide (z i < 0)]) := h.head

/-- Extract the unsigned magnitude. -/
theorem magnitude (h : Feasible x (fun i ↦ signed (z i))) :
    Feasible x (fun i ↦ (z i).natAbs.bits) := h.tail

/-- Reassemble the integer with the sign bit computed for the actual result. -/
theorem integer (hs : Feasible x (fun i ↦ [decide (z i < 0)]))
    (hm : Feasible x (fun i ↦ (z i).natAbs.bits)) :
    Feasible x (fun i ↦ signed (z i)) := hs.cons_bit hm

/-- Project the actual reduced numerator. -/
theorem numerator (h : Feasible x (fun i ↦ fraction (q i))) :
    Feasible x (fun i ↦ signed (q i).num) := h.fst

/-- Project the actual reduced denominator. -/
theorem denominator (h : Feasible x (fun i ↦ fraction (q i))) :
    Feasible x (fun i ↦ (q i).den.bits) := h.snd

end Feasible

end SpectralSoundness.Compute

end
