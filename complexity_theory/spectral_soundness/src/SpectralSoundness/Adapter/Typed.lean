/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Adapter.Record
public import SpectralSoundness.Generator.Typed
public import SpectralSoundness.Positive.PromotionLayout

/-!
# Occurrence-by-occurrence agreement of scalar promotion

The transducer traverses the actual list with a zero-based counter. Its fresh address
is the binary header value plus the counter, whether or not a previous row was scalar.
The typed adapter uses a dependent port count. Erase that count only after comparing
the lists of ordered operands, not their underlying sets.

* `inputRows_promoted` identifies the entire list including all tags and literal bits.
* `encode_promoted` transports the raw output to the precise next machine input.
-/

public section

namespace SpectralSoundness.Generator

open Input

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n)
    (hk : 2 ≤ k)

private theorem row_eq {r s : Row} (wires : r.wires = s.wires) (word : r.word = s.word) :
    r = s := by
  cases r
  cases s
  exact congrArg₂ Row.mk wires word

-- Taking values after collecting the typed ports makes both arity cases uniform.
private theorem row_wires (i : Fin H.M) :
    (inputRow H i).wires = (List.ofFn (H.layout.wires i).toFun).map Fin.val := by
  rw [List.map_ofFn, List.ofFn_eq_map]
  rfl

/-- Prefixing a tag changes no existing bits, including leading zeros.
A unary zero is treated as an ordinary nonempty occurrence. -/
theorem inputRow_promoted (i : Fin H.M) :
    inputRow (promoteScalars H hk) i = promotedRecord n i.val (inputRow H i) := by
  have length : (inputRow H i).wires.length = (H.arity i).val := by
    simp [inputRow]
  by_cases h : (H.arity i).val = 0
  · have empty := List.length_eq_zero_iff.mp (length.trans h)
    obtain ⟨_, hw, he⟩ := promoteScalars_of_zero H hk i h
    rw [promotedRecord, ite_eq_left empty]
    refine row_eq ?_ hw
    exact (row_wires (promoteScalars H hk) i).trans (congrArg (List.map Fin.val) he)
  · have ne : (inputRow H i).wires ≠ [] :=
      fun z ↦ h (length.symm.trans (List.length_eq_zero_iff.mpr z))
    obtain ⟨_, hw, he⟩ := promoteScalars_of_pos H hk i (Nat.pos_of_ne_zero h)
    rw [promotedRecord, ite_eq_right ne]
    refine row_eq ?_ hw
    refine (row_wires (promoteScalars H hk) i).trans
      ((congrArg (List.map Fin.val) he).trans ?_)
    change _ = (inputRow H i).wires
    rw [row_wires H i, List.map_ofFn, List.map_ofFn]
    rfl

/-- Map the physical index, not the rank among scalar or active occurrences. -/
theorem inputRows_promoted :
    inputRows (promoteScalars H hk) = (inputRows H).mapIdx (promotedRecord n) := by
  apply List.ext_getElem
  · rw [List.length_mapIdx, inputRows_length, inputRows_length, promoteScalars_M]
  intro i hi hj
  rw [List.getElem_mapIdx]
  simp only [inputRows, List.getElem_map, List.getElem_finRange]
  exact inputRow_promoted H hk _

/-- The promoted input header, record order, lengths and literal encodings all
agree with the uncompressed second-stage input. -/
theorem encode_promoted :
    encodeInput (promoteScalars H hk) =
      inputBits (n + (inputRows H).length) ((inputRows H).mapIdx (promotedRecord n)) := by
  rw [encodeInput_eq_inputBits, inputRows_promoted, inputRows_length]

end SpectralSoundness.Generator

end
