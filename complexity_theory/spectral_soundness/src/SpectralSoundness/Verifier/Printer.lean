/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Schedule
import SpectralSoundness.Verifier.Duplicate
import SpectralSoundness.Verifier.Grid

/-!
# Printing copies and the majority network

Read the original gate tape and compute the odd count from the length
of this same input. Enumerate the disjoint copies and the array gates
in their actual chronological order. The width, zero-wire list and
readout location are computed from the same register numbering.

* `amplify_bits` produces the amplified circuit data by one uniform computation.
-/

public section

namespace SpectralSoundness.Verifier

open Compute

-- All scratch precedes the designated output, which is the final extra wire.
private theorem output_index (m d : ℕ) :
    (Vote.output m d).val = m * d + (m + 1) * (m + 1) := by
  rfl

/-- Binary working record of the amplified program, uniformly in the initial
circuit. The size of the work register is itself computed in unary. -/
theorem amplify_bits (B : ℕ) :
    Feasible Circuit.encode (fun V ↦ (amplified B V).bits) := by
  have copies := repetitions_feasible B
  have decode := Circuit.decode_feasible
  have wires : Feasible Circuit.encode (fun V ↦ tally V.wires) := decode.fst
  have output : Feasible Circuit.encode (fun V ↦ tally V.output.val) := decode.snd.snd.fst
  have one := Feasible.const Circuit.encode (tally 1)
  have size := copies.tally_mul wires
  have stride := copies.tally_add one
  have aux := stride.tally_mul stride
  have width := size.tally_add (aux.tally_add one)
  have final : Feasible Circuit.encode
      (fun V ↦ tally (Vote.output (repetitions B V) V.wires).val) :=
    (size.tally_add aux).congr fun V ↦ by rw [output_index]
  have first := Vote.copies_bits (V := fun V ↦ V) copies decode
  have zeros := Vote.zeros_bits (V := fun V ↦ V) copies decode
  have last := Vote.grid_bits (d := Circuit.wires) (repetitions_pos B) Circuit.output
    copies wires output
  have steps : Feasible Circuit.encode (fun V ↦ stepBits (amplified B V).steps) := by
    refine (first.append last).congr fun V ↦ ?_
    exact (series_append Step.bits _ _).symm
  exact width.pair (zeros.pair (final.pair steps))

end SpectralSoundness.Verifier

end
