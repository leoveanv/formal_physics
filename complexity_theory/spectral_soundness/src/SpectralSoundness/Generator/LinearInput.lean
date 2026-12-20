/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Correctness
public import SpectralSoundness.Reduction.Incidence

/-!
# Tape bounds for the graph passes

The header alone cannot pay for a traversal of the ambient register. Instead, charge
one field to every occurrence and one operand code to every distinct active name.
The original occurrence count includes repeated and empty rows. The side-two convention
is paid for by the nonempty tape even when no operand occurs.

* `occurrences_le_length` and `active_lt_length` transfer the scan bounds to `encodeInput`.
* `siteCount_le_four_length` bounds all site loops, including the scalar-only case.
* `dictionaryClock_correct` identifies the dictionary produced by the preprocessing
  machine. Later graph passes use the typed names and port lists, not an array of size n.
-/

public section

namespace SpectralSoundness.Generator

open Input Complexity

/-- Budget of the existing clocked preprocessing machine on a tape of length L. -/
@[expose] def dictionaryClock (k L : ℕ) : ℕ :=
  (tableCompiler k).C * (L + 1) ^ (tableCompiler k).d

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n)

/-- Count the original rows before discarding scalar occurrences. -/
theorem occurrences_le_length : H.M ≤ (encodeInput H).length := by
  rw [encodeInput_eq_inputBits, ← inputRows_length H]
  exact count_le_input_length _ _

/-- The extra header bits give strict headroom even when all operand names differ. -/
theorem active_lt_length : (activeWires H).length < (encodeInput H).length := by
  rw [encodeInput_eq_inputBits, ← generatorActive_inputRows, generatorActive, Finset.length_sort]
  exact active_lt_input_length _ _

/-- Comparing original identifiers only needs words as long as the input tape. -/
theorem activeName_size_le_length {w : ℕ} (hw : w ∈ activeWires H) :
    w.size ≤ (encodeInput H).length := by
  rw [← generatorActive_inputRows, generatorActive, Finset.mem_sort] at hw
  rw [encodeInput_eq_inputBits]
  exact wire_size_le_input_length _ _ _ hw

/-- Even a wire name at a single port has bounded bit width, not necessarily small value. -/
theorem portName_size_le_length (i : Fin H.M) (p : Fin (H.arity i).val) :
    (H.layout.wires i p).val.size ≤ (encodeInput H).length :=
  activeName_size_le_length H ((mem_activeWires H _).mpr ⟨i, p, rfl⟩)

/-- The ambient register is only a binary field, not a loop bound. -/
theorem ambient_size_le_length : n.size ≤ (encodeInput H).length := by
  rw [encodeInput_eq_inputBits, inputBits, headerBits, List.length_append, List.length_append]
  have h : n.size ≤ (n + 1).size := Nat.size_le_size (Nat.le_succ n)
  have := (gammaEncode_length n).2.1
  omega

/-- The active branch uses at most four times the original port budget. -/
theorem siteCount_le_four_kM (ha : 0 < (activeWires H).length) :
    activeSide H ^ 2 ≤ 4 * (k * H.M) :=
  (activeSide_sq_le H ha).trans (Nat.mul_le_mul_left _ (min_le_right ..))

/-- The square needs at most four sites per tape bit, even on the empty-support branch. -/
theorem siteCount_le_four_length : activeSide H ^ 2 ≤ 4 * (encodeInput H).length := by
  have ha := active_lt_length H
  unfold activeSide
  rcases le_total 2 (ceilRoot (activeWires H).length) with h | h
  · rw [max_eq_right h]
    exact (ceil_sq_budget _).trans (Nat.mul_le_mul_left _ ha.le)
  · rw [max_eq_left h]
    omega

/-- The compiler supplies the sorted dictionary together with both original counts.
This is a statement about its parsed output, not a clock for evaluating the parser. -/
theorem dictionaryClock_correct :
    let x := encodeInput H
    (runBitRam (tableCompiler k).prog x (dictionaryClock k x.length)).bind parseTables =
      some (inputTables H) :=
  (tableCompiler_correct H).2

end SpectralSoundness.Generator

end
