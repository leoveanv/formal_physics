/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Model
public import SpectralSoundness.Access.Interface
public import SpectralSoundness.FixedFactor
import SpectralSoundness.History.Reader
import SpectralSoundness.Verifier.Compiler
import SpectralSoundness.Verifier.Lift

/-!
# Assembly of the shrinking-gap source theorem

Fix the language of the unary-history projectors and its physical entry
reader before the requested gain. The fixed-factor schedule chooses an
exponent and a cutoff. The size of an actual routed circuit determines
both thresholds, and its verified history is the common input to the
unchanged amplifier.

The simulated classical printer and the two reduction programs are
uniform over the original promise problem. Numerical output energy
is used only in the proof of correctness.

* `uniform_hard_source` combines the verifier printer, history bounds and gain window.
-/

public section

namespace SpectralSoundness.Proofs

open Access Generator Input Schedule Verifier

/-- The two classical reductions use the same explicit source list, including
the original divisor and the padded number of qubits. -/
theorem uniform_hard_source :
    ∃ Γ : LocalLiteralLanguage, Nonempty (Γ.Reader 6) ∧
      (∃ W : List (List Bool), ∀ a w, Γ.accepts a w → 1 ≤ a ∧ a ≤ 6 ∧ w ∈ W) ∧
      (∀ a w (ha : 0 < a) (hw : Γ.accepts a w), ∀ u v,
        IsAlgebraic ℚ ((Γ.denote a w ha hw).val u v)) ∧
      ∀ R : ℝ, 1 < R → ∃ (j : ℕ) (hj : 0 < j) (N : ℕ), 3 ≤ N ∧
        R + 1 ≤ (cap 6 42 : ℝ) * (↑(2 ^ j : ℕ) : ℝ) ∧
        ∀ yes no : List Bool → Prop, InQMA yes no →
          ∃ source compact : PolyTime, ∀ x : List Bool, yes x ∨ no x →
            ∃ (n : ℕ) (H : InputHamiltonianSpec Γ 6 42 n),
              let u := groundEnergy (inputHamiltonian H) / H.M
              let v := (generated H hj).energy
              let a := 1 / (n : ℝ) ^ 6
              let b := 1 / (n : ℝ) ^ 3
              let G := (↑(2 ^ j : ℕ) : ℝ)
              let U := (copies 6 42 j : ℝ) * (fieldSize 6 42 j : ℝ) ^ 2 / 2
              let A := U * a
              let B := (cap 6 42 : ℝ) * (G * b)
              N ≤ n ∧ n ≤ 4 * H.M + 8 ∧ (∀ i, 0 < (H.arity i).val) ∧
              call source x = some (encodeInput H) ∧
              call (tableCompiler 6) (encodeInput H) = some (inputTables H).encode ∧
              call compact x = some (inputTables H).encode ∧
              parseTables (inputTables H).encode = some (inputTables H) ∧
              interpret Γ 6 42 hj (inputTables H) = Part.some (generated H hj) ∧
              0 < a ∧ a < b ∧ G * b ≤ 1 ∧ 0 < A ∧ A ≤ b ∧ A < B ∧ B ≤ 1 ∧
              R * (b - a) ≤ B - A ∧
              (yes x → u ≤ a ∧ v ≤ A) ∧ (no x → b ≤ u ∧ B ≤ v) := by
  refine ⟨History.language, History.history_reader, History.finite_language,
    History.algebraic_language, ?_⟩
  intro R greater
  obtain ⟨j, hj, N, floor, gain, window⟩ := fixed_factor_amplification 6 42 (by decide)
    R greater
  obtain ⟨B, stop⟩ := Verifier.schedule N
  refine ⟨j, hj, N, floor, gain, ?_⟩
  intro yes no hq
  obtain ⟨source, compact, reduce⟩ := reduce_of_printer B N
    (compiled_history B N) stop hq
  refine ⟨source, compact, ?_⟩
  intro x promise
  obtain ⟨n, H, size, upper, ports, tape, tables, hy, hn⟩ := reduce x promise
  obtain ⟨a, ab, ceiling, A, small, sep, cap, gap, ends⟩ := window 6 n (by decide) size
  obtain ⟨left, right⟩ := ends History.language H ports
  exact ⟨n, H, size, upper, ports, tape, tableCompiler_output H, tables, parseTables_encode _,
    interpret_inputTables H hj, a, ab, ceiling, A, small, sep, cap, gap,
    fun y ↦ ⟨hy y, left (hy y)⟩, fun n ↦ ⟨hn n, right (hn n)⟩⟩

end SpectralSoundness.Proofs

end
