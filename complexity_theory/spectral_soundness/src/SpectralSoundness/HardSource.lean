/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
public import SpectralSoundness.Verifier.Model
public import SpectralSoundness.Access.Interface
public import SpectralSoundness.FixedFactor
import SpectralSoundness.Proofs.HardSource

/-!
# Uniform reduction from circuit verification

For one finite family of local literals, choose a fixed gain and
size cutoff before the verifier or input. For every circuit-defined
QMA promise, produce both the bounded-overlap list and its compact
amplification by single total programs on the original instance.

The thresholds use the number of qubits in that very list. The promised
separation still tends to zero; no iteration or constant gap follows.
-/

public section

namespace SpectralSoundness

open Access Generator Input Schedule Verifier

/-- Every uniform verifier promise reduces to the shrinking gap with arity
at most six and overlap at most 42. A fixed factor improves that same
promise, with the original and compact outputs linked by exact bytes. -/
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
              (yes x → u ≤ a ∧ v ≤ A) ∧ (no x → b ≤ u ∧ B ≤ v) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpectralSoundness.Proofs.uniform_hard_source
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpectralSoundness

end
-- FROZEN_ANCHOR_SUFFIX_END
