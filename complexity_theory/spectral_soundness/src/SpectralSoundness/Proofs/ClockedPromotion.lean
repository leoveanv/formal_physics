/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Positive.Adapted
public import SpectralSoundness.Generator.LinearInput
public import SpectralSoundness.Generator.Interpret
public import SpectralSoundness.Reduction.LiteralClock
import SpectralSoundness.Adapter.Budget
import SpectralSoundness.Adapter.Typed
import SpectralSoundness.Adapter.Rows
import SpectralSoundness.Adapter.Program

/-!
# Scalar promotion before compact compilation

The header and row programs are fixed by the locality bound alone.
The stream implementation terminates on arbitrary tapes; the row invariant
is used only to identify the exact answer on typed inputs. This answer is
the tape consumed by the ordinary table compiler, so its clock is charged
at the new length, then majorized in terms of the original length.
-/

public section

namespace SpectralSoundness.Proofs

open Generator Input Polynomial

/-- One clocked transducer emits the whole promoted list. Both scalar bits are
handled as data and each input occurrence keeps its original normalization. -/
theorem clocked_scalar_promotion (k : ℕ) (hk : 2 ≤ k) :
    ∃ (S : PolyTime) (P : ℕ[X]), ∀ (Γ : LocalLiteralLanguage) (Δ n : ℕ)
      (H : InputHamiltonianSpec Γ k Δ n),
      let x := encodeInput H
      let K := promoteScalars H hk
      let y := encodeInput K
      let cost := S.C * (x.length + 1) ^ S.d
      runBitRam S.prog x cost = some y ∧
      y.length ≤ cost ∧ cost + dictionaryClock k y.length ≤ P.eval x.length ∧
      runBitRam (tableCompiler k).prog y (dictionaryClock k y.length) =
        some (inputTables K).encode ∧
      groundEnergy (inputHamiltonian K) / K.M = groundEnergy (inputHamiltonian H) / H.M := by
  obtain ⟨header, body, rows⟩ := promotion_stream k
  obtain ⟨S, clock⟩ := taggedStream_clock k header body
  refine ⟨S, pipelineBudget S k, ?_⟩
  intro Γ Δ n H x K y cost
  have output : taggedStream k header body x = y := by
    rw [show x = inputBits n (inputRows H) from encodeInput_eq_inputBits H]
    exact (rows n (inputRows H) (inputRows_arity H)).trans (encode_promoted H hk).symm
  have run := (clock x).trans (congrArg some output)
  obtain ⟨length, price⟩ := pipelineBudget_le S k x y run
  exact ⟨run, length, price, tableCompiler_output K, normalizedEnergy_promoteScalars H hk⟩

end SpectralSoundness.Proofs

end
