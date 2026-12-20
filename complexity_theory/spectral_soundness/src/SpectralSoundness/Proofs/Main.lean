/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Interpret
public import SpectralSoundness.Amplification.Alphabet
import SpectralSoundness.Amplification.Thresholds
import SpectralSoundness.Completeness
import SpectralSoundness.Deletion
import SpectralSoundness.Generator.OutputResources
import SpectralSoundness.Reduction.Scalar

/-!
# The threshold for the output of the machine

The bit stream determines the order of the retained rows, including repeated
occurrences. Moving scalar zeros to the end preserves the raw input Hamiltonian
and its divisor. Apply the two packet estimates on this restored input, so the
state and the reserve see exactly the checks named by the interpretation.

* `general_spectral_amplification` uses one producer for all input languages.
  The rational ceiling depends on neither the gain nor the promise. In particular
  the final lower bound covers energies on both sides of saturation.
-/

public section

namespace SpectralSoundness.Proofs

open Generator Input Schedule

variable {Γ : LocalLiteralLanguage} {k Δ n j : ℕ} (H : InputHamiltonianSpec Γ k Δ n)
  (hj : 0 < j)

-- The reserve asks about every deletion and every state of the remaining copy,
-- including arbitrary correlations with the unmeasured reference.
private theorem packet_bound (hk : 2 ≤ k) (clear : hasScalarOne H = false)
    (ha : 0 < (nonemptyIndices H).length) :
    let u := groundEnergy (inputHamiltonian H) / H.M
    (cap k Δ : ℝ) * min ((↑(2 ^ j : ℕ) : ℝ) * u) 1 ≤ (packetOutput H hj).energy := by
  intro u
  apply le_amplify_of_repair H j (packetCheck H hj) hk u
  intro D β _ ψ hψ hδ
  obtain ⟨_, lower, upper⟩ :=
    SpectralSoundness.packet_deletion H hk hj clear ha D ψ hψ hδ
  exact lower.trans upper

-- The two scalar tags have no active-list premise. On the third branch use the
-- original denominator even if most of the list consists of omitted scalar zeros.
private theorem generated_bounds (hk : 2 ≤ k) :
    let u := groundEnergy (inputHamiltonian H) / H.M
    let o := generated H hj
    (u = 0 → o.energy = 0) ∧
      (cap k Δ : ℝ) * min ((↑(2 ^ j : ℕ) : ℝ) * u) 1 ≤ o.energy := by
  dsimp only [generated]
  cases clear : hasScalarOne H with
  | true =>
    have h := Output.scalar_guarantees H (2 ^ j) (.inl clear)
    simpa only [clear, ↓reduceIte] using h
  | false =>
    by_cases empty : (nonemptyIndices H).length = 0
    · have h := Output.scalar_guarantees H (2 ^ j) (.inr empty)
      simpa only [clear, empty, Bool.false_eq_true, ↓reduceIte] using h
    rw [ite_eq_right (by decide : false ≠ true), ite_eq_right empty]
    have active : 0 < (nonemptyIndices (canonicalInput H)).length := by
      rw [nonemptyIndices_canonicalInput_length]
      exact Nat.pos_of_ne_zero empty
    have sound := packet_bound (canonicalInput H) hj hk
      ((hasScalarOne_canonicalInput H).trans clear) active
    rw [groundEnergy_canonicalInput, canonicalInput_M] at sound
    refine ⟨?_, sound⟩
    intro hz
    apply SpectralSoundness.packet_completeness
    rw [groundEnergy_canonicalInput]
    exact (div_eq_zero_iff.mp hz).resolve_right (Nat.cast_ne_zero.mpr H.M_pos.ne')

/-- Compile once, and use the exact same interpretation to establish the resource,
zero-energy, capped soundness and rational promise conclusions. -/
theorem general_spectral_amplification (k Δ : ℕ) (hk : 2 ≤ k) :
    0 < cap k Δ ∧ 0 < doublingExponent k Δ ∧
      2 ≤ (cap k Δ : ℝ) * (↑(2 ^ doublingExponent k Δ : ℕ) : ℝ) ∧
      ∀ (j : ℕ) (hj : 0 < j), ∃ A : PolyTime,
        ∀ (Γ : LocalLiteralLanguage) (n : ℕ), 3 ≤ n → ∀ H : InputHamiltonianSpec Γ k Δ n,
          ∃ (out : List Bool) (t : InputTables) (o : Output),
            (let x := encodeInput H
             runBitRam A.prog x (A.C * (x.length + 1) ^ A.d)) = some out ∧
            parseTables out = some t ∧ interpret Γ k Δ hj t = Part.some o ∧
            o.sites ≤ 4 * n ∧ o.degree ≤ overlap k Δ j ∧
            o.dim ≤ 2 ^ dataWidth k Δ j ∧ (∀ i, 0 < o.checks.weight i) ∧
            (let u := groundEnergy (inputHamiltonian H) / H.M
             let G := (↑(2 ^ j : ℕ) : ℝ)
             (u = 0 → o.energy = 0) ∧ (cap k Δ : ℝ) * min (G * u) 1 ≤ o.energy ∧
             (j = doublingExponent k Δ → ∀ b : ℚ, 0 < b → b ≤ cap k Δ / 2 →
               (b : ℝ) ≤ u → 2 * (b : ℝ) ≤ o.energy)) := by
  have pay : 2 ≤ (cap k Δ : ℝ) * (↑(2 ^ doublingExponent k Δ : ℕ) : ℝ) := by
    rw [cap_real]
    exact (Thresholds.dyadic_gain _ (capDenominator_pos k Δ)).2.2
  refine ⟨by exact_mod_cast cap_pos k Δ, doublingExponent_pos k Δ, pay, ?_⟩
  intro j hj
  refine ⟨tableCompiler k, ?_⟩
  intro Γ n hn H
  obtain ⟨out, t, hrun, hparse, hinterp⟩ := compiled_output H hj
  obtain ⟨sites, degree, dim, positive⟩ := generated_resources H hj hn
  obtain ⟨complete, sound⟩ := generated_bounds H hj hk
  refine ⟨out, t, generated H hj, hrun, hparse, hinterp, sites, degree, dim, positive,
    complete, sound, ?_⟩
  intro heq b hb hcut hu
  subst j
  exact (promise_double k Δ (by exact_mod_cast hb.le) (by exact_mod_cast hcut) hu).trans sound

end SpectralSoundness.Proofs

end
