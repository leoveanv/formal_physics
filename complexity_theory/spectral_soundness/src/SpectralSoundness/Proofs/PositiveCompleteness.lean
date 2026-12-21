/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Interpret
public import SpectralSoundness.Amplification.Alphabet
import SpectralSoundness.Deletion
import SpectralSoundness.Generator.OutputResources
import SpectralSoundness.Positive.Upper

/-!
# Both energy estimates on the output of one compiler run

With a port on each row, neither scalar exit is possible. The compiler emits
the table of the original input. The interpreter restores the canonical list,
which retains both the row count and the unweighted minimum. Apply the deletion
estimate and the trial estimate to this same list and transport both bounds
back with the original denominator.
-/

public section

namespace SpectralSoundness.Proofs

open Generator Input Schedule

-- This is the lower-bound step of the original theorem, with the packet output
-- named explicitly so that the trial is evaluated on precisely that ensemble.
private theorem positive_lower {Γ : LocalLiteralLanguage} {k Δ n j : ℕ}
    (H : InputHamiltonianSpec Γ k Δ n) (hk : 2 ≤ k) (hj : 0 < j)
    (clear : hasScalarOne H = false) (active : 0 < (nonemptyIndices H).length) :
    let u := groundEnergy (inputHamiltonian H) / H.M
    (cap k Δ : ℝ) * min ((↑(2 ^ j : ℕ) : ℝ) * u) 1 ≤ (packetOutput H hj).energy := by
  intro u
  apply le_amplify_of_repair H j (packetCheck H hj) hk u
  intro D β _ ψ hψ hδ
  obtain ⟨_, lo, hi⟩ := packet_deletion H hk hj clear active D ψ hψ hδ
  exact lo.trans hi

/-- The nonempty-support branch includes unary zero and identity operators.
Both sides bound the same minimum and refer to the same table description. -/
theorem positive_packet_amplification {k Δ n j : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n) (hj : 0 < j)
    {Γ : LocalLiteralLanguage} (H : InputHamiltonianSpec Γ k Δ n)
    (ports : ∀ i, 0 < (H.arity i).val) :
    let A := tableCompiler k
    let x := encodeInput H
    let o := generated H hj
    let u := groundEnergy (inputHamiltonian H) / H.M
    let G := (↑(2 ^ j : ℕ) : ℝ)
    let U := (copies k Δ j : ℝ) * (fieldSize k Δ j : ℝ) ^ 2 / 2
    ∃ (out : List Bool) (t : InputTables),
      runBitRam A.prog x (A.C * (x.length + 1) ^ A.d) = some out ∧
      parseTables out = some t ∧ interpret Γ k Δ hj t = Part.some o ∧
      o.sites ≤ 4 * n ∧ o.degree ≤ overlap k Δ j ∧
      o.dim ≤ 2 ^ dataWidth k Δ j ∧ (∀ i, 0 < o.checks.weight i) ∧
      (cap k Δ : ℝ) * min (G * u) 1 ≤ o.energy ∧ o.energy ≤ U * u := by
  intro A x o u G U
  obtain ⟨out, t, run, parse, decoded⟩ := compiled_output H hj
  obtain ⟨sites, degree, dim, positive⟩ := generated_resources H hj hn
  refine ⟨out, t, run, parse, decoded, sites, degree, dim, positive, ?_⟩
  have clear : hasScalarOne H = false := by
    apply Bool.eq_false_iff.mpr
    rintro h
    obtain ⟨i, hi, _⟩ := (scalarOne_iff H).mp h
    exact (ports i).ne' hi
  have active : 0 < (nonemptyIndices H).length := by
    rw [retained_count_eq H ports]
    exact H.M_pos
  -- Both inequalities below are about the canonical list reconstructed from t.
  have hc := (hasScalarOne_canonicalInput H).trans clear
  have ha := active.trans_eq (nonemptyIndices_canonicalInput_length H).symm
  have hp (i : Fin (canonicalInput H).M) : 0 < ((canonicalInput H).arity i).val :=
    ports (canonicalIndex H i)
  have lower := positive_lower (canonicalInput H) hk hj hc ha
  have upper := packet_upper (canonicalInput H) hj hp hc
  dsimp only at lower
  rw [canonicalInput_M, groundEnergy_canonicalInput] at lower upper
  have ho : o = packetOutput (canonicalInput H) hj := by
    unfold o generated
    rw [ite_eq_right (by simp [clear]), ite_eq_right active.ne']
  rw [ho]
  exact ⟨lower, upper⟩

end SpectralSoundness.Proofs

end
