/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Repetition.Zero
public import SpectralSoundness.State.Energy
import SpectralSoundness.Repetition.Survivor
import SpectralSoundness.Amplification.Thresholds

/-!
# From a one-block repair estimate to the repeated spectral bound

Use one reserved copy and s probes for each of the g plus one colors. For any
normalized joint state of the repeated ensemble the survivor lemma produces a single
deletion and normalized reserve. The repair estimate must apply to that very state,
with all other copies in its reference and with the original prices on surviving rows.

* `groundEnergy_repeatedEnsemble_eq_zero` transfers zero without a repair hypothesis.
* `spectral_bound_of_repair` is the conditional soundness step. The probe count absorbs
  the residual coefficient C. Above the deletion cutoff the deleted weight alone pays
  for the ceiling. This implication does not establish a repair estimate for any
  particular packet construction.
-/

public section

namespace SpectralSoundness.Repetition

universe v

/-- Transfer a repair inequality for the original ensemble to a spectral lower bound on
its site-grouped repetition. The scalar u does not depend on the deletion or the state;
the explicit repair premise is needed only at or below the cutoff. -/
theorem spectral_bound_of_repair {n q k g M s : ℕ} [NeZero q]
    (H : ProjectorEnsemble n q k g M) {G A C δ₀ u c : ℝ}
    (hs : 1 ≤ s) (hG : 0 < G) (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hcut : c ≤ δ₀ / 2) (hslope : c ≤ 1 / (2 * (A + 1))) (hprobes : G * C ≤ (s : ℝ))
    (hrepair : ∀ (D : Finset (Fin M)) (β : Type v) [Fintype β]
        (ψ : Matrix (Fin n → Fin q) β ℂ), mass ψ = 1 → (∑ i ∈ D, H.weight i) ≤ δ₀ →
      u ≤ A * (∑ i ∈ D, H.weight i) / G +
        C * ∑ i ∈ Dᶜ, H.weight i * mass ((embedProjector (H.layout.wires i) (H.term i)).1 * ψ)) :
    c * min (G * u) 1 ≤ groundEnergy (sampledHamiltonian
      (repeatedEnsemble H (t := 1 + (g + 1) * s) (Nat.add_pos_left Nat.one_pos _))) := by
  apply (le_groundEnergy_sampledHamiltonian_iff.{v} _ _).mpr
  intro β _ ψ hψ
  obtain ⟨_, _, D, _, _, hφ, hcost⟩ := exists_survivor H hs le_rfl ψ hψ
  -- Apply repair to the selected branch, never to separate minimizers for the rows.
  refine Thresholds.cap_of_charges hG (Nat.cast_nonneg s) hA ?_ ?_ hc hcut hslope hprobes
    hcost (hrepair D _ _ hφ)
  · exact Finset.sum_nonneg fun i _ ↦ H.weight_nonneg i
  · refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (H.weight_nonneg i) ?_
    rw [mass_eq_sum_norm_sq]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end SpectralSoundness.Repetition

end
