/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Schedule
public import SpectralSoundness.Verifier.Verdict
import SpectralSoundness.Verifier.RouteClean
import SpectralSoundness.History.Identity
import Mathlib.Tactic.Linarith

/-!
# From the verifier promise to the actual normalized thresholds

The copy count is odd. On YES route the good product trial through the
fresh targets. On NO move an arbitrary clean joint input back through
that same routing. The two measured masses exhaust the input mass. At
the stopping test the amplified acceptance on NO is at most one half.

The operator comparison is then applied to the printed list, not just
a legal-clock subspace. The count used to divide its minimum is its
own positive occurrence count. The amplified verifier does not need
perfect acceptance on YES.

* `routed_yes` and `routed_no` transfer the vote estimates to the routed circuit.
* `yes_bound` and `no_bound` apply the actual list normalization and padding.
-/

public section

namespace SpectralSoundness.Verifier.Scheduled

open History

variable {B : ℕ} (a : Scheduled B) (K : ℕ)

/-- Fresh swaps preserve both the dyadic and the continuous YES bounds. -/
theorem routed_yes (yes : a.circuit.yes) :
    ∃ z, a.routed.clean z ∧ weight z = 1 ∧
      a.routed.outcome 0 z ≤ 1 / (2 : ℝ) ^ (repetitions B a.circuit / 18) ∧
      a.routed.outcome 0 z ≤ Real.exp (-(repetitions B a.circuit : ℝ) / 18) := by
  obtain ⟨y, clean, unit, dyadic, continuous⟩ :=
    Vote.yes_trial (repetitions_pos B a.circuit) (repetitions_odd B a.circuit) a.circuit yes
  obtain ⟨z, ok, mass, eq⟩ := (Routing.clean_equiv a.route).1 y clean
  exact ⟨z, ok, mass.trans unit, (eq 0).trans_le dyadic, (eq 0).trans_le continuous⟩

/-- An arbitrary initialized joint vector obeys both NO bounds after routing. -/
theorem routed_no (no : a.circuit.no) (z : Work (widthAfter B a.circuit) → ℂ)
    (clean : a.routed.clean z) :
    a.routed.outcome 1 z ≤ (1 / (2 : ℝ) ^ (repetitions B a.circuit / 18)) * weight z ∧
    a.routed.outcome 1 z ≤ Real.exp (-(repetitions B a.circuit : ℝ) / 18) * weight z := by
  obtain ⟨y, ok, mass, eq⟩ := (Routing.clean_equiv a.route).2 z clean
  rw [mass, eq]
  exact Vote.no_trial (repetitions_pos B a.circuit) (repetitions_odd B a.circuit)
    a.circuit no y ok

/-- Before normalization by the number of terms the clean trial loses only
the inverse number of legal times. -/
theorem raw_yes (yes : a.circuit.yes) :
    let E := groundEnergy (inputHamiltonian (a.instanceAt K))
    let time := (a.routed.time K : ℝ) + 1
    E ≤ (1 / (2 : ℝ) ^ (repetitions B a.circuit / 18)) / time ∧
    E ≤ Real.exp (-(repetitions B a.circuit : ℝ) / 18) / time := by
  obtain ⟨z, clean, unit, dyadic, continuous⟩ := a.routed_yes yes
  have trial := (a.routed.timeline K).upper (a.routed.timeline_sparse K a.sparse)
    (a.routed.fits K) (a.routed.timeline_idle K) z unit ((a.routed.clean_iff K z).mp clean)
  rw [a.routed.output_eq] at trial
  exact ⟨trial.trans (div_le_div_of_nonneg_right dyadic (by positivity)),
    trial.trans (div_le_div_of_nonneg_right continuous (by positivity))⟩

/-- The integer stopping condition gives an absolute upper threshold on
the actual energy density at the padded source size. -/
theorem yes_bound (stop : a.routed.qubits K ^ 6 ≤ 2 ^ (repetitions B a.circuit / 18))
    (yes : a.circuit.yes) :
    groundEnergy (inputHamiltonian (a.instanceAt K)) / (a.instanceAt K).M ≤
      1 / (a.routed.qubits K : ℝ) ^ 6 := by
  have pos : 0 < a.routed.qubits K := by unfold Plan.qubits; omega
  exact (div_le_div_of_nonneg_right (a.raw_yes K yes).1 (Nat.cast_nonneg _)).trans
    (density_upper pos (a.instanceAt K).M_pos stop le_rfl _)

private theorem half {m n : ℕ} (hn : 2 ≤ n) (stop : n ^ 6 ≤ 2 ^ (m / 18)) :
    1 / (2 : ℝ) ^ (m / 18) ≤ 1 / 2 := by
  refine one_div_le_one_div_of_le (by norm_num) ?_
  have h := hn.trans ((Nat.le_self_pow (by decide : 6 ≠ 0) n).trans stop)
  exact_mod_cast h

/-- The amplified verifier's NO estimate holds on the entire clean space,
not just a tensor product of individually chosen witnesses. -/
theorem no_bound (stop : a.routed.qubits K ^ 6 ≤ 2 ^ (repetitions B a.circuit / 18))
    (no : a.circuit.no) :
    1 / (a.routed.qubits K : ℝ) ^ 3 ≤
      groundEnergy (inputHamiltonian (a.instanceAt K)) / (a.instanceAt K).M := by
  have pos : 2 ≤ a.routed.qubits K := by unfold Plan.qubits; omega
  refine (a.routed.timeline K).lower (a.routed.timeline_sparse K a.sparse)
    (a.routed.fits K) (a.routed.timeline_idle K) ?_
  intro z clean
  rw [a.routed.output_eq]
  have low := (a.routed_no no z ((a.routed.clean_iff K z).mpr clean)).1.trans
    (mul_le_mul_of_nonneg_right (half pos stop) (weight_nonneg z))
  linarith only [low, a.routed.outcome_sum z]

end SpectralSoundness.Verifier.Scheduled

end
