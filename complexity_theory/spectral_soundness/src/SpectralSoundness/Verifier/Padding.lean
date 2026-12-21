/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Evolution
public import SpectralSoundness.History.Layout

/-!
# Padded histories of actual work programs

Prepend one idle step per work wire and then a fixed number of further
idle steps. Initialization time i is therefore still in the idle prefix.
Reading out the original physical location is unaffected by these steps.
The padded size is eight times the number of clock words in the legal basis,
not the number of time steps or the arity bound.

* `padded` and `time` reserve the initialization steps before real computation.
* `timeline_sparse` bounds wire reuse and `fits` checks the padded layout.
-/

@[expose] public section

namespace SpectralSoundness.Verifier

open History

/-- An idle clock transition uses no work operands. -/
def idle (d : ℕ) : Step d := ⟨.idle, ⟨Fin.elim0, by intro x; exact Fin.elim0 x⟩⟩

namespace Plan

variable {d : ℕ} (P : Plan d) (K : ℕ)

/-- Original chronological list following all the initial idles. -/
def padded : List (Step d) := List.replicate (d + K) (idle d) ++ P.steps

/-- Number of propagation steps, including all idle time. -/
def time : ℕ := (P.padded K).length

/-- Ordered gate count does not depend on assignments to any work bit. -/
theorem time_eq : P.time K = d + K + P.steps.length := by
  simp [time, padded]

/-- Every distinct ancillary position is assigned its own initial check time. -/
theorem zeros_le : P.zeros.length ≤ d := by
  simpa only [Fintype.card_fin] using P.distinct.length_le_card

/-- All input checks precede the terminal time. -/
def timeline : Timeline d (P.time K) P.zeros.length where
  positive := by rw [time_eq]; have := P.output.isLt; omega
  fits := by rw [time_eq]; have := P.zeros_le; omega
  gates := (P.padded K).get
  init := ⟨P.zeros.get, List.nodup_iff_injective_get.mp P.distinct⟩
  output := P.output

/-- The initialization tests act in the initial coordinates. -/
theorem timeline_idle : (P.timeline K).Idle := by
  intro j hj
  unfold time at j
  change ((P.padded K).get j).gate = _
  have lt : j.val < (List.replicate (d + K) (idle d)).length := by
    rw [List.length_replicate]
    have := P.zeros_le
    omega
  rw [List.get_eq_getElem]
  unfold padded
  rw [List.getElem_append_left lt, List.getElem_replicate]
  rfl

-- Distinct times are counted even when the same elementary step is repeated.
private theorem occurrences {B : Type} (gs : List B) (p : B → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i : Fin gs.length ↦ p (gs.get i)).card =
      (gs.filter fun g ↦ decide (p g)).length := by
  have indexed : (List.finRange gs.length).map gs.get = gs := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  have equal : Finset.univ.filter (fun i ↦ p (gs.get i)) =
      ((List.finRange gs.length).filter fun i ↦ decide (p (gs.get i))).toFinset := by
    ext i
    simp
  rw [equal, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  have rows := congrArg (fun l ↦ (l.filter fun g ↦ decide (p g)).length) indexed
  simp only [List.filter_map, List.length_map, Function.comp_def] at rows
  exact rows

/-- Prefixing empty work operations cannot increase the number of touches. -/
theorem timeline_sparse (sparse : ∀ i, P.uses i ≤ 3) : (P.timeline K).Sparse := by
  intro w
  refine (occurrences (P.padded K) (fun g ↦ w.val ∈ Timeline.workPorts g)).trans_le ?_
  have empty : Timeline.workPorts (idle d) = [] := by
    simp [Timeline.workPorts, idle, Gate.arity]
  rw [padded, List.filter_append, List.filter_eq_nil_iff.mpr, List.nil_append]
  · exact sparse w
  intro g h
  have eq := (List.mem_replicate.mp h).2
  subst g
  simp [empty]

/-- Actual number of qubits, including final unused padding. -/
def qubits : ℕ := 8 * (P.time K + 1)

/-- The chosen cutoff is reached without changing the verifier. -/
theorem qubits_ge : K ≤ P.qubits K := by
  rw [qubits, time_eq]
  omega

/-- Work and unary clock registers both fit, with room for spectator wires. -/
theorem fits : d + P.time K ≤ P.qubits K := by
  rw [qubits, time_eq]
  omega

/-- Numerical qubit count is linear in the actual number of output records. -/
theorem qubits_le : P.qubits K ≤ 4 * Timeline.count (P.time K) P.zeros.length + 8 := by
  unfold qubits Timeline.count
  omega

end Plan

end SpectralSoundness.Verifier

end
