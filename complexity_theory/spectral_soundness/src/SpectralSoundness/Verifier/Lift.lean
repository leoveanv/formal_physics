/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Promises
public import SpectralSoundness.Compute.Calls
public import SpectralSoundness.Access.Interface

/-!
# Lifting a circuit transducer through a uniform printer

On each promised string the printer has a unique answer. Its circuit
encoding is injective, so even the two separately quantified promise
branches cannot select different verifiers for the same bits. Pick a
routing of this circuit in the proof. The actual transducer is certified
on every such routing, but receives only the original circuit bytes.

The classical printer, the history transducer and the table compiler
are composed as physical programs. All are total off the promise.

* `serial` connects two physical programs at the exact intermediate bytes.
* `reduce_of_printer` uses the uniform verifier printer to obtain both output tapes.
-/

public section

namespace SpectralSoundness.Verifier

open Access Generator History Compute

private theorem same_print {yes no : Prop} {bits : Option Bits}
    (hy : yes → ∃ V : Circuit, bits = some V.encode ∧ V.yes)
    (hn : no → ∃ V : Circuit, bits = some V.encode ∧ V.no) (promise : yes ∨ no) :
    ∃ V : Circuit, bits = some V.encode ∧ (yes → V.yes) ∧ (no → V.no) := by
  obtain ⟨V, h⟩ : ∃ V : Circuit, bits = some V.encode := by
    rcases promise with y | n
    · obtain ⟨V, h, _⟩ := hy y
      exact ⟨V, h⟩
    · obtain ⟨V, h, _⟩ := hn n
      exact ⟨V, h⟩
  have unique (W : Circuit) (w : bits = some W.encode) : W = V :=
    Circuit.encode_injective (Option.some.inj (w.symm.trans h))
  refine ⟨V, h, ?_, ?_⟩
  · intro y
    obtain ⟨W, w, ok⟩ := hy y
    exact unique W w ▸ ok
  · intro n
    obtain ⟨W, w, ok⟩ := hn n
    exact unique W w ▸ ok

/-- Compose two actual bit machines and identify their common intermediate tape. -/
theorem serial (S T : PolyTime) :
    ∃ U : PolyTime, ∀ x y, call S x = some y → call U x = call T y := by
  obtain ⟨U, h⟩ := S.composition T
  refine ⟨U, fun x y r ↦ ?_⟩
  have eq := S.answer_of_run r
  exact (h x).trans ((congrArg (fun w ↦ some (T.answer w)) eq).trans (T.answer_eq y).symm)

/-- Uniform many-one reduction given a program for the stated routed history tapes.
The true input code is exposed in the premise, not the interpreted yes/no answer. -/
theorem reduce_of_printer (B K : ℕ)
    (build : Feasible (fun s : Scheduled B ↦ s.circuit.encode) (fun s ↦ s.routed.tape K))
    (stop : ∀ a : Scheduled B, (a.routed.qubits K)^6 ≤ 2 ^ (repetitions B a.circuit / 18))
    {yes no : Bits → Prop} (hq : InQMA yes no) :
    ∃ source compact : PolyTime, ∀ x, yes x ∨ no x →
      ∃ (n : ℕ) (H : InputHamiltonianSpec language 6 42 n),
        let u := groundEnergy (inputHamiltonian H) / H.M
        K ≤ n ∧ n ≤ 4 * H.M + 8 ∧ (∀ i, 0 < (H.arity i).val) ∧
        call source x = some (encodeInput H) ∧
        call compact x = some (inputTables H).encode ∧
        (yes x → u ≤ 1 / (n : ℝ)^6) ∧ (no x → 1 / (n : ℝ)^3 ≤ u) := by
  obtain ⟨G, verifier⟩ := hq
  obtain ⟨A, run⟩ := build.compile
  obtain ⟨source, source_eq⟩ := serial G A
  obtain ⟨compact, compact_eq⟩ := serial source (tableCompiler 6)
  refine ⟨source, compact, ?_⟩
  intro x promise
  obtain ⟨V, code, hy, hn⟩ := same_print (verifier x).1 (verifier x).2 promise
  obtain ⟨a, rfl⟩ := Scheduled.covers B V
  have first : call source x = some (encodeInput (a.instanceAt K)) :=
    (source_eq x _ code).trans ((run a).trans (congrArg some (a.routed.tape_eq K a.sparse)))
  exact ⟨a.routed.qubits K, a.instanceAt K, a.routed.qubits_ge K,
    a.routed.size_le K a.sparse, a.routed.ports_pos K a.sparse, first,
    (compact_eq x _ first).trans (tableCompiler_output (a.instanceAt K)),
    fun y ↦ a.yes_bound K (stop a) (hy y), fun n ↦ a.no_bound K (stop a) (hn n)⟩

end SpectralSoundness.Verifier

end
