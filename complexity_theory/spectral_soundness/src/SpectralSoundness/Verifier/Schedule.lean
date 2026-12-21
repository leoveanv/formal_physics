/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Transcript
public import SpectralSoundness.Verifier.Decode
public import SpectralSoundness.History.Calibration

/-!
# A uniform odd repetition count

Choose a single integer offset for the desired fixed padding. For every
printed circuit take the sufficient odd count from the stopping theorem.
It is an affine function of the bit width of the printed length, not of
a witness, an eigenvalue or the circuit's acceptance behavior.

The index family used to certify printing consists of a circuit and any
actual routing of its amplified program. Such a routing exists for every
circuit. The reduction reads only the original circuit encoding.

* `repetitions` chooses the odd count and `repetitions_feasible` computes it.
* `schedule` fixes a sufficient offset uniformly over all verifier sizes.
-/

@[expose] public section

namespace SpectralSoundness.Verifier

open Compute History

/-- Sufficient count for a quadratic size envelope at the indicated fixed offset. -/
def repetitions (B : ℕ) (V : Circuit) : ℕ :=
  36 * (B + V.encode.length.size * (2 * 6)) + 1

/-- At least one copy is used even for an empty gate list. -/
theorem repetitions_pos (B : ℕ) (V : Circuit) : 0 < repetitions B V :=
  Nat.succ_pos _

/-- There are no majority ties. -/
theorem repetitions_odd (B : ℕ) (V : Circuit) : Odd (repetitions B V) := by
  rw [Nat.odd_iff, repetitions]
  omega

/-- The copy count is obtained from the printed bits using integer operations. -/
theorem repetitions_feasible (B : ℕ) :
    Feasible Circuit.encode (fun V ↦ tally (repetitions B V)) := by
  have n := (Feasible.id Circuit.encode).length.binary.length
  have scale := n.tally_mul (.const _ (tally (2 * 6)))
  have shift := (Feasible.const Circuit.encode (tally B)).tally_add scale
  have len := (Feasible.const Circuit.encode (tally 36)).tally_mul shift
  exact (len.tally_add (.const _ (tally 1))).congr fun V ↦ by
    rw [Nat.size_eq_bits_len, repetitions]

/-- The repeated, measured verifier before fresh routing. -/
def amplified (B : ℕ) (V : Circuit) :=
  Vote.plan (repetitions B V) (repetitions_pos B V) V

/-- Full work width including each spare target, with no reuse. -/
abbrev widthAfter (B : ℕ) (V : Circuit) : ℕ :=
  Vote.size (repetitions B V) V.wires + operands (amplified B V).steps

/-- Indexing certificate for a routed verifier. A routing trace is evidence
about a computation; it is not part of the argument tape to that computation. -/
structure Realization (d : Circuit → ℕ) (P : (V : Circuit) → Plan (d V)) where
  /-- Printed verifier. -/
  circuit : Circuit
  /-- The actual physical gate sequence and initialized work wires. -/
  routed : Plan (d circuit + operands (P circuit).steps)
  /-- Every relocation is the specified next fresh SWAP. -/
  route : Routing.Routed (P circuit) routed

/-- The selected realization uses the sufficient odd count on the actual verifier. -/
abbrev Scheduled (B : ℕ) :=
  Realization (fun V ↦ Vote.size (repetitions B V) V.wires) (amplified B)

namespace Scheduled

variable {B : ℕ} (a : Scheduled B)

/-- A routing exists before knowing whether the circuit is YES or NO. -/
theorem covers (B : ℕ) (V : Circuit) : ∃ a : Scheduled B, a.circuit = V := by
  obtain ⟨Q, h⟩ := Routing.exists_routed (amplified B V)
  exact ⟨⟨V, Q, h⟩, rfl⟩

/-- At most one incoming move, one elementary gate and one outgoing move. -/
theorem sparse (i : Fin (widthAfter B a.circuit)) : a.routed.uses i ≤ 3 :=
  Routing.route_uses a.route i

/-- The actual typed instance, not a promise that a suitable list exists. -/
noncomputable def instanceAt (K : ℕ) :
    InputHamiltonianSpec language 6 42 (a.routed.qubits K) :=
  a.routed.instanceAt K a.sparse

/-- The old unary encoding pays for every work position and operand occurrence. -/
theorem envelope (K : ℕ) :
    a.routed.qubits K ≤ 8 * (20 + K) *
      (a.circuit.encode.length + repetitions B a.circuit + 1) ^ 2 := by
  rw [Plan.qubits, Plan.time_eq, Routing.route_length a.route, ← Nat.add_assoc]
  exact Vote.size_bound _ (repetitions_pos B a.circuit) _ K a.circuit.input_bound

end Scheduled

/-- One offset suffices for every circuit at a fixed size floor. -/
theorem schedule (K : ℕ) :
    ∃ B : ℕ, ∀ a : Scheduled B,
      (a.routed.qubits K) ^ 6 ≤ 2 ^ (repetitions B a.circuit / 18) := by
  obtain ⟨B, bound⟩ := odd_stopping_bound (8 * (20 + K)) 2
  exact ⟨B, fun a ↦ (bound a.circuit.encode.length).2 _ (a.envelope K)⟩

end SpectralSoundness.Verifier

end
