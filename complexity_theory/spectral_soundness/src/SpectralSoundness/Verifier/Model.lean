/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Alphabet
public import SpectralSoundness.History.Charges
public import SpectralSoundness.Reduction.LiteralQuery
public import SpectralSoundness.Complexity.BitRAM.PolyTime

/-!
# Circuit verification with a fixed classical instance

The classical source is a uniform circuit printer. For each string its
answer is a verifier with the instance already fixed. A witness occupies the
initial segment of wires. Every other qubit starts at zero. The designated
wire is measured after all gates, with one denoting acceptance.

A circuit description includes unary counts for the whole register, the
witness register and the gate list. Every step lists the gate identifier
and each operand in order. Even idle wires are therefore paid for in the
input length. Bit strings outside the circuit promise need not be recognized.
-/

@[expose] public section

namespace SpectralSoundness.Verifier

open History Reduction.LiteralQuery
open scoped Matrix

/-- An elementary verifier, without any promise on acceptance probabilities. -/
structure Circuit where
  /-- Size of the entire register, including work and witness. -/
  wires : ℕ
  /-- Number of witness qubits in the initial segment. -/
  witness : ℕ
  /-- The initial segment fits in the register. -/
  fits : witness ≤ wires
  /-- Physical output location after the last operation. -/
  output : Fin wires
  /-- Ordered gates with no access to external inputs during execution. -/
  gates : List (Step wires)

/-- A gate identifier determines exactly how many unary wire indices follow it. -/
def Step.encode {d : ℕ} (g : Step d) : List Bool :=
  unary g.gate.code ++ (List.ofFn fun i ↦ unary (g.ports i).val).flatten

/-- Printed bits of the verifier. Indices count from zero. -/
def Circuit.encode (V : Circuit) : List Bool :=
  unary V.wires ++ unary V.witness ++ unary V.output.val ++ unary V.gates.length ++
    V.gates.flatMap Step.encode

/-- Chronological gate application: the head of the list acts first. -/
noncomputable def execute {d : ℕ} (steps : List (Step d)) (y : Work d → ℂ) : Work d → ℂ :=
  steps.foldl (fun v g ↦ g.matrix *ᵥ v) y

/-- Arbitrary pure amplitudes on the witness wires and exactly zero ancillas.
The condition rules out even coherent admixtures of erroneous basis words. -/
def Circuit.clean (V : Circuit) (y : Work V.wires → ℂ) : Prop :=
  ∀ z, (∃ i : Fin V.wires, V.witness ≤ i.val ∧ z i = 1) → y z = 0

/-- Acceptance mass on the final output wire. -/
noncomputable def Circuit.accept (V : Circuit) (y : Work V.wires → ℂ) : ℝ :=
  wrongBit V.output (execute V.gates y)

/-- One initialized unit witness suffices on a YES input. -/
def Circuit.yes (V : Circuit) : Prop :=
  ∃ y : Work V.wires → ℂ, V.clean y ∧ weight y = 1 ∧ 2 / 3 ≤ V.accept y

/-- Every initialized unit witness must have low acceptance on a NO input. -/
def Circuit.no (V : Circuit) : Prop :=
  ∀ y : Work V.wires → ℂ, V.clean y → weight y = 1 → V.accept y ≤ 1 / 3

/-- A uniform verifier for a promise problem on bit strings. The printer is
clocked on every string and need only be correct on the two promise sets. -/
def InQMA (yes no : List Bool → Prop) : Prop :=
  ∃ G : PolyTime, ∀ x : List Bool,
    let result := runBitRam G.prog x (G.C * (x.length + 1) ^ G.d)
    (yes x → ∃ V : Circuit, result = some V.encode ∧ V.yes) ∧
    (no x → ∃ V : Circuit, result = some V.encode ∧ V.no)

end SpectralSoundness.Verifier

end
