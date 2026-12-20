/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Block
public import SpectralSoundness.Reduction.Scalar
public import SpectralSoundness.Generator.Reconstruct

/-!
# Interpreting a compact packet description

Fix the locality and overlap bounds and the positive gain exponent. They determine
a single rule for interpreting an address table and an ordered literal table.
The stream contains the original counts and branch information. The two scalar tags
specify a fixed one-check output. Only an active tag calls for reconstruction of the
ordered input and evaluation of the packet rule.

* `interpret` reads the wire count from the description itself. The caller does not
  provide a Hamiltonian or witness. The domain of the partial operation includes
  the literal promise, not a test of the underlying semantic entries.
* `compiled_output` connects the bit-RAM producer, parser and denotation. This is
  a compact description; bit costs for evaluating its local matrices are separate
  from the cost of emitting the two tables.
-/

public section

namespace SpectralSoundness.Generator

open Input

/-- Under fixed parameters, interpret positive rows in their original order with
all omitted scalar zeros restored at the end. Scalar tags have a constant meaning. -/
@[expose] noncomputable def interpret (Γ : LocalLiteralLanguage) (k Δ : ℕ)
    {j : ℕ} (hj : 0 < j) (t : InputTables) : Part Output :=
  match t.header.tag with
  | .identity => Part.some (Output.scalar true)
  | .zero => Part.some (Output.scalar false)
  | .active => (t.reconstruct Γ k Δ t.header.n).map fun K ↦ packetOutput K hj

variable {Γ : LocalLiteralLanguage} {k Δ n j : ℕ} (H : InputHamiltonianSpec Γ k Δ n) (hj : 0 < j)

/-- Direct description of the output corresponding to a typed input. The permutation
in the active branch restores scalar zeros without changing the denominator. -/
@[expose] noncomputable def generated : Output :=
  if hasScalarOne H then Output.scalar true
  else if (nonemptyIndices H).length = 0 then Output.scalar false
  else packetOutput (canonicalInput H) hj

/-- Denotation of the actual metadata. In particular no numerical matrix value is
consulted to distinguish a positive-arity identity from another input projector. -/
theorem interpret_inputTables :
    interpret Γ k Δ hj (inputTables H) = Part.some (generated H hj) := by
  unfold interpret generated
  cases h : hasScalarOne H with
  | true =>
    have ht := (inputTables_tag_identity_iff H).mpr ((scalarOne_iff H).mp h)
    rw [ht]
    rfl
  | false =>
    by_cases hempty : (nonemptyIndices H).length = 0
    · have hnot : (inputTables H).header.tag ≠ .identity := fun ht ↦ by
        have := (scalarOne_iff H).mpr ((inputTables_tag_identity_iff H).mp ht)
        simp [h] at this
      have hzero : (inputTables H).header.tag = .zero := by
        cases ht : (inputTables H).header.tag with
        | identity => exact (hnot ht).elim
        | zero => rfl
        | active =>
          have := ((inputTables_tag_active_iff H).mp ht).2
          omega
      rw [hzero, ite_eq_left hempty]
      rfl
    · have ht := (inputTables_tag_active_iff H).mpr ⟨h, Nat.pos_of_ne_zero hempty⟩
      rw [ht, ite_eq_right hempty]
      change Part.map (fun K : InputHamiltonianSpec Γ k Δ n ↦ packetOutput K hj)
        ((inputTables H).reconstruct Γ k Δ n) = Part.some (packetOutput (canonicalInput H) hj)
      rw [reconstruct_inputTables H ht]
      exact Part.map_some _ _

/-- A fixed clocked machine emits the compact stream. The same bits parse and
denote the stated output; there is no second, instance-dependent choice of decoder. -/
theorem compiled_output :
    let machine := tableCompiler k
    let x := encodeInput H
    ∃ (out : List Bool) (t : InputTables),
      runBitRam machine.prog x (machine.C * (x.length + 1) ^ machine.d) = some out ∧
      parseTables out = some t ∧ interpret Γ k Δ hj t = Part.some (generated H hj) :=
  ⟨(inputTables H).encode, inputTables H, tableCompiler_output H,
    parseTables_encode _, interpret_inputTables H hj⟩

end SpectralSoundness.Generator

end
