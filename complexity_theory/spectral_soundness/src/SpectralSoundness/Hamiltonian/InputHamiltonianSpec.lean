/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Reduction.LocalLiteralLanguage
public import SpectralSoundness.Hamiltonian.LocalLayout

/-!
# Uniform occurrences on ordered qubit ports

An instance is a nonempty list, not a set of distinct operators. Its overlap bound
concerns the declared supports. Repeated terms and unused qubits are permitted; there
is no requirement that different projectors commute.

* `InputHamiltonianSpec` uses the ordered layout of the earlier combinatorial reduction.
  Positive-arity words carry a promise rather than a recognition algorithm. A scalar
  projector is either zero or one and is recorded by that bit.
-/

@[expose] public section

namespace SpectralSoundness

/-- Explicit list on n qubits with at most k distinct ports per row and at most din
other rows meeting each row. M is the denominator even after scalar zeros are removed. -/
structure InputHamiltonianSpec (Γ : LocalLiteralLanguage) (k din n : ℕ) where
  /-- Original number of occurrences, including scalar checks. -/
  M : ℕ
  /-- The uniform distribution on the input rows exists. -/
  M_pos : 0 < M
  /-- Number of ports of each occurrence. -/
  arity : Fin M → Fin (k + 1)
  /-- The matrix reads these ports in the specified order. -/
  layout : LocalLayout n M din (fun i ↦ (arity i).val)
  /-- Description of each local rejection projector. -/
  word : Fin M → List Bool
  /-- Scalar bits have their fixed meaning independently of the literal presentation. -/
  valid (i : Fin M) :
    if (arity i).val = 0 then word i = [false] ∨ word i = [true]
    else Γ.accepts (arity i).val (word i)

end SpectralSoundness

end
