/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Hamiltonian.QuditOperator
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Set

/-!
# Ordered subsystem embedding

A check may distinguish its first and second ports even when it acts on the same pair of
sites. The injection `place` specifies both the support and the order in which the local
matrix reads it. Splitting each basis assignment into active and complementary coordinates
lets the local matrix act without changing any other site.

* `embedOperator` reindexes `A ⊗ₖ 1` into the global basis. The identity also covers sites
  unused by the entire list, not just those omitted by this check.

This embedding is adapted from Leoveanu-Condrei Claudiu's Hamiltonian library.
-/

public section

open scoped Kronecker

namespace SpectralSoundness

/-- Lift a local operator `A` on `localWire` to the global register `wire` along the ordered
injection `place`, acting as `A` on the active ports and as the identity on all complementary
wires. -/
@[expose] noncomputable def embedOperator {q : ℕ} {localWire wire : Type}
    (place : localWire ↪ wire) (A : QuditOperator q localWire) : QuditOperator q wire := by
  classical
  -- Split global basis assignments into active wires (range of `place`) and complement.
  let split := Equiv.piEquivPiSubtypeProd (· ∈ Set.range place) (fun _ ↦ Fin q)
  let active := (Equiv.ofInjective place place.injective).symm.arrowCongr (Equiv.refl (Fin q))
  let basis := split.trans (active.prodCongr (Equiv.refl _))
  exact (A ⊗ₖ (1 : Matrix _ _ ℂ)).submatrix basis basis

end SpectralSoundness

end
