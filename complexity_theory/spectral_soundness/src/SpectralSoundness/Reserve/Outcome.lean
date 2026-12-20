/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Reserve.Rejection
public import Mathlib.Data.List.OfFn

/-!
# Recording which occurrences failed

An injection places one untouched register and s probes for each color. Each occurrence
reports one bit: whether any of its probes rejected. For a common outcome, multiply its
chosen effects in row order. These effects commute when rows of a color commute, since
different colors use disjoint registers. This will give a joint projective measurement.

* `outcome` records the deleted set without measuring the reserve.
-/

public section

namespace SpectralSoundness.Reserve

/-- Product for the event that exactly the rows in D reject at least once on their own
probes. The label none is reserved, so no factor depends on its register. -/
@[expose] noncomputable def outcome {α : Type*} [Fintype α] [DecidableEq α]
    {m χ s t : ℕ} (P : Fin m → Matrix α α ℂ) (color : Fin m → Fin χ)
    (place : Option (Fin χ × Fin s) ↪ Fin t) (D : Finset (Fin m)) :
    Matrix (Fin t → α) (Fin t → α) ℂ :=
  (List.ofFn fun i : Fin m ↦
    let probes := Finset.univ.image fun j ↦ place (some (color i, j))
    let R := rejection (P i) probes
    if i ∈ D then R else 1 - R).prod

end SpectralSoundness.Reserve

end
