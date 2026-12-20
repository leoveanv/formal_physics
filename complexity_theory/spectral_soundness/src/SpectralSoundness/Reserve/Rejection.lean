/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Data.Fintype.Pi

/-!
# The same check on selected copies

A single occurrence is sampled before any registers are tested. On a selected register
the pass matrix is the complement of the reject projector. The other registers are
untouched. Complementing the product gives one rejection event, not a sum of rejections.

* `rejection` covers the full repeated test, each probe block and the singleton reserve.
-/

public section

namespace SpectralSoundness.Reserve

/-- Reject if the check rejects on at least one selected register. The word basis
allows entangled inputs; only the matrix of the pass event factors. -/
@[expose] noncomputable def rejection {α : Type*} [DecidableEq α] {t : ℕ}
    (P : Matrix α α ℂ) (slots : Finset (Fin t)) :
    Matrix (Fin t → α) (Fin t → α) ℂ :=
  1 - Matrix.of fun x y ↦
    ∏ j, (if j ∈ slots then 1 - P else (1 : Matrix α α ℂ)) (x j) (y j)

end SpectralSoundness.Reserve

end
