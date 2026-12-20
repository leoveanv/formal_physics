/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Analysis.Matrix.Hermitian

/-!
# Squared mass with a reference register

A matrix of amplitudes has physical rows and reference columns. Operators on the physical
register act by left multiplication. This representation keeps every branch, including
those of probability zero, without ever dividing by the probability of a failed probe.

* `mass` sums squared amplitudes, so a normalized input has mass one.
-/

public section

namespace SpectralSoundness

/-- Squared norm of a joint state with a reference column index. A branch of a projective
measurement has this mass as its probability, before any normalization. -/
@[expose] noncomputable def mass {α β : Type*} [Fintype α] [Fintype β] (ψ : Matrix α β ℂ) : ℝ :=
  ∑ x, ∑ y, ‖ψ x y‖ ^ 2

end SpectralSoundness

end
