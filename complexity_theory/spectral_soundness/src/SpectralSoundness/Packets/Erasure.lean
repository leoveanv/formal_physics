/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
import SpectralSoundness.Proofs.Packets.Erasure

/-!
# A common affine seed survives arbitrary missing labels

A packet role requests the label a plus its slope times b, where the pair is uniform.
Two distinct slopes give a bijection from seeds to pairs of requested labels. Thus the
indicators of missing roles are pairwise independent even for arbitrary fixed label sets.

The decoder needs G roles out of twice G minus one. Its failure requires at least G
missing roles, at least G / 2 above the mean. The variance bound saves a factor of G
on the cost of missing labels in the deletion estimate.

* `affine_erasure` counts failing seeds without any independence between wires.
-/

public section

namespace SpectralSoundness.Packets

/-- Fraction of seeds with fewer than G surviving requests. Each role may lose a
different set of labels; only the fractions lost are bounded. -/
theorem affine_erasure {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {G : ℕ} (hG : 2 ≤ G) (z : Fin (2 * G - 1) ↪ F)
    (labels : Fin (2 * G - 1) → Finset F) (f : ℝ) (hf : 0 ≤ f) (hsmall : f ≤ 1 / 4)
    (hloss : ∀ j, (1 - f) * Fintype.card F ≤ ((labels j).card : ℝ)) :
    let misses := fun p : F × F ↦
      (Finset.univ.filter fun j ↦ p.1 + z j * p.2 ∉ labels j).card
    ((Finset.univ.filter fun p ↦ G ≤ misses p).card : ℝ) / Fintype.card (F × F) ≤
      8 * f / G :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpectralSoundness.Proofs.affine_erasure hG z labels f hf hsmall hloss
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpectralSoundness.Packets

end
-- FROZEN_ANCHOR_SUFFIX_END
