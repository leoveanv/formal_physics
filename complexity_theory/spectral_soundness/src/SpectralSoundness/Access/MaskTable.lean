/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Shape
import Mathlib.Data.Set.Finite.List

/-!
# A finite table of visible source masks

The input can name arbitrarily many sources. Only owners of selected slots
contribute to the symmetry profile. Its ordered masks can therefore serve as
finite lookup keys without a bound on the names themselves.

* `profile_count` bounds the visible sources by the number of port-slot pairs.
* `profile_finite` gives a finite cover independent of the routing plan.
* `mask_injective` and `masks_same` recover masks and arity from framed bits.
-/

public section

namespace SpectralSoundness.Access

open Compute Physical

variable {N G B g m : ℕ} {F : Type}

/-- Every retained source owns a slot on a selected port, even when ports repeat. -/
theorem profile_count {d : ℕ} (p : Plan N G B g F (Fin m)) (u : Fin d → Fin N) :
    (profile p u).length ≤ d * B := by
  -- Filter source names first, so that counting never merges equal masks.
  rw [profile, List.ofFn_eq_map, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
  let src (z : Fin d × Fin B) := owner p (u z.1) z.2
  calc
    _ ≤ (Finset.univ.image src).card := by
      apply Finset.card_le_card
      intro x hx
      have vis := (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
      simp only [Function.comp_apply, visible, sourceMask, decide_eq_true_eq] at vis
      obtain ⟨i, b, eq⟩ := vis
      exact Finset.mem_image.mpr ⟨(i, b), Finset.mem_univ _, eq⟩
    _ ≤ Fintype.card (Fin d × Fin B) := Finset.card_image_le
    _ = d * B := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- At fixed port and slot counts a finite table covers all possible profiles. -/
theorem profile_finite (d B : ℕ) :
    Set.Finite {l : List (Mask d B) | l.length ≤ d * B} :=
  List.finite_length_le (Mask d B) (d * B)

/-- The framed encoding determines each row and each bit at fixed arity. -/
theorem mask_injective (d B : ℕ) : Function.Injective (maskBits (a := d) (B := B)) := by
  intro u v h
  have rows := List.ofFn_injective (series_injective Function.injective_id h)
  exact funext fun i ↦ List.ofFn_injective (congrFun rows i)

/-- The frames also recover the port count, even when every row is empty. -/
theorem masks_same {d e : ℕ} (u : Mask d B) (v : Mask e B)
    (h : maskBits u = maskBits v) : ∃ he : d = e, he ▸ u = v := by
  have he : d = e := by
    simpa only [List.length_ofFn] using
      congrArg List.length (series_injective Function.injective_id h)
  subst e
  exact ⟨rfl, mask_injective d B h⟩

end SpectralSoundness.Access

end
