/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.CheckTemplate
public import SpectralSoundness.Physical.Block

/-!
# Local symbolic tables of the scheduled packet output

The output sorts the supported sampling outcomes before assigning each of them
a local projector. Taking that same row at the requested index preserves the
port order and keeps repeated occurrences distinct. The repetition schedule
depends only on the locality, overlap and gain exponent.

* `localTemplate` uses the output term's own port count and site alphabet.
* `eval_localTemplate` identifies exact substitution with the listed projector.
* `packetEntryBound` and `within_localTemplate` give one entry estimate for all
  terms of all inputs at the fixed schedule.
-/

@[expose] public section

namespace SpectralSoundness.Input

open Reduction Schedule Walk

/-- Component width multiplier and absolute error budget after the scheduled
number of aligned copies. Neither estimate uses the length of the input. -/
def packetEntryBound (k Δ j : ℕ) : EntryBound :=
  (Physical.Plan.checkEntryBound (2 ^ j) (fieldSize k Δ j)).repeated (copies k Δ j)

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n)
  {j : ℕ} (hj : 0 < j) (i : Fin (packetOutput H hj).count)

/-- Compile the occurrence at index i, including the site's copy regrouping.
The only literal variables are entries on the retained input rows. -/
noncomputable def localTemplate :
    MatrixTemplate (RowAddress fun a ↦ ((plan H j).row a).arity)
      (Fin ((packetOutput H hj).checks.arity i).val → Fin (packetOutput H hj).dim) := by
  classical
  -- Expose the stored arity before comparing indices, without evaluating the walk law.
  dsimp only [packetOutput, amplify, repeatedOutput, Repetition.repeatedEnsemble,
    package, packetEnsemble] at i ⊢
  exact (plan H j).repeatedCheckTemplate (gain_ge_two hj)
    (rowIndex (walkLaw H j) (Δ + 2) i) (copies k Δ j)

/-- Reading the actual retained reject matrices gives precisely the output term,
without embedding it on the other sites or multiplying it by the price. -/
theorem eval_localTemplate :
    (localTemplate H hj i).eval (ProjectorAddress.value fun a ↦ ((plan H j).row a).reject) =
      ((packetOutput H hj).checks.term i).val := by
  classical
  -- Once the packaging projections are gone, compare the two terms without
  -- reducing the cardinalities of the supported row sets.
  dsimp only [id, localTemplate, packetOutput, amplify, repeatedOutput, Repetition.repeatedEnsemble,
    package, packetEnsemble, packetCheck] at i ⊢
  with_reducible
    exact (plan H j).eval_repeatedCheckTemplate (gain_ge_two hj) (plan_proper H j)
      (rowIndex (walkLaw H j) (Δ + 2) i) (copies k Δ j)

/-- The common bound holds at the actual scheduled plan by properness of the
retained coloring, including when there are no retained rows. -/
theorem within_localTemplate :
    (localTemplate H hj i).Within (packetEntryBound k Δ j) := by
  classical
  dsimp only [packetOutput, amplify, repeatedOutput, Repetition.repeatedEnsemble,
    package, packetEnsemble] at i ⊢
  exact (plan H j).within_repeatedCheckTemplate (gain_ge_two hj) (plan_proper H j)
    (rowIndex (walkLaw H j) (Δ + 2) i) (copies k Δ j)

end SpectralSoundness.Input

end
