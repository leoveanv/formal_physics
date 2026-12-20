/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.LocalTemplate

/-!
# Uniform rational accuracy at every scheduled output term

To control the local operator norm, charge at most the dimension of a two-site
table, even for a loop or a vertex. The site alphabet is determined by the
scheduled bit width, not the number of input rows. The resulting guard is
additive in the requested precision and common to all occurrences.

* `packetGuard` and `packetWidth` depend only on locality, overlap and gain exponent.
* `localTemplate_accuracy` bounds both the width of every rational component and
  the operator error against the exact listed projector. Different occurrences
  and different copies may reuse the same approximate input entries.
-/

@[expose] public section

namespace SpectralSoundness.Input

open Reduction Schedule
open scoped Matrix.Norms.L2Operator

/-- Extra input bits covering the entry budget and at most two site dimensions. -/
def packetGuard (k Δ j : ℕ) : ℕ :=
  (packetEntryBound k Δ j).guard ((2 ^ dataWidth k Δ j) ^ 2)

/-- Multiply one plus the input component width by this factor for the output. -/
def packetWidth (k Δ j : ℕ) : ℕ := (packetEntryBound k Δ j).width

-- Bound the dimension while the site alphabet is abstract. The template still
-- indexes the original ports and does not need padding for this estimate.
private theorem card_basis_le (o : Output) (i : Fin o.count) :
    Fintype.card (Fin (o.checks.arity i).val → Fin o.dim) ≤ o.dim ^ 2 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 2) o.checks.dim_ge_two)
    (Nat.le_of_lt_succ (o.checks.arity i).isLt)

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n)
  {j : ℕ} (hj : 0 < j) (i : Fin (packetOutput H hj).count)

/-- All input accuracy requirements concern original row entries. The comparison
is in Euclidean operator norm on the actual local ports of occurrence i. -/
theorem localTemplate_accuracy (p bits : ℕ)
    (w : RowAddress (fun a ↦ ((plan H j).row a).arity) → RatPair)
    (hw : ∀ a, (w a).fits bits)
    (he : ∀ a, ‖(w a).toComplex -
      ProjectorAddress.value (fun b ↦ ((plan H j).row b).reject) a‖ ≤
        dyadicError (p + packetGuard k Δ j)) :
    (∀ x y, ((localTemplate H hj i).evalRat w x y).fits (packetWidth k Δ j * (bits + 1))) ∧
      ‖((localTemplate H hj i).evalRat w).map RatPair.toComplex -
        ((packetOutput H hj).checks.term i).val‖ ≤ dyadicError p := by
  have hd := (card_basis_le (packetOutput H hj) i).trans_eq
    (congrArg (fun q : ℕ ↦ q ^ 2) (amplify_dimension H j (packetCheck H hj)))
  have h := (within_localTemplate H hj i).projector_accuracy
    (fun a ↦ ((plan H j).row a).reject) hd p bits w hw he
  rw [eval_localTemplate] at h
  exact h

end SpectralSoundness.Input

end
