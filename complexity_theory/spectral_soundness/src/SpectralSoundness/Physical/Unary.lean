/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.LocalTemplate
public import SpectralSoundness.Reduction.EvaluationCost

/-!
# Unary syntax of the scheduled local checks

Negating an entry preserves its width and error budget, so neither of those
bounds controls the cost of traversing the expression. Here we count sign
operations in the actual syntax before substituting any approximate literals.

* `RowAction.unaryCount_template_le` charges the two complements around the
  embedded pass. The recovery permutation and spectator identity are free of signs.
* `Physical.Plan.checkUnaryBound` counts the passes in one color after pruning
  to at most B³ row-copies. The product contracts over the fixed payload basis.
  Symmetry rejection is already a single rational leaf, even for a pair of sites.
* `Input.unaryCount_localTemplate_le` includes the aligned repetition and applies
  at every output occurrence. Its bound depends on the schedule alone.
-/

@[expose] public section

namespace SpectralSoundness

open Reduction

namespace Reduction

/-- Only inclusion into a valid block can expose both negations. A skipped
readout is a single zero, and garbage coordinates contribute only a delta. -/
theorem RowAction.unaryCount_template_le {I X : Type} {arity : I → ℕ}
    (r : RowAction arity X) (x y : X) : (r.template.entry x y).unaryCount ≤ 2 := by
  cases r with
  | inactive => exact Nat.zero_le _
  | active i e ρ =>
    simp only [RowAction.template, MatrixTemplate.recoveryTest, MatrixTemplate.pullback,
      MatrixTemplate.tensor, MatrixTemplate.invalidReject, MatrixTemplate.complement,
      MatrixTemplate.sub, MatrixTemplate.pad, MatrixTemplate.identity, MatrixTemplate.rational,
      MatrixTemplate.projector, MatrixTemplate.input, LiteralExpr.unaryCount]
    split
    · split
      · exact le_rfl
      · exact Nat.le_succ 1
    · exact Nat.le_succ 1

/-- A permutation changes the two selected indices, not the expression at those indices. -/
theorem MatrixTemplate.unaryCount_pullback_le {α X Y : Type} {T : MatrixTemplate α X}
    {u : ℕ} (h : ∀ i j, (T.entry i j).unaryCount ≤ u) (e : Y ≃ X) (i j : Y) :
    ((T.pullback e).entry i j).unaryCount ≤ u := h (e i) (e j)

end Reduction

namespace Physical.Plan

open Walk

/-- A row has at most two negations, and turning it into a pass adds one.
Maximize over all permitted lengths, then charge the final joint complement. -/
def checkUnaryBound (G B : ℕ) : ℕ :=
  (Finset.range (B ^ 3 + 1)).sup fun n ↦
    MatrixTemplate.orderedUnary 3 (colorPayloadDimension G B) n + 1

variable {N G B g : ℕ} {F I : Type} {Q : Matrix (Fin N) (Fin N) ℝ}
  [Field F] [Fintype F] [DecidableEq F] [Fintype I]
  (p : Plan N G B g F I) (hG : 2 ≤ G) (hp : p.Proper)

include hp in
/-- The order enumerates only the retained row-copy type. In particular its
length can be zero, even when other colors contain many rows. -/
theorem unaryCount_colorCheckTemplate_le (w : Fin N) (c : Fin g) :
    ∀ x y, ((p.colorCheckTemplate hG w c).entry x y).unaryCount ≤ checkUnaryBound G B := by
  have h := MatrixTemplate.unaryCount_controlledReject_le (p.colorPayloadBasis w)
    (fun l q ↦ (p.colorRowAction hG w c l q).unaryCount_template_le)
    (p.badLabels w) Finset.univ.toList
  rw [Finset.length_toList, Finset.card_univ] at h
  have hm := Finset.mem_range.mpr (Nat.lt_succ_of_le (p.card_colorRowCopies_le w c hp))
  -- Neither the label-payload separation nor the singleton support introduces nodes.
  have ht := MatrixTemplate.unaryCount_pullback_le h (p.vertexBasis w)
  have hs := MatrixTemplate.unaryCount_pullback_le ht (singletonBasis w p.dimension)
  exact fun x y ↦ (hs x y).trans (Finset.le_sup
    (f := fun n ↦ MatrixTemplate.orderedUnary 3 (colorPayloadDimension G B) n + 1) hm)

variable (r : PacketRow Q (g + 1))

include hp in
/-- Both symmetry branches store their signed fraction directly, so only
successor tags at vertices require the ordered-product estimate. -/
theorem unaryCount_checkTemplate_le :
    ∀ x y, ((p.checkTemplate hG r).entry x y).unaryCount ≤ checkUnaryBound G B := by
  rcases r with ⟨w, c⟩ | a
  · cases c using Fin.cases with
    | zero => exact fun _ _ ↦ Nat.zero_le _
    | succ c => exact p.unaryCount_colorCheckTemplate_le hG hp w c
  · exact fun _ _ ↦ Nat.zero_le _

include hp in
/-- Each numbered copy supplies a pass, and the final joint rejection costs
one further negation. Port numbering itself only selects indices. -/
theorem unaryCount_repeatedCheckTemplate_le (t : ℕ) :
    ∀ x y, ((p.repeatedCheckTemplate hG r t).entry x y).unaryCount ≤
      t * (checkUnaryBound G B + 1) + 1 := by
  let e := ((rowSites r).orderIsoOfFin rfl).toEquiv.arrowCongr (Equiv.refl (Fin p.dimension))
  exact MatrixTemplate.unaryCount_repeated_le
    (MatrixTemplate.unaryCount_pullback_le (p.unaryCount_checkTemplate_le hG hp r) e) t

end Physical.Plan

namespace Input

open Schedule Walk

/-- Fixed sign count per entry, independent of the ambient qubit and occurrence counts. -/
def packetUnaryBound (k Δ j : ℕ) : ℕ :=
  copies k Δ j * (Physical.Plan.checkUnaryBound (2 ^ j) (fieldSize k Δ j) + 1) + 1

/-- Proper coloring supplies the local length bound for the actual sorted occurrence. -/
theorem unaryCount_localTemplate_le {Γ : LocalLiteralLanguage} {k Δ n : ℕ}
    (H : InputHamiltonianSpec Γ k Δ n) {j : ℕ} (hj : 0 < j) (i : Fin (packetOutput H hj).count) :
    ∀ x y, ((localTemplate H hj i).entry x y).unaryCount ≤ packetUnaryBound k Δ j := by
  classical
  dsimp only [packetOutput, amplify, repeatedOutput, Repetition.repeatedEnsemble,
    package, packetEnsemble] at i ⊢
  exact (plan H j).unaryCount_repeatedCheckTemplate_le (gain_ge_two hj) (plan_proper H j)
    (rowIndex (walkLaw H j) (Δ + 2) i) (copies k Δ j)

end Input

end SpectralSoundness

end
