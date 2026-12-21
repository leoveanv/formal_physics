/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Rule

/-!
# Active row decisions in fixed coordinates

The column scan knows the occurrence, but the finite decision table sees only
the two payloads and the selected positions in the fixed site alphabet.

* `bits_decideCell_unit` drops the occurrence while preserving both qubit words.
* `code_transport` reindexes the selected inputs and all untouched registers.
  Interpolation sees identical samples in port order, so its recovered symbols
  and computed missing evaluations coincide on each axis.
-/

public section

namespace SpectralSoundness.Access

open Reduction Packets

-- The inverse qubit words depend on the embedding, not on the occurrence label.
private theorem bits_decideCell_unit {J U : Type} [DecidableEq U] {ar : J → ℕ}
    (i : J) (q : (Fin (ar i) → Fin 2) ↪ U) (x y : U) :
    (decideCell (a := ar) i q x y).bits =
      (decideCell (a := fun _ : Unit ↦ ar i) () q x y).bits := by
  unfold decideCell
  split_ifs <;> rfl

variable {G B : ℕ} {F : Type} [Field F] [DecidableEq F]

/-- Inspecting a physical activation gives the fixed cell code, including the comparison
of the entire spectator on arbitrary assignments. -/
theorem code_transport {J X : Type} [Fintype X] [DecidableEq X] {ar : J → ℕ}
    (i : J) (e : X ≃ Position G B F) (z : Fin (2 * G - 1) ↪ F)
    (hG : 2 ≤ G) (qubit : Fin 2 ↪ F)
    (R : Fin (ar i) → Finset (Fin (2 * G - 1))) (h : ∀ i, (R i).card = G)
    (f : (Σ i, ↥(R i)) ↪ X) (x y : Payload G B F) :
    let act : RowAction ar (X → F) := .active i qubit.arrowCongrRight
      (payloadRecovery z hG R h f)
    (inspect act (x ∘ e) (y ∘ e)).bits =
      cellCode z hG qubit R h (f.trans e.toEmbedding) x y := by
  let ρ := payloadRecovery z hG R h f
  let σ := payloadRecovery z hG R h (f.trans e.toEmbedding)
  -- The address equivalence restricts to the complements of the two selected ranges.
  let unused : {u // u ∉ Set.range f} ≃ {v // v ∉ Set.range (f.trans e.toEmbedding)} :=
    e.subtypeEquiv fun u ↦ by
      simp only [Set.mem_range, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
        e.injective.eq_iff]
  have spectators : (ρ (x ∘ e)).2 = (ρ (y ∘ e)).2 ↔ (σ x).2 = (σ y).2 := by
    rw [Prod.ext_iff, Prod.ext_iff]
    -- The computed missing evaluations agree definitionally by the recovery formula.
    refine and_congr Iff.rfl ?_
    rw [funext_iff, funext_iff]
    exact unused.forall_congr fun _ ↦ Iff.rfl
  dsimp only [cellCode, inspect]
  by_cases same : (ρ (x ∘ e)).2 = (ρ (y ∘ e)).2
  · rw [ite_eq_left same, ite_eq_left (spectators.mp same)]
    -- The same samples also give the same leading coefficients on each axis.
    exact bits_decideCell_unit (ar := ar) i qubit.arrowCongrRight (σ x).1 (σ y).1
  · rw [ite_eq_right same, ite_eq_right (spectators.not.mp same)]
    rfl

end SpectralSoundness.Access

end
