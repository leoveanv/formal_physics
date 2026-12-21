/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Families

/-!
# Selecting a color sector from a served request

The two fixed basis words determine the label arrays and payload positions.
The source partition still depends on the selected site and the input table.
Only a legal common sector invokes the ordered contraction; no substitution
or commutation of factors is needed to dispatch the remaining cases.

* `color_cell_sector` decodes the singleton support and the physical vertex basis.
* `partition_bits` compares the owners at every pair of column offsets.
* `admissible_bits` realizes the legality test by a finite table of partitions.
* `color_process` combines these tests with the guarded product program.
-/

public section

namespace SpectralSoundness.Access

open Compute Input Schedule Physical Generator Reduction Packets Walk

variable {k Δ j : ℕ}

section Sector

variable {N G B g m : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]

-- Undo both pullbacks before inspecting the control on the label register.
private theorem run_sector (p : Plan N G B g F (Fin m)) (w : Fin N) (c : Fin g)
    (hG : 2 ≤ G) (a : RowAddress (fun i ↦ (p.row i).arity) → RatPair)
    (u v : Fin (dim G B)) :
    let l := labels p.index u
    let x := payload p.index u
    let y := payload p.index v
    let basis := Access.payloadBasis (G := G) p.index
    let axis := p.colorPayloadBasis w
    let factor := fun q ↦ (p.actionRun w c hG (labelsAt p w l) q).value.template
    atCell (p.colorRun w c hG).value a (fun _ ↦ u) (fun _ ↦ v) =
      if l = labels p.index v then
        if decide (p.Legal w (labelsAt p w l)) then
          atCell (MatrixTemplate.reject axis factor (p.factorScan w c)) a
            (axis (basis.symm x)) (axis (basis.symm y))
        else (RatPair.mk (if x = y then 1 else 0) 0).word
      else (RatPair.mk 0 0).word := by
  dsimp only [Plan.colorRun, atCell, MatrixTemplate.pullback, MatrixTemplate.colorReject,
    MatrixTemplate.controlledReject, MatrixTemplate.labelControlled]
  -- The singleton pullback evaluates a constant port word at its only coordinate.
  erw [vertex_coordinates p w u, vertex_coordinates p w v]
  simp only [payload_coordinates, Equiv.apply_symm_apply, (labels_injective p w).eq_iff,
    Plan.badLabels, Bool.not_eq_true', decide_eq_false_iff_not, ite_not,
    decide_eq_true_eq]
  split
  · split
    · rfl
    · simp only [MatrixTemplate.identity, MatrixTemplate.rational,
        (payload_injective p w).eq_iff, LiteralExpr.evalRat]
  · rfl

end Sector

open Classical in
/-- Reduce a full color entry at either guard to fixed site digits and the live sector test. -/
theorem color_cell_sector (s : Served k Δ j) (hj : 0 < j) (refl : Bool)
    (w : Vertex s) (c : Fin (Δ + 1)) (u v : Site k Δ j) :
    let e := Schedule.index k Δ j
    let l := labels e u
    let x := payload e u
    let y := payload e v
    let basis := Access.payloadBasis (G := 2 ^ j) e
    colorCell s hj refl w c u v =
      if l = labels e v then
        if admissible s w l then
          contraction s hj refl w c l (basis.symm x) (basis.symm y)
        else (RatPair.mk (if x = y then 1 else 0) 0).word
      else (RatPair.mk 0 0).word := by
  have h := run_sector (sitePlan s) w c (gain_ge_two hj) (datum s refl) u v
  simp only [admissible, decide_eq_true_eq] at h ⊢
  exact h

variable {I : Type} {x : I → Bits} {s : I → Served k Δ j} {w : (i : I) → Vertex (s i)}

-- A mask has fixed dimensions, so both enumerations can be unrolled in their given order.
private theorem emit_mask {a B : ℕ} (f : I → Mask a B)
    (test : ∀ b c, Feasible x (fun i ↦ [f i b c])) :
    Feasible x (fun i ↦ maskBits (f i)) := by
  simp only [maskBits, words, series, List.ofFn_eq_map, List.flatMap_map, id_eq]
  apply Feasible.unroll
  intro b _
  apply Feasible.framed
  simp only [List.map_eq_flatMap]
  exact Feasible.unroll _ _ fun c _ ↦ test b c

/-- Compare the actual source names at every pair of offsets of the selected column. -/
theorem partition_bits (tape : Feasible x (fun i ↦ (s i).tape))
    (site : Feasible x (fun i ↦ tally (w i).val)) :
    Feasible x (fun i ↦ maskBits (partition (sitePlan (s i)) (w i))) := by
  have name := owner_bits j (a := fun i ↦ (s i).selection.active) (w := w)
    (request_fields tape).1 site
  apply emit_mask
  intro b c
  refine ((name b).bits_eq (name c)).congr fun i ↦ ?_
  simp only [partition, Fin.val_inj]
  rfl

/-- Once a sector is fixed, its legality bit needs only the partition, not the names. -/
theorem admissible_bits (l : Sector k Δ j) (tape : Feasible x (fun i ↦ (s i).tape))
    (site : Feasible x (fun i ↦ tally (w i).val)) :
    Feasible x (fun i ↦ [admissible (s i) (w i) l]) := by
  refine (partition_bits (w := w) tape site).of_finite_image
    (mask_injective _ _) (Set.toFinite _) ?_
  intro i t h
  simp only [admissible, List.cons.injEq, and_true, decide_eq_decide]
  exact legality_congr _ _ _ _ h l

/-- Compute a color cell from a served request, using the ordered product only in a legal
common sector. In both other cases the answer is fixed by the two site digits. -/
theorem color_process {hj : 0 < j} (f : ProductProcess k Δ j hj) :
    ColorProcess k Δ j hj := by
  classical
  intro I x s w c refl tape site color u v
  let e := Schedule.index k Δ j
  let l := labels e u
  by_cases same : l = labels e v
  · let basis := Access.payloadBasis (G := 2 ^ j) e
    let a := payload e u
    let b := payload e v
    refine (admissible_bits (w := w) l tape site).branch ?_ ?_
    · let J := {i // admissible (s i) (w i) l = true}
      have product := f (I := J) (s := fun i ↦ s i.val)
        (w := fun i ↦ w i.val) (c := fun i ↦ c i.val) refl l
        (tape.reindex Subtype.val) (site.reindex Subtype.val) (color.reindex Subtype.val)
        (fun i ↦ i.property) (basis.symm a) (basis.symm b)
      refine product.congr fun i ↦ ?_
      rw [color_cell_sector, ite_eq_left same, ite_eq_left i.property]
    · refine (Feasible.const _ (RatPair.mk (if a = b then 1 else 0) 0).word).congr fun i ↦ ?_
      rw [color_cell_sector, ite_eq_left same, ite_eq_right (Bool.eq_false_iff.mp i.property)]
  · refine (Feasible.const x (RatPair.mk 0 0).word).congr fun i ↦ ?_
    rw [color_cell_sector, ite_eq_right same]

end SpectralSoundness.Access

end
