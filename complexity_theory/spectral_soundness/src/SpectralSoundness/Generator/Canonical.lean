/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Unpack
public import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn

/-!
# Moving scalar zeros to the end of the occurrence list

The compiler forgets the positions of empty rows. To compare the reconstructed instance
with the input, partition the original indices stably by arity. This is a permutation of
indices, not a matching by row values, so repeated occurrences cause no ambiguity.

* `canonicalIndex` takes each new position to its source index. Transport along this
  bijection gives `canonicalInput` the same overlap bound and the same Hamiltonian.
* `map_nonemptyIndices_canonicalInput` preserves the order even at the index level.
  The active dictionary, numeric rows and scalar latch are consequently unchanged.
* `restoreRows_eq_inputRows_canonicalInput` identifies the result of reading and padding
  the two blocks. Only here is it necessary that every discarded scalar be zero.
-/

public section

namespace SpectralSoundness.Generator

open Input Hamiltonian

variable {Γ : LocalLiteralLanguage} {k din n : ℕ} (H : InputHamiltonianSpec Γ k din n)

/-- Scalar positions, in their original order, complement the positive-arity positions. -/
@[expose] def scalarIndices : List (Fin H.M) :=
  (List.finRange H.M).filter fun i ↦ !decide (0 < (H.arity i).val)

/-- Stable partition of all source positions, with positive arities first. -/
@[expose] def canonicalIndices : List (Fin H.M) := nonemptyIndices H ++ scalarIndices H

/-- Each source position occurs once, even if every literal and port list is repeated. -/
theorem canonicalIndices_perm : (canonicalIndices H).Perm (List.finRange H.M) :=
  List.filter_append_perm (fun i ↦ decide (0 < (H.arity i).val)) _

/-- The original normalization count is retained. -/
theorem canonicalIndices_length : (canonicalIndices H).length = H.M :=
  (canonicalIndices_perm H).length_eq.trans List.length_finRange

/-- The new-to-old occurrence permutation uses lookup for its forward direction and
index search for its inverse. Neither operation tests equality of operators. -/
@[expose] def canonicalIndex : Fin (canonicalIndices H).length ≃ Fin H.M :=
  List.Nodup.getEquivOfForallMemList _ ((canonicalIndices_perm H).nodup_iff.mpr
    (List.nodup_finRange _)) fun i ↦ (canonicalIndices_perm H).mem_iff.mpr (List.mem_finRange i)

/-- Enumerating the new positions and reading back their source indices realizes the partition. -/
theorem map_canonicalIndex :
    (List.finRange (canonicalIndices H).length).map (canonicalIndex H) = canonicalIndices H := by
  rw [← List.ofFn_eq_map]
  exact List.ofFn_get _

/-- Reorder the source specification by the occurrence bijection. Each neighbor of a
new occurrence maps injectively to a neighbor of its source occurrence. -/
@[expose] def canonicalInput : InputHamiltonianSpec Γ k din n where
  M := (canonicalIndices H).length
  M_pos := by rw [canonicalIndices_length]; exact H.M_pos
  arity i := H.arity (canonicalIndex H i)
  layout := {
    wires := fun i ↦ H.layout.wires (canonicalIndex H i)
    degree_le := by
      intro i
      refine le_trans ?_ (H.layout.degree_le (canonicalIndex H i))
      apply Finset.card_le_card_of_injOn (canonicalIndex H) _ (canonicalIndex H).injective.injOn
      intro j hj
      obtain ⟨hne, meet⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨(canonicalIndex H).injective.ne (Finset.mem_erase.mp hne).1, Finset.mem_univ _⟩, meet⟩ }
  word i := H.word (canonicalIndex H i)
  valid i := H.valid (canonicalIndex H i)

/-- The reconstructed length counts the scalar suffix as well as the positive prefix. -/
theorem canonicalInput_M : (canonicalInput H).M = H.M := canonicalIndices_length H

/-- Membership in the scalar suffix is determined by arity, not the literal word. -/
theorem mem_scalarIndices (i : Fin H.M) : i ∈ scalarIndices H ↔ (H.arity i).val = 0 := by
  simp [scalarIndices, List.mem_finRange]

/-- The positive-arity rows occupy exactly the initial segment of the new list. -/
theorem canonicalInput_arity_pos_iff (i : Fin (canonicalInput H).M) :
    0 < ((canonicalInput H).arity i).val ↔ i.val < (nonemptyIndices H).length := by
  have bound : i.val < (nonemptyIndices H ++ scalarIndices H).length := i.isLt
  change 0 < (H.arity ((nonemptyIndices H ++ scalarIndices H)[i.val]'bound)).val ↔ _
  by_cases hi : i.val < (nonemptyIndices H).length
  · rw [List.getElem_append_left hi]
    exact iff_of_true ((mem_nonemptyIndices H _).mp (List.getElem_mem _)) hi
  · rw [List.getElem_append_right (Nat.le_of_not_gt hi),
      (mem_scalarIndices H _).mp (List.getElem_mem _)]
    exact iff_of_false (Nat.lt_irrefl _) hi

/-- Even equal positive rows are traced back to the same original indices in order. -/
theorem map_nonemptyIndices_canonicalInput :
    (nonemptyIndices (canonicalInput H)).map (fun i : Fin (canonicalInput H).M ↦
      canonicalIndex H i) = nonemptyIndices H := by
  let p := fun i ↦ decide (0 < (H.arity i).val)
  change (((List.finRange _).filter (p ∘ canonicalIndex H)).map (canonicalIndex H)) = _
  rw [← List.filter_map, map_canonicalIndex, canonicalIndices, List.filter_append]
  have keep : (nonemptyIndices H).filter p = nonemptyIndices H :=
    List.filter_eq_self.mpr fun i hi ↦ decide_eq_true ((mem_nonemptyIndices H i).mp hi)
  have skip : (scalarIndices H).filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    simp only [p, (mem_scalarIndices H i).mp hi, Nat.lt_irrefl, decide_false, Bool.false_eq_true,
      not_false_eq_true]
  rw [keep, skip, List.append_nil]

/-- The size of the retained prefix is unchanged, with all repetitions counted. -/
theorem nonemptyIndices_canonicalInput_length :
    (nonemptyIndices (canonicalInput H)).length = (nonemptyIndices H).length := by
  simpa only [List.length_map] using congrArg List.length (map_nonemptyIndices_canonicalInput H)

/-- Permuting occurrences preserves the scalar latch, including on the identity branch. -/
theorem hasScalarOne_canonicalInput : hasScalarOne (canonicalInput H) = hasScalarOne H := by
  let p := fun i ↦ decide ((H.arity i).val = 0 ∧ H.word i = [true])
  change (List.finRange _).any (p ∘ canonicalIndex H) = (List.finRange H.M).any p
  rw [← List.any_map, map_canonicalIndex]
  exact (canonicalIndices_perm H).any_eq

/-- A permutation changes neither membership nor sorted order in the active dictionary. -/
theorem activeWires_canonicalInput : activeWires (canonicalInput H) = activeWires H := by
  apply (List.sortedLT_iff_pairwise.mpr (activeWires_sorted _)).eq_of_mem_iff
    (List.sortedLT_iff_pairwise.mpr (activeWires_sorted _))
  intro w
  rw [mem_activeWires, mem_activeWires]
  constructor
  · rintro ⟨i, j, hj⟩
    exact ⟨canonicalIndex H i, j, hj⟩
  · rintro ⟨i, j, hj⟩
    obtain ⟨l, rfl⟩ := (canonicalIndex H).surjective i
    exact ⟨l, j, hj⟩

/-- The two blocks and the header are exactly reproducible from the canonical input. -/
theorem inputTables_canonicalInput : inputTables (canonicalInput H) = inputTables H := by
  have rows : reindexedRows (canonicalInput H) = reindexedRows H := by
    rw [reindexedRows, reindexedRows, ← map_nonemptyIndices_canonicalInput H, List.map_map]
    apply List.map_congr_left
    intro i _
    rw [Function.comp_apply, ← reindex_inputRow, ← reindex_inputRow, activeWires_canonicalInput]
    rfl
  rw [inputTables, inputTables, rows, canonicalInput_M, hasScalarOne_canonicalInput,
    activeWires_canonicalInput]

/-- Reindexing the sum changes no matrix entry, without assuming that any terms commute. -/
theorem inputHamiltonian_canonicalInput :
    inputHamiltonian (canonicalInput H) = inputHamiltonian H := by
  apply Subtype.ext
  exact Equiv.sum_comp (canonicalIndex H) fun i ↦ (inputProjector H i).val

/-- Raw ground energy agrees before any normalization by the occurrence count. -/
theorem groundEnergy_canonicalInput :
    groundEnergy (inputHamiltonian (canonicalInput H)) = groundEnergy (inputHamiltonian H) :=
  congrArg groundEnergy (inputHamiltonian_canonicalInput H)

/-- The restored zero suffix accounts for exactly the source positions omitted by the scan. -/
theorem inputRows_canonicalInput (clear : hasScalarOne H = false) :
    inputRows (canonicalInput H) = (nonemptyIndices H).map (inputRow H) ++
      List.replicate (H.M - (nonemptyIndices H).length) Row.scalarZero := by
  have len : H.M - (nonemptyIndices H).length = (scalarIndices H).length := by
    have count := canonicalIndices_length H
    rw [canonicalIndices, List.length_append] at count
    omega
  change (List.finRange _).map (inputRow H ∘ canonicalIndex H) = _
  rw [← List.map_map, map_canonicalIndex, canonicalIndices, List.map_append, len]
  congr 1
  apply List.map_eq_replicate_iff.mpr
  intro i hi
  have zero := (mem_scalarIndices H i).mp hi
  have literal := (inputTables_scalarOne_eq_false_iff H).mp clear i zero
  simp [inputRow, zero, literal, Row.scalarZero]

/-- The explicit parser produces the stable permutation, not just some source preimage. -/
theorem restoreRows_eq_inputRows_canonicalInput (active : (inputTables H).header.tag = .active) :
    (inputTables H).restoreRows n = some (inputRows (canonicalInput H)) := by
  rw [restoreRows_inputTables H active,
    inputRows_canonicalInput H ((inputTables_tag_active_iff H).mp active).1]

end SpectralSoundness.Generator

end
