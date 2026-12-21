/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Active
import SpectralSoundness.Compute.Decode
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

/-!
# Reading retained occurrences from compact active tables

The walk and the literal reader need the canonical positive rows, not the
omitted scalar suffix. The canonical input emits exactly the original tables,
so a scan of the two counted blocks suffices. The four header fields stay
binary: neither the ambient wire bound nor the original row count controls a loop.

* `retained_side` rounds up the square root of the explicit dictionary length.
* `retained_ports` reads the ordered ranks, already in row-major site coordinates.
* `retained_literals` reverses the low-bit-first digits and removes the sentinel,
  retaining even empty words, leading zeros and repeated occurrences.
-/

public section

namespace SpectralSoundness.Access

open Compute Generator Input Reduction Complexity

-- Discard the four codewords without converting their numerical values to tallies.
private theorem without_header {I : Type} {x y : I → Bits} {hdr : I → TableHeader}
    (h : Feasible x (fun i ↦ (hdr i).encode ++ y i)) : Feasible x y := by
  simp only [TableHeader.encode, List.append_assoc] at h
  exact h.gamma_split.snd.gamma_split.snd.gamma_split.snd.gamma_split.snd

variable (k Δ : ℕ)

-- Canonicalization changes no bits. Keep the second block intact for its own decoder.
private theorem active_blocks :
    Feasible (Active.tape (k := k) (Δ := Δ)) (fun a ↦
      pack (series (series Nat.bits) ((activeWires a.canonical).map fun w ↦ [w]))
        (blockBits (reindexedRows a.canonical))) := by
  apply Feasible.block
  apply without_header (hdr := fun a ↦ (inputTables a.canonical).header)
  refine (Feasible.id _).congr fun a ↦ ?_
  rw [Active.tape, ← inputTables_canonicalInput, InputTables.encode, List.append_assoc]
  rfl

/-- Compute the unary side from the dictionary count, enforcing the minimum side of two. -/
theorem retained_side :
    Feasible (Active.tape (k := k) (Δ := Δ)) (fun a ↦ tally (activeSide a.canonical)) := by
  have count : Feasible (Active.tape (k := k) (Δ := Δ))
      (fun a ↦ tally (activeWires a.canonical).length) :=
    (active_blocks k Δ).fst.count_list.congr fun _ ↦ by rw [List.length_map]
  have root := count.binary.root.to_tally ((count.tally_bound.add (.const _ 1)).of_le fun a ↦ by
    have := Nat.sqrt_le_self (activeWires a.canonical).length
    unfold ceilRoot
    split <;> omega)
  exact (((Feasible.const _ (tally 2)).tally_sub root).tally_add root).congr fun _ ↦ by
    rw [Nat.sub_add_eq_max, activeSide]

-- Dropping the highest bit leaves exactly the positions below the packing sentinel.
private theorem unpack_literal (w : Bits) : (packedWord w).bits.reverse.tail = w := by
  refine Eq.trans ?_ (packedWord_roundtrip w)
  let n := packedWord w
  have len : n.bits.length = n.log2 + 1 := by
    rw [Nat.size_eq_bits_len]
    exact le_antisymm (Nat.size_le.mpr Nat.lt_log2_self)
      ((Nat.log2_lt (packedWord_pos w).ne').mpr (Nat.lt_size_self n))
  rw [List.tail_reverse, List.map_reverse]
  suffices n.bits.dropLast = (List.range n.log2).map n.testBit from congrArg List.reverse this
  refine List.ext_getElem (by simp only [List.length_dropLast, len, Nat.add_sub_cancel,
    List.length_map, List.length_range]) ?_
  intro i hi _
  rw [List.getElem_dropLast, List.getElem_map, List.getElem_range, Nat.testBit_eq_inth,
    List.getI_eq_getElem _ (by rw [List.length_dropLast] at hi; omega)]

-- A raw row carries its site coordinates as naturals, independent of the ambient square.
private def fields (r : Row) : List ℕ :=
  r.wires.length :: (r.wires ++ [packedWord r.word])

-- Count the payload frames rather than trusting a binary arity as a loop bound.
private theorem split_row {I : Type} {x : I → Bits} {r : I → Row}
    (h : Feasible x (fun i ↦ series Nat.bits (fields (r i)))) :
    Feasible x (fun i ↦ pack (series Nat.bits (r i).wires) (r i).word) := by
  simp only [fields, series_cons] at h
  have payload := h.snd
  have count : Feasible x (fun i ↦ tally (r i).wires.length) :=
    (payload.count_list.tally_sub (.const _ (tally 1))).congr fun i ↦ by
      rw [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  have last : Feasible x (fun i ↦ pack (packedWord (r i).word).bits []) :=
    (payload.drop_list count).congr fun i ↦ by rw [List.drop_left]; rfl
  exact ((payload.take_list count).congr fun _ ↦ by rw [List.take_left]).pair
    (last.fst.reverse.tail.congr fun i ↦ unpack_literal (r i).word)

private def dense_row {k Δ : ℕ} (a : Active k Δ) (i : Fin a.canonical.M) : Row :=
  ⟨List.ofFn fun j ↦ (walkPlace a.canonical i j).val, a.canonical.word i⟩

-- The rank in each physical record is already its site index after square placement.
private theorem fields_dense_row {k Δ : ℕ} (a : Active k Δ) (i : Fin a.canonical.M) :
    fields (dense_row a i) = reindexedRow a.canonical i := by
  have port (j : Fin (a.canonical.arity i).val) :
      (walkPlace a.canonical i j).val = (reindexedPlace a.canonical i j).val :=
    congrArg Fin.val (squareIndex_squareWire a.canonical (reindexedPlace a.canonical i j))
  simp only [fields, dense_row, List.ofFn_eq_map, List.length_map,
    List.length_finRange, port, reindexedRow, List.cons_append]

-- Reinterpret each decoded frame as a row without changing its bits or position.
private theorem raw_rows :
    Feasible (Active.tape (k := k) (Δ := Δ))
      (fun a ↦ series (fun r ↦ series Nat.bits (fields r)) (a.rows.map (dense_row a))) := by
  have rows := ((active_blocks k Δ).snd.append (.nil _)).block.fst
  refine rows.congr fun a ↦ ?_
  simp only [series, Active.rows, reindexedRows, List.flatMap_map, fields_dense_row]

/-- Read the positive supports in occurrence order, preserving the local port order. -/
theorem retained_ports :
    Feasible (Active.tape (k := k) (Δ := Δ))
      (fun a ↦ series (series Nat.bits) a.ports) := by
  have ports := (raw_rows k Δ).map_list (out := series Nat.bits) (f := fun _ ↦ Row.wires)
    (split_row (Feasible.id _).snd).fst
  exact ports.congr fun a ↦ by rw [List.map_map]; rfl

/-- Recover each raw literal in the same occurrence order as the port table. -/
theorem retained_literals :
    Feasible (Active.tape (k := k) (Δ := Δ)) (fun a ↦ words a.literals) := by
  have literals := (raw_rows k Δ).map_list (out := id) (f := fun _ ↦ Row.word)
    (split_row (Feasible.id _).snd).snd
  exact literals.congr fun a ↦ by rw [List.map_map]; rfl

end SpectralSoundness.Access

end
