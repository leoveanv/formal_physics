/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Context

/-!
# Selecting a physical check from the request tape

The active numerical evaluator receives a position, not a row key. The price scan
orders its records by the same enumeration as the physical checks. Reading a framed
record at the requested position therefore recovers the key without searching by
weight or by support, either of which could identify several occurrences.

* `selected_bits` rebuilds the price tape from the compact tables and indexes it.
* `served_fields` skips the delimited reader replies, preserving the original request.
* `selected_arity` counts distinct endpoints only on the pair branch of the key.
-/

public section

namespace SpectralSoundness.Access

open Compute Input Generator Reduction Walk

-- The site count can vary. Index the serialized records, whose alphabet is always binary.
private theorem price_key_at {I : Type} {x : I → Bits} {N : I → ℕ} {J : ℕ}
    (T : (i : I) → PriceTable (N i) J) (n : I → ℕ)
    (bound : ∀ i, n i < (T i).rows.length)
    (table : Feasible x (fun i ↦ priceBits (T i)))
    (counter : Feasible x (fun i ↦ tally (n i))) :
    Feasible x (fun i ↦ keyBits ((T i).rows[n i]'(bound i)).key) := by
  let row := fun {m : ℕ} (r : PriceRow m J) ↦ pack (keyBits r.key) r.numerator.bits
  have data : Feasible x (fun i ↦ pack (T i).denominator.bits
      (words ((T i).rows.map row))) := by
    refine table.congr fun i ↦ ?_
    simp only [priceBits, words, series, List.flatMap_map, id_eq, row]
  have lt (i : I) : n i < ((T i).rows.map row).length := by
    rw [List.length_map]
    exact bound i
  have record : Feasible x (fun i ↦ row ((T i).rows[n i]'(bound i))) := by
    refine (data.snd.get_list counter lt).congr fun i ↦ ?_
    rw [List.getElem_map]
    rfl
  exact record.fst

/-- Read the exact tagged key of the requested occurrence, including the vertex local index. -/
theorem selected_bits (k Δ j : ℕ) :
    Feasible (Selection.tape (k := k) (Δ := Δ) (j := j))
      (fun s ↦ keyBits (key s)) := by
  let x := Selection.tape (k := k) (Δ := Δ) (j := j)
  let a := fun s : Selection k Δ j ↦ s.active
  have parts := request_parts (t := fun s ↦ inputTables (a s).input)
    (p := fun s ↦ s.precision) (n := fun s ↦ s.index.val) (Feasible.id x)
  have prices := parts.2.2.trans ((physical_prices k Δ j).reindex a)
  have bound (s : Selection k Δ j) :
      s.index.val < (priceTable (a s).canonical j).rows.length := by
    rw [priceTable_rows_eq, List.length_ofFn]
    exact s.index.isLt
  refine (price_key_at (fun s ↦ priceTable (a s).canonical j)
    (fun s ↦ s.index.val) bound prices parts.1).congr fun s ↦ ?_
  simp only [priceTable_rows_eq, List.getElem_ofFn]
  rfl

/-- Recover the unpadded request using only the actual length prefix on the supplied answers. -/
theorem served_fields (k Δ j : ℕ) :
    Feasible (Served.tape (k := k) (Δ := Δ) (j := j)) (fun s ↦ s.selection.tape) := by
  refine (Feasible.unary_block (u := Served.replies) (v := fun s ↦ s.selection.tape) ?_).snd
  refine (Feasible.id _).congr fun s ↦ ?_
  simp only [Served.tape, supplied, LiteralQuery.unary, tally, List.append_assoc,
    List.cons_append, List.nil_append]

-- Only the pair tag makes the second counter a site rather than a local index.
private def counters {N J : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} : PacketRow Q J → ℕ × ℕ
  | .inl v => (v.1.val, v.2.val)
  | .inr p => (p.1.1.val, p.1.2.val)

/-- Compute the number of ordered ports. A loop stays in the list but has just one port. -/
theorem selected_arity (k Δ j : ℕ) :
    Feasible (Selection.tape (k := k) (Δ := Δ) (j := j))
      (fun s ↦ tally (rowSites (selected s)).card) := by
  let x := Selection.tape (k := k) (Δ := Δ) (j := j)
  have bits := selected_bits k Δ j
  have xy : Feasible x (fun s ↦ pack (tally (counters (selected s)).1)
      (tally (counters (selected s)).2)) := by
    refine bits.tail.congr fun s ↦ ?_
    unfold key
    cases selected s <;> rfl
  have one := Feasible.const x (tally 1)
  have pair := (xy.fst.tally_eq xy.snd).select one (.const x (tally 2))
  refine (bits.head.ite pair one).congr fun s ↦ ?_
  unfold key
  cases selected s with
  | inl v =>
    rw [card_rowSites_inl]
    rfl
  | inr p =>
    rw [card_rowSites_inr]
    change (if p.1.1.val = p.1.2.val then tally 1 else tally 2) = _
    simp only [Fin.val_inj, apply_ite tally]

end SpectralSoundness.Access

end
