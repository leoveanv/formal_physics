/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Active

/-!
# Greedy colors from the retained port table

* `retained_colors` implements the color pass for active numerical access.
  Each step filters the fixed palette by testing earlier port lists and the
  corresponding prefix colors. The first surviving color is the specified one
  because the retained order is strict and a scalar cannot witness an overlap.

Only the retained row count controls the loop. Its state is a framed prefix
of bounded unary colors, one per occurrence even when the port lists repeat.
-/

public section

namespace SpectralSoundness.Access

open Compute Generator Input Reduction

variable {k Δ : ℕ}

-- Only an earlier row of this color with a common port emits a marker.
private def conflict (now prev : List ℕ) (old c : ℕ) : Bits :=
  if old = c then
    if now.any (fun p ↦ decide (p ∈ prev)) then [true] else []
  else []

section

variable {Γ : LocalLiteralLanguage} {n : ℕ} (H : InputHamiltonianSpec Γ k Δ n)

private def addresses (i : Fin H.M) : List ℕ :=
  List.ofFn fun p ↦ (walkPlace H i p).val

-- Equality of natural addresses reflects equality of the original wires.
private theorem overlap_iff (i j : Fin H.M) :
    (addresses H i).any (fun p ↦ decide (p ∈ addresses H j)) = true ↔
      ¬ Disjoint (termWires H i) (termWires H j) := by
  rw [← disjoint_squareSupport_iff H, ← Finset.disjoint_map (squareIndex H).toEmbedding]
  change _ ↔ ¬ Disjoint (walkSupport H i) (walkSupport H j)
  rw [Finset.not_disjoint_iff]
  simp only [addresses, List.any_eq_true, decide_eq_true_eq, List.mem_ofFn,
    walkSupport_eq_map, Finset.mem_map, Finset.mem_univ, true_and, exists_exists_eq_and,
    Fin.val_inj]

private theorem conflict_iff (i j : Fin H.M) (c : Fin (Δ + 1)) :
    conflict (addresses H i) (addresses H j) (rowColor H j).val c.val ≠ [] ↔
      ¬ Disjoint (termWires H i) (termWires H j) ∧ rowColor H j = c := by
  rw [← overlap_iff H i j]
  simp [conflict, Fin.val_inj, and_comm]

-- A shared wire supplies a port in the earlier row; no scalar is ever needed.
private theorem retained_of_overlap {i j : Fin H.M}
    (h : ¬ Disjoint (termWires H i) (termWires H j)) :
    j ∈ nonemptyIndices H := by
  obtain ⟨_, _, hm⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨p, _, _⟩ := Finset.mem_map.mp hm
  exact (mem_nonemptyIndices H j).mpr (Nat.zero_lt_of_lt p.isLt)

end

-- Job indices describe the visited configurations, not additional input bits.
private abbrev ColorStep (k Δ : ℕ) := (a : Active k Δ) × Fin a.rows.length

private def markers (v : ColorStep k Δ) (c : Fin (Δ + 1)) (j : Fin v.2.val) : Bits :=
  let H := v.1.canonical
  let prev := v.1.rows.get (j.castLE v.2.isLt.le)
  conflict (addresses H (v.1.rows.get v.2)) (addresses H prev) (rowColor H prev).val c.val

private def palette (v : ColorStep k Δ) : Finset (Fin (Δ + 1)) :=
  availableColors v.1.canonical (v.1.rows.get v.2) (rowColor v.1.canonical)

-- A marker is present exactly for a forbidden color in the full occurrence order.
private theorem markers_empty_iff (v : ColorStep k Δ) (c : Fin (Δ + 1)) :
    (List.ofFn (markers v c)).flatten.isEmpty = true ↔ c ∈ palette v := by
  have mono : StrictMono v.1.rows.get := by
    apply List.SortedLT.strictMono_get
    exact List.sortedLT_iff_pairwise.mpr ((List.sortedLT_finRange _).pairwise.filter _)
  rw [List.isEmpty_iff, List.flatten_eq_nil_iff]
  simp only [palette, availableColors, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_image, earlierOverlaps, Finset.mem_filter]
  constructor
  · rintro empty ⟨j, ⟨lt, meet⟩, eq⟩
    obtain ⟨r, rfl⟩ := List.mem_iff_get.mp (retained_of_overlap v.1.canonical meet)
    let p : Fin v.2.val := ⟨r.val, mono.lt_iff_lt.mp lt⟩
    exact (conflict_iff _ _ _ _).mpr ⟨meet, eq⟩
      (empty _ (List.mem_ofFn.mpr ⟨p, rfl⟩))
  · intro free xs hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    by_contra hit
    obtain ⟨meet, eq⟩ := (conflict_iff _ _ _ _).mp hit
    exact free ⟨_, ⟨mono j.isLt, meet⟩, eq⟩

section

variable {I : Type} {x : I → Bits}

-- Search only the two actual lists, comparing canonical binary addresses.
private theorem feasible_conflict {now prev : I → List ℕ} {old c : I → ℕ}
    (hn : Feasible x (fun i ↦ series Nat.bits (now i)))
    (hp : Feasible x (fun i ↦ series Nat.bits (prev i)))
    (ho : Feasible x (fun i ↦ tally (old i))) (hc : Feasible x (fun i ↦ tally (c i))) :
    Feasible x (fun i ↦ conflict (now i) (prev i) (old i) (c i)) := by
  let dom := fun v : (i : I) × {p // p ∈ now i} ↦ pack (x v.1) v.2.val.bits
  have arg := Feasible.id dom
  have other := arg.fst.trans (hp.reindex fun v : (i : I) × {p // p ∈ now i} ↦ v.1)
  have meet := hn.any_list (f := fun i p ↦ decide (p ∈ prev i)) (other.present arg.snd)
  exact (ho.tally_eq hc).select (meet.ite (Feasible.const x [true]) (Feasible.nil x))
    (Feasible.nil x)

-- The machine addresses rows by retained ordinal, not by their original index.
private theorem read_ports {a : I → Active k Δ} (r : (i : I) → Fin (a i).rows.length)
    (table : Feasible x (fun i ↦ series (series Nat.bits) (a i).ports))
    (index : Feasible x (fun i ↦ tally (r i).val)) :
    Feasible x (fun i ↦ series Nat.bits (addresses (a i).canonical ((a i).rows.get (r i)))) := by
  have lt (i : I) : (r i).val < (a i).ports.length := by
    rw [Active.ports, List.length_map]
    exact (r i).isLt
  refine (table.get_list index lt).congr fun i ↦ ?_
  simp only [Active.ports, List.getElem_map, List.get_eq_getElem, addresses]

-- The previous colors form a prefix long enough for every predecessor lookup.
private theorem read_color {v : I → ColorStep k Δ} (j : (i : I) → Fin (v i).2.val)
    (cache : Feasible x (fun i ↦ series tally ((v i).1.colors.take (v i).2.val)))
    (index : Feasible x (fun i ↦ tally (j i).val)) :
    Feasible x (fun i ↦ tally (rowColor (v i).1.canonical
      ((v i).1.rows.get ((j i).castLE (v i).2.isLt.le))).val) := by
  have lt (i : I) : (j i).val < ((v i).1.colors.take (v i).2.val).length := by
    rw [List.length_take, Active.colors, List.length_map]
    exact lt_min (j i).isLt ((j i).isLt.trans (v i).2.isLt)
  refine (cache.get_list index lt).congr fun i ↦ ?_
  simp only [List.getElem_take, Active.colors, List.getElem_map, List.get_eq_getElem,
    Fin.val_castLE]

private def stepBits (v : ColorStep k Δ) : Bits :=
  pack (series (series Nat.bits) v.1.ports)
    (pack (tally v.2.val) (series tally (v.1.colors.take v.2.val)))

-- Use the elapsed tally to concatenate exactly one test result per predecessor.
private theorem available (v : I → ColorStep k Δ) (c : I → Fin (Δ + 1))
    (h : Feasible x (fun i ↦ stepBits (v i))) (hc : Feasible x (fun i ↦ tally (c i).val)) :
    Feasible x (fun i ↦ [decide (c i ∈ palette (v i))]) := by
  let Call := (i : I) × Fin (v i).2.val
  have arg := Feasible.id (fun z : Call ↦ pack (x z.1) (tally z.2.val))
  have data := arg.fst.trans (h.reindex fun z : Call ↦ z.1)
  have color := arg.fst.trans (hc.reindex fun z : Call ↦ z.1)
  have now := read_ports (a := fun z : Call ↦ (v z.1).1)
    (fun z ↦ (v z.1).2) data.fst data.snd.fst
  have prev := read_ports (a := fun z : Call ↦ (v z.1).1)
    (fun z ↦ z.2.castLE (v z.1).2.isLt.le) data.fst arg.snd
  have old := read_color (v := fun z : Call ↦ v z.1) (fun z ↦ z.2) data.snd.snd arg.snd
  have scan := h.snd.fst.concatenate (f := fun i j ↦ markers (v i) (c i) j)
    (feasible_conflict now prev old color)
  refine scan.is_empty.congr fun i ↦ ?_
  apply congrArg (fun b ↦ [b])
  exact Bool.eq_iff_iff.mpr (by rw [markers_empty_iff, decide_eq_true_eq])

end

private def permitted (v : ColorStep k Δ) : List (Fin (Δ + 1)) :=
  (List.finRange (Δ + 1)).filter fun c ↦ decide (c ∈ palette v)

private theorem mem_permitted (v : ColorStep k Δ) (c : Fin (Δ + 1)) :
    c ∈ permitted v ↔ c ∈ palette v := by
  simp only [permitted, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

-- Filtering the ordered palette leaves the specified least color at position zero.
private theorem choose_color :
    Feasible (@stepBits k Δ) (fun v ↦ tally (rowColor v.1.canonical (v.1.rows.get v.2)).val) := by
  let code := fun c : Fin (Δ + 1) ↦ tally c.val
  let all := List.finRange (Δ + 1)
  have table : Feasible (@stepBits k Δ) (fun v ↦ series code (permitted v)) := by
    refine (Feasible.const _ (series code all)).filter_list
      (f := fun v c ↦ decide (c ∈ palette v)) ?_
    let args := fun q : (_ : ColorStep k Δ) × {c // c ∈ all} ↦
      pack (stepBits q.1) (code q.2.val)
    exact available (x := args) (k := k) (Δ := Δ) (fun q ↦ q.1) (fun q ↦ q.2.val)
      (Feasible.id args).fst (Feasible.id args).snd
  have kept (v : ColorStep k Δ) : rowColor v.1.canonical (v.1.rows.get v.2) ∈ permitted v :=
    (mem_permitted v _).mpr (rowColor_isLeast _ _).1
  have pos (v : ColorStep k Δ) := List.length_pos_of_mem (kept v)
  refine (table.get_list (Feasible.const _ (tally 0)) pos).congr fun v ↦ ?_
  apply congrArg code
  apply le_antisymm
  · have sorted : (permitted v).SortedLT :=
      List.sortedLT_iff_pairwise.mpr ((List.sortedLT_finRange _).pairwise.filter _)
    obtain ⟨j, hj, hjc⟩ := List.mem_iff_getElem.mp (kept v)
    exact (sorted.getElem_le_getElem_iff.mpr (Nat.zero_le j)).trans_eq hjc
  · exact (rowColor_isLeast _ _).2 ((mem_permitted v _).mp (List.getElem_mem (pos v)))

-- The state consists of the colors already emitted, in occurrence order.
private theorem extend_colors :
    Feasible (@stepBits k Δ) (fun v ↦ series tally (v.1.colors.take (v.2.val + 1))) := by
  have prior := (Feasible.id (@stepBits k Δ)).snd.snd
  refine (prior.append choose_color.framed).congr fun v ↦ ?_
  have lt : v.2.val < v.1.colors.length := by
    rw [Active.colors, List.length_map]
    exact v.2.isLt
  rw [List.take_succ_eq_append_getElem lt, series_append]
  simp only [Active.colors, List.getElem_map, List.get_eq_getElem, series, List.flatMap_singleton]

/-- Compute the canonical colors using just the ordered retained ports. Neither
the ambient wire bound nor the count of omitted scalars is a loop bound. -/
theorem retained_colors
    (hp : Feasible (Active.tape (k := k) (Δ := Δ)) (fun a ↦ series (series Nat.bits) a.ports)) :
    Feasible (Active.tape (k := k) (Δ := Δ)) (fun a ↦ series tally a.colors) := by
  let src := fun a : Active k Δ ↦ series (series Nat.bits) a.ports
  let total := fun a : Active k Δ ↦ a.rows.length
  let cfg := fun (a : Active k Δ) (t : ℕ) ↦ series tally (a.colors.take t)
  have ht : Feasible src (fun a ↦ tally (total a)) := by
    refine (Feasible.id src).count_list.congr fun a ↦ ?_
    rw [Active.ports, List.length_map]
  refine hp.trans ((Feasible.repeat_with cfg ht (Feasible.nil src) ?_ extend_colors).congr ?_)
  · -- Every visited prefix fits in the row count times a fixed frame cost.
    refine Small.series (xs := fun v : Visit total ↦ v.1.colors.take v.2.val)
      (enc := fun _ ↦ tally) ?_ ?_
    · refine (ht.tally_bound.reindex fun v : Visit total ↦ v.1).of_le fun v ↦ ?_
      exact (List.length_take_le _ _).trans v.2.is_le
    · refine (Small.const _ Δ).of_le fun z ↦ ?_
      obtain ⟨i, _, eq⟩ := List.mem_map.mp (List.mem_of_mem_take z.2.property)
      rw [tally_length, ← eq]
      exact Nat.le_of_lt_succ (rowColor _ i).isLt
  · intro a
    simp only [cfg, total, Active.colors, ← List.map_take, List.take_length]

end SpectralSoundness.Access

end
