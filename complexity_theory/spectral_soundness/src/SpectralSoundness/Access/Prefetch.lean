/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Demands
public import SpectralSoundness.Access.Protocol
public import SpectralSoundness.Compute.Fibers

/-!
# Prefetching the original entry words

For each retained position read its arity from the ordered port list and
read its word at that same position. The arity is at most the fixed locality
bound, so a finite dispatch suffices to enumerate its two basis axes.
The syntax and physical order of these queries are independent of the entry
reader. Precision only affects the requested unary field, not the basis.

The numbered occurrence prefix is scanned twice, once per guard. It is
never extended to the number of uncompressed input terms.

* `request_parts` separates the counters from the unpadded description.
* `prefetch` prepares literal requests at the two fixed guard shifts.
-/

public section

namespace SpectralSoundness.Access

open Generator Compute Input Reduction

variable {I : Type} {x w : I → Bits} {p n : I → ℕ} {k Δ j : ℕ}

-- All basis pairs fit a fixed unrolling once the arity has been selected.
private theorem fixed_row (a : ℕ) (hp : Feasible x (fun i ↦ tally (p i))) (hw : Feasible x w) :
    Feasible x (fun i ↦ series LiteralQuery.encode (rowQueries (p i) a (w i))) := by
  let query := fun i (b : (Fin a → Fin 2) × (Fin a → Fin 2)) ↦
    LiteralQuery.mk a (w i) b.1 b.2 (p i)
  have read (b : (Fin a → Fin 2) × (Fin a → Fin 2)) :
      Feasible x (fun i ↦ (query i b).encode) :=
    Feasible.query (q := fun i ↦ query i b) (.const x (tally a))
      (.const x (LiteralQuery.basis b.1)) (.const x (LiteralQuery.basis b.2)) hp hw
  refine (Feasible.unroll (Postfix.cells a 2) (fun i b ↦ frame (query i b).encode)
    (fun b _ ↦ (read b).framed)).congr ?_
  intro i
  simp only [series, rowQueries, List.flatMap_map, query]

private theorem bounded_row (bound : ∀ i, n i ≤ k)
    (ha : Feasible x (fun i ↦ tally (n i))) (hp : Feasible x (fun i ↦ tally (p i)))
    (hw : Feasible x w) :
    Feasible x (fun i ↦ series LiteralQuery.encode (rowQueries (p i) (n i) (w i))) := by
  refine ha.binary.bounded_nat k bound ?_
  intro a _
  let sub := fun i : {i // n i = a} ↦ i.val
  refine (fixed_row a (hp.reindex sub) (hw.reindex sub)).congr ?_
  intro i
  dsimp only [sub]
  rw [i.property]

-- Each table counter points to the same retained position in the two encoded arrays.
private theorem fetch (a : I → Active k Δ)
    (ports : Feasible x (fun i ↦ series (series Nat.bits) (a i).ports))
    (words : Feasible x (fun i ↦ Compute.words (a i).literals))
    (prec : Feasible x (fun i ↦ tally (p i))) :
    Feasible x (fun i ↦ series LiteralQuery.encode ((a i).fetch (p i))) := by
  let J := (i : I) × Fin (a i).rows.length
  let dom := fun v : J ↦ pack (x v.1) (tally v.2.val)
  let pos := fun v : J ↦ (a v.1).rows.get v.2
  let ar := fun v : J ↦ ((a v.1).canonical.arity (pos v)).val
  let word := fun v : J ↦ (a v.1).canonical.word (pos v)
  have count : Feasible x (fun i ↦ tally (a i).rows.length) :=
    ports.count_list.congr fun _ ↦ by simp [Active.ports]
  have first := Feasible.id dom
  have indexed := first.fst.trans (ports.reindex (fun v : J ↦ v.1))
  have raw := first.fst.trans (words.reindex (fun v : J ↦ v.1))
  have len : Feasible dom (fun v ↦ tally (ar v)) := by
    have cap (v : J) : v.2.val < (a v.1).ports.length := by simp [Active.ports]
    refine (indexed.get_list first.snd cap).count_list.congr ?_
    intro v
    simp [ar, pos, Active.ports, List.get_eq_getElem]
  have W : Feasible dom word := by
    have cap (v : J) : v.2.val < (a v.1).literals.length := by
      simp [Active.literals]
    refine (raw.get_list first.snd cap).congr ?_
    intro v
    simp [word, pos, Active.literals, List.get_eq_getElem]
  have ht := first.fst.trans (prec.reindex (fun v : J ↦ v.1))
  have one := bounded_row (k := k) (fun v : J ↦ Nat.le_of_lt_succ
    ((a v.1).canonical.arity (pos v)).isLt) len ht W
  let row := fun i r ↦ series LiteralQuery.encode
    (rowQueries (p i) ((a i).canonical.arity r).val ((a i).canonical.word r))
  refine (count.concatenate (f := fun i j ↦ row i ((a i).rows.get j)) one).congr ?_
  intro i
  change (List.ofFn (row i ∘ (a i).rows.get)).flatten = _
  rw [← List.map_ofFn, List.ofFn_get, ← List.flatMap_def]
  simp only [row, Active.fetch, series, List.flatMap_assoc]

/-- From a compact query recover both its raw table bytes and requested precision. -/
theorem request_parts {t : I → InputTables}
    (h : Feasible x (fun i ↦ request (p i) (n i) (t i))) :
    Feasible x (fun i ↦ tally (n i)) ∧ Feasible x (fun i ↦ tally (p i)) ∧
      Feasible x (fun i ↦ (t i).encode) := by
  have head := h.congr (z := fun i ↦ LiteralQuery.unary (n i) ++
    (LiteralQuery.unary (p i) ++ (t i).encode)) fun _ ↦ List.append_assoc ..
  exact ⟨head.count_prefix, head.after_count.count_prefix, head.after_count.after_count⟩

/-- A common query printer for all active instances and all original languages. -/
theorem prefetch (j : ℕ)
    (hp : Feasible (Active.tape (k := k) (Δ := Δ)) (fun a ↦ series (series Nat.bits) a.ports))
    (hw : Feasible (Active.tape (k := k) (Δ := Δ)) (fun a ↦ words a.literals)) :
    Feasible (Selection.tape (k := k) (Δ := Δ) (j := j)) (fun s ↦ queries s.demands) := by
  let x := Selection.tape (k := k) (Δ := Δ) (j := j)
  let a := fun s : Selection k Δ j ↦ s.active
  have parts := request_parts (t := fun s ↦ inputTables (a s).input)
    (p := fun s ↦ s.precision) (n := fun s ↦ s.index.val) (Feasible.id x)
  have ports := parts.2.2.trans (hp.reindex a)
  have data := parts.2.2.trans (hw.reindex a)
  have one (g : ℕ) := fetch a ports data (parts.2.1.tally_add (.const x (tally g)))
  have two := (one (packetGuard k Δ j)).append (one (packetReflectionGuard k Δ j))
  have both : Feasible x (fun s ↦ words (s.demands.map LiteralQuery.encode)) := by
    refine two.congr ?_
    intro s
    simp only [words, series, List.flatMap_map, Selection.demands, Active.requests,
      List.flatMap_append, id_eq, a]
  exact both.print_batch.congr fun _ ↦ (queries_eq _).symm

end SpectralSoundness.Access

end
