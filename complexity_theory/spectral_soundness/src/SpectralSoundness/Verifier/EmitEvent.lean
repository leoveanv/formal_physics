/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Print

/-!
# Computing one physical routing instruction

* `emit_bits` implements a single transition for the routing scan. The event tag selects
  a gate placement or a move. Only the logical width, event and old routing bits are read.
* Placement looks up the gate ports in order. A move reads both physical locations, then
  rebuilds the permutation by transposing the two lookup indices. Counting the old frames
  supplies the full table size, including retired positions, without a separate spare count.
-/

public section

namespace SpectralSoundness.Verifier.Routing

open Compute History

variable {I : Type} {x : I → Bits} {m d n : I → ℕ}

-- The finite index justifies the read; the program gets only its unary address.
private theorem read_entry {f : (i : I) → Fin (m i) → ℕ}
    (table : Feasible x (fun i ↦ series tally (List.ofFn (f i))))
    (j : (i : I) → Fin (m i)) (addr : Feasible x (fun i ↦ tally (j i).val)) :
    Feasible x (fun i ↦ tally (f i (j i))) := by
  refine (table.get_list addr ?_).congr ?_
  · intro i
    rw [List.length_ofFn]
    exact (j i).isLt
  · intro i
    rw [List.getElem_ofFn]

-- A gate's port list and the permutation table both keep their original length.
private theorem retabulate {f : (i : I) → Fin (m i) → ℕ}
    (table : Feasible x (fun i ↦ series tally (List.ofFn (f i))))
    (g : (i : I) → Fin (m i) → ℕ)
    (step : Feasible (fun v : (i : I) × Fin (m i) ↦ pack (x v.1) (tally v.2.val))
      (fun v ↦ tally (g v.1 v.2))) :
    Feasible x (fun i ↦ series tally (List.ofFn (g i))) := by
  have count : Feasible x (fun i ↦ tally (m i)) :=
    table.count_list.congr fun i ↦ by rw [List.length_ofFn]
  refine (count.tabulate (f := fun i j ↦ tally (g i j)) step).congr fun i ↦ ?_
  rw [List.ofFn_comp' (g i) tally, words, series, List.flatMap_map]
  rfl

-- The gate code and state pass through untouched, including on an idle gate.
private theorem apply_bits (r : (i : I) → Routing (d i) (n i)) (g : (i : I) → Step (d i))
    (gate : Feasible x (fun i ↦ (g i).bits)) (state : Feasible x (fun i ↦ (r i).bits)) :
    Feasible x (fun i ↦ item ((g i).place (r i).live) (r i)) := by
  refine (gate.fst.pair ?_).pair state
  refine retabulate gate.snd (fun i j ↦ ((r i).live ((g i).ports j)).val) ?_
  have args := Feasible.id fun v : (i : I) × Fin (g i).gate.arity ↦
    pack (x v.1) (tally v.2.val)
  have port := read_entry (args.fst.trans (gate.snd.reindex Sigma.fst)) Sigma.snd args.snd
  exact read_entry (args.fst.trans (state.snd.reindex Sigma.fst))
    (fun v ↦ Fin.castAdd (n v.1) ((g v.1).ports v.2)) port

-- A transposition in virtual coordinates takes two comparisons of unary addresses.
private theorem swap_index (a b k : (i : I) → Fin (m i))
    (left : Feasible x (fun i ↦ tally (a i).val))
    (right : Feasible x (fun i ↦ tally (b i).val))
    (idx : Feasible x (fun i ↦ tally (k i).val)) :
    Feasible x (fun i ↦ tally (Equiv.swap (a i) (b i) (k i)).val) := by
  refine ((idx.tally_eq left).select right ((idx.tally_eq right).select left idx)).congr
    fun i ↦ ?_
  simp only [Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> rfl

-- Emit the two pre-move values and read the new table through the swapped indices.
private theorem move_bits (r : (i : I) → Routing (d i) (n i)) (w : (i : I) → Fin (d i))
    (j : (i : I) → Fin (n i)) (used : ∀ i, (j i).val = (r i).used)
    (width : Feasible x (fun i ↦ tally (d i))) (wire : Feasible x (fun i ↦ tally (w i).val))
    (state : Feasible x (fun i ↦ (r i).bits)) :
    Feasible x (fun i ↦ item ((r i).exchange (w i) (j i)) ((r i).advance (w i) (j i))) := by
  let a i := Fin.castAdd (n i) (w i)
  let b i := Fin.natAdd (d i) (j i)
  have spare : Feasible x (fun i ↦ tally (b i).val) :=
    (width.tally_add state.fst).congr fun i ↦ by simp only [b, Fin.val_natAdd, used]
  have first := read_entry state.snd a wire
  have second := read_entry state.snd b spare
  have ports := first.pair (second.pair (Feasible.nil x))
  have gate := (Feasible.const x (tally Gate.swap.code)).pair ports
  have next : Feasible x (fun i ↦ tally ((r i).used + 1)) :=
    (state.fst.cons true).congr fun i ↦ (tally_succ _).symm
  refine gate.pair (next.pair ?_)
  refine retabulate state.snd (fun i k ↦ ((r i).perm (Equiv.swap (a i) (b i) k)).val) ?_
  have args := Feasible.id fun v : (i : I) × Fin (d i + n i) ↦ pack (x v.1) (tally v.2.val)
  have index := swap_index (fun v ↦ a v.1) (fun v ↦ b v.1) Sigma.snd
    (args.fst.trans (wire.reindex Sigma.fst)) (args.fst.trans (spare.reindex Sigma.fst)) args.snd
  exact read_entry (args.fst.trans (state.snd.reindex Sigma.fst))
    (fun v ↦ Equiv.swap (a v.1) (b v.1) v.2) index

-- Invert the actual transition on each tag fiber, retaining the spare counter equality.
private theorem move_view (i : Record) (tag : i.event.bits.headD false = true) :
    ∃ (w : Fin i.d) (j : Fin i.n), j.val = i.before.used ∧ i.event.bits.tail = tally w.val ∧
      item i.step i.after = item (i.before.exchange w j) (i.before.advance w j) := by
  rcases i with ⟨d, n, r, e, s, t, run⟩
  cases run with
  | apply => cases tag
  | move w j h => exact ⟨w, j, h, rfl, rfl⟩

private theorem apply_view (i : Record) (tag : i.event.bits.headD false = false) :
    ∃ g : Step i.d, i.event.bits.tail = g.bits ∧
      item i.step i.after = item (g.place i.before.live) i.before := by
  rcases i with ⟨d, n, r, e, s, t, run⟩
  cases run with
  | apply g => exact ⟨g, rfl, rfl⟩
  | move => cases tag

/-- The request alone suffices to print the physical instruction and entire successor state
of any valid transition, without assuming the unused positions are fixed. -/
theorem emit_bits :
    Feasible (fun i : Record ↦ request i.before i.event)
      (fun i ↦ item i.step i.after) := by
  have src := Feasible.id fun i : Record ↦ request i.before i.event
  refine src.snd.fst.head.branch ?_ ?_
  · let J := {i : Record // i.event.bits.headD false = true}
    choose w j used payload out using fun i : J ↦ move_view i.val i.property
    have read := src.reindex (fun i : J ↦ i.val)
    have emit := move_bits (fun i : J ↦ i.val.before) w j used read.fst
      (read.snd.fst.tail.congr payload) read.snd.snd
    exact emit.congr fun i ↦ (out i).symm
  · let J := {i : Record // i.event.bits.headD false = false}
    choose g payload out using fun i : J ↦ apply_view i.val i.property
    have read := src.reindex (fun i : J ↦ i.val)
    have emit := apply_bits (fun i : J ↦ i.val.before) g
      (read.snd.fst.tail.congr payload) read.snd.snd
    exact emit.congr fun i ↦ (out i).symm

end SpectralSoundness.Verifier.Routing

end
