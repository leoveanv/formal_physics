/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Print
import SpectralSoundness.Compute.Query

/-!
# Printing a padded history from a physical plan

The four summands in the occurrence order give three counted loops and one final row.
Each loop receives only the plan bits and a position tally. The propagation loop reads
the padded gate stream, so the first D + K rows of this family have no work operands.
Neighbor tests determine both the literal and the presence of the corresponding ports.

* `tape_feasible` prints the exact input stream for the Hamiltonian compiler, including
  both gamma header fields. Printing requires no incidence bound on the physical plan.
-/

public section

namespace SpectralSoundness.Verifier.Plan

open History Compute Generator Complexity

-- The three sum equivalences give concatenation even when a family is empty.
private theorem ordered {T L : ℕ} (f : Occurrence T L → Bits) :
    (List.ofFn fun i ↦ f (Timeline.order T L i)).flatten =
      (List.ofFn fun j ↦ f (.inl j)).flatten ++
      ((List.ofFn fun j ↦ f (.inr (.inl j))).flatten ++
      ((List.ofFn fun i ↦ f (.inr (.inr (.inl i)))).flatten ++
      f (.inr (.inr (.inr ()))))) := by
  have left {m n : ℕ} (i : Fin m) :
      finSumFinEquiv.symm (i.castLE (Nat.le_add_right m n)) = Sum.inl i :=
    finSumFinEquiv_symm_apply_castAdd i
  unfold Timeline.order Timeline.count
  simp only [List.ofFn_add, List.flatten_append,
    Equiv.trans_apply, Equiv.sumCongr_apply, left, finSumFinEquiv_symm_apply_natAdd,
    Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
  rw [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]

variable {I : Type} {x : I → Bits}

-- One occurrence, using the same port order and catalog name as the layout.
private def row {D T L : ℕ} (C : Timeline D T L) (r : Occurrence T L) : Bits :=
  (Row.mk (C.ports r) (C.label r).literal).encode

-- The address count and the length of the terminated literal are distinct gamma fields.
private theorem emit_row {D T L : I → ℕ} {C : (i : I) → Timeline (D i) (T i) (L i)}
    {r : (i : I) → Occurrence (T i) (L i)}
    (ports : Feasible x (fun i ↦ series tally ((C i).ports (r i))))
    (tag : Feasible x (fun i ↦ tally ((C i).label (r i)).index)) :
    Feasible x (fun i ↦ row (C i) (r i)) := by
  have addresses := ports.flat_map_list (f := fun _ ↦ gammaEncode)
    (Feasible.id _).snd.binary.gamma
  have wires := ports.count_list.binary.gamma.append addresses
  have word := tag.terminate
  exact (wires.append word.length.binary.gamma).append word

-- Only the two fixed responses are hardwired, never the truth value at a position.
private theorem flag_tally {p : I → Prop} [DecidablePred p]
    (test : Feasible x (fun i ↦ [decide (p i)])) (f : Bool → ℕ) :
    Feasible x (fun i ↦ tally (f (decide (p i)))) := by
  refine (test.select (Feasible.const x (tally (f true)))
    (Feasible.const x (tally (f false)))).congr fun i ↦ ?_
  by_cases h : p i <;> simp only [h, decide_true, decide_false, ite_true, ite_false]

-- An absent clock neighbor contributes no frame, not even a frame with an empty payload.
private theorem optional_port {p : I → Prop} [DecidablePred p] {j : I → ℕ}
    (test : Feasible x (fun i ↦ [decide (p i)]))
    (port : Feasible x (fun i ↦ tally (j i))) :
    Feasible x (fun i ↦ series tally (if p i then [j i] else [])) := by
  refine (test.select (port.pair (Feasible.nil x)) (Feasible.nil x)).congr fun i ↦ ?_
  split <;> rfl

section Rows

variable {D T L : I → ℕ} (C : (i : I) → Timeline (D i) (T i) (L i))

-- Format acts on consecutive clock wires, in increasing order.
private theorem format_row (j : (i : I) → Fin (T i - 1))
    (d : Feasible x (fun i ↦ tally (D i))) (pos : Feasible x (fun i ↦ tally (j i).val)) :
    Feasible x (fun i ↦ row (C i) (.inl (j i))) := by
  have next := pos.tally_add (Feasible.const x (tally 1))
  exact emit_row ((d.tally_add pos).pair ((d.tally_add next).pair (Feasible.nil x)))
    (Feasible.const x (tally Label.format.index))

-- The same comparisons select the real neighbors and the low two bits of the tag.
private theorem propagation_row (j : (i : I) → Fin (T i))
    (d : Feasible x (fun i ↦ tally (D i))) (t : Feasible x (fun i ↦ tally (T i)))
    (pos : Feasible x (fun i ↦ tally (j i).val))
    (gate : Feasible x (fun i ↦ ((C i).gates (j i)).bits)) :
    Feasible x (fun i ↦ row (C i) (.inr (.inl (j i)))) := by
  have one := Feasible.const x (tally 1)
  have left := (Feasible.const x (tally 0)).tally_lt pos
  have right := (pos.tally_add one).tally_lt t
  refine emit_row ?_ ?_
  · simp only [Timeline.ports, Timeline.edgePorts, series_append]
    have center := (d.tally_add pos).pair (Feasible.nil x)
    have prev := optional_port left (d.tally_add (pos.tally_sub one))
    have next := optional_port right (d.tally_add (pos.tally_add one))
    exact gate.snd.append ((center.append prev).append next)
  · have code := (Feasible.const x (tally 4)).tally_mul gate.fst
    have mask := (Feasible.const x (tally 2)).tally_mul (flag_tally left Bool.toNat)
    exact (code.tally_add mask).tally_add (flag_tally right Bool.toNat)

-- At the first cut only the current clock bit follows the initialized wire.
private theorem initial_row (j : (i : I) → Fin (L i))
    (d : Feasible x (fun i ↦ tally (D i))) (pos : Feasible x (fun i ↦ tally (j i).val))
    (wire : Feasible x (fun i ↦ tally ((C i).init (j i)).val)) :
    Feasible x (fun i ↦ row (C i) (.inr (.inr (.inl (j i))))) := by
  have left := (Feasible.const x (tally 0)).tally_lt pos
  refine emit_row ?_ (flag_tally left (fun b ↦ (Label.initializeAt b).index))
  simp only [Timeline.ports, Timeline.inputPorts, series_append]
  have prev := optional_port left (d.tally_add (pos.tally_sub (Feasible.const x (tally 1))))
  exact ((wire.pair (Feasible.nil x)).append prev).append
    ((d.tally_add pos).pair (Feasible.nil x))

-- The terminal row reads the physical output before the last clock bit.
private theorem final_row
    (d : Feasible x (fun i ↦ tally (D i))) (t : Feasible x (fun i ↦ tally (T i)))
    (out : Feasible x (fun i ↦ tally (C i).output.val)) :
    Feasible x (fun i ↦ row (C i) (.inr (.inr (.inr ())))) := by
  have last := d.tally_add (t.tally_sub (Feasible.const x (tally 1)))
  exact emit_row (out.pair (last.pair (Feasible.nil x)))
    (Feasible.const x (tally Label.terminal.index))

end Rows

variable {d : I → ℕ} (P : (i : I) → Plan (d i)) (K : ℕ)

-- Erase the varying register size without changing any frame boundaries.
private theorem step_words {D : ℕ} (gs : List (Step D)) :
    words (gs.map Step.bits) = stepBits gs := by
  rw [words, series, List.flatMap_map]
  rfl

-- Idle instructions have a fixed code and an empty port list at every work width.
private theorem padded_words :
    Feasible (fun i ↦ (P i).bits)
      (fun i ↦ words (((P i).padded K).map Step.bits)) := by
  have input := Feasible.id (fun i ↦ (P i).bits)
  have size := input.fst.tally_add (Feasible.const _ (tally K))
  have idles := size.tabulate (f := fun _ _ ↦ gateBits Gate.idle.code [])
    (Feasible.const _ _)
  refine (idles.append input.snd.snd.snd).congr fun i ↦ ?_
  rw [List.ofFn_const, padded, List.map_append, List.map_replicate, ← step_words (P i).steps,
    words, words, words, series_append]
  rfl

-- Read the actual padded step, including an idle when the position lies in the prefix.
private theorem gate_at {j : (i : I) → Fin ((P i).time K)}
    (stream : Feasible x (fun i ↦ words (((P i).padded K).map Step.bits)))
    (pos : Feasible x (fun i ↦ tally (j i).val)) :
    Feasible x (fun i ↦ (((P i).timeline K).gates (j i)).bits) := by
  have bound (i : I) : (j i).val < (((P i).padded K).map Step.bits).length := by
    rw [List.length_map]
    exact (j i).isLt
  refine (stream.get_list pos bound).congr fun i ↦ ?_
  rw [List.getElem_map]
  rfl

-- The table of zero wires is indexed by check time, not by work address.
private theorem initial_at {j : (i : I) → Fin (P i).zeros.length}
    (zs : Feasible x (fun i ↦ zeroBits (P i).zeros))
    (pos : Feasible x (fun i ↦ tally (j i).val)) :
    Feasible x (fun i ↦ tally (((P i).timeline K).init (j i)).val) := by
  have bound (i : I) : (j i).val < ((P i).zeros.map Fin.val).length := by
    rw [List.length_map]
    exact (j i).isLt
  refine (zs.get_list pos bound).congr fun i ↦ ?_
  rw [List.getElem_map]
  rfl

-- Each loop keeps the original plan available while traversing its own range.
private theorem body_bits
    (T : Feasible (fun i ↦ (P i).bits) (fun i ↦ tally ((P i).time K)))
    (L : Feasible (fun i ↦ (P i).bits) (fun i ↦ tally (P i).zeros.length)) :
    Feasible (fun i ↦ (P i).bits) (fun i ↦
      (List.ofFn fun j ↦ row ((P i).timeline K)
        (Timeline.order ((P i).time K) (P i).zeros.length j)).flatten) := by
  let request (n : I → ℕ) (v : (i : I) × Fin (n i)) :=
    pack (P v.1).bits (tally v.2.val)
  have input := Feasible.id (fun i ↦ (P i).bits)
  have F := T.tally_sub (Feasible.const _ (tally 1))
  simp only [ordered]
  refine Feasible.append (F.concatenate ?_) (Feasible.append (T.concatenate ?_)
    (Feasible.append (L.concatenate ?_) (final_row _ input.fst T input.snd.snd.fst)))
  · have state := Feasible.id (request fun i ↦ (P i).time K - 1)
    exact format_row _ _ state.fst.fst state.snd
  · have state := Feasible.id (request fun i ↦ (P i).time K)
    have len := state.fst.trans (T.reindex Sigma.fst)
    have stream := state.fst.trans ((padded_words P K).reindex Sigma.fst)
    refine propagation_row _ _ state.fst.fst len state.snd ?_
    exact gate_at (fun v : (i : I) × Fin ((P i).time K) ↦ P v.1) K
      (j := Sigma.snd) stream state.snd
  · have state := Feasible.id (request fun i ↦ (P i).zeros.length)
    refine initial_row _ _ state.fst.fst state.snd ?_
    exact initial_at (fun v : (i : I) × Fin (P i).zeros.length ↦ P v.1) K
      (j := Sigma.snd) state.fst.snd.fst state.snd

/-- A fixed cutoff gives a uniform printer from plan bits to the full gamma-coded history.
The family index supplies no data to the printer. -/
theorem tape_feasible {I : Type} {d : I → ℕ} (P : (i : I) → Plan (d i)) (K : ℕ) :
    Feasible (fun i ↦ (P i).bits) (fun i ↦ (P i).tape K) := by
  have input := Feasible.id (fun i ↦ (P i).bits)
  have T : Feasible (fun i ↦ (P i).bits) (fun i ↦ tally ((P i).time K)) :=
    (padded_words P K).count_list.congr fun i ↦ by simp only [List.length_map, time]
  have L : Feasible (fun i ↦ (P i).bits) (fun i ↦ tally (P i).zeros.length) :=
    input.snd.fst.count_list.congr fun i ↦ by rw [List.length_map]
  have one := Feasible.const (fun i ↦ (P i).bits) (tally 1)
  have size := (Feasible.const _ (tally 8)).tally_mul (T.tally_add one)
  have count := (T.tally_sub one).tally_add (T.tally_add (L.tally_add one))
  have header := size.binary.gamma.append count.binary.gamma
  refine (header.append (body_bits P K T L)).congr fun i ↦ ?_
  simp only [tape, inputBits, List.length_ofFn, List.flatMap_def, List.map_ofFn]
  rfl

end SpectralSoundness.Verifier.Plan

end
