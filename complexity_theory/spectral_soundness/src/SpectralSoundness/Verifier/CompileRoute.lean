/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Print

/-!
# Compiling the fresh-target routing pass

* `trace_path` exposes the intermediate states of a relational trace for the proof.
  The program reads only the logical plan and computes the event list.
* `simulate` takes one step per event, retaining the physical prefix and permutation.
  For width W and j elapsed events, the prefix takes at most 33 j (W + 1) bits
  and the state at most 2 (W + 1)² bits. The computed tallies for width and time
  therefore bound every visit in terms of the original plan length.
* `route_bits_of_steps` looks up the final output and appends the fresh targets
  to the initialized wires, yielding the complete physical plan for history printing.
-/

public section

namespace SpectralSoundness.Verifier.Routing

open Compute History

variable {d n : ℕ}

-- The spare used by a move is a valid index in the allocated block.
private theorem used_after {r q : Routing d n} {e : Event d} {g : Step (d + n)}
    (h : Emit r e g q) (cap : r.used ≤ n) : q.used ≤ n := by
  cases h with
  | apply => exact cap
  | move _ i eq =>
    change _ + 1 ≤ n
    rw [← eq]
    exact i.isLt

-- Index the trace by elapsed events. The path is proof data, never a program input.
private theorem trace_path {r t : Routing d n} {es : List (Event d)}
    {gs : List (Step (d + n))} (h : Trace r es gs t) (cap : r.used ≤ n) :
    ∃ s : ℕ → Routing d n, s 0 = r ∧ s es.length = t ∧ (∀ k, (s k).used ≤ n) ∧
      ∀ k (hk : k < es.length),
        Emit (s k) es[k] (gs[k]'(h.length_eq.symm ▸ hk)) (s (k + 1)) := by
  induction h with
  | nil r => exact ⟨fun _ ↦ r, rfl, rfl, fun _ ↦ cap, fun k hk ↦ by cases hk⟩
  | @cons r q t e g es gs a _ ih =>
    obtain ⟨s, first, last, bound, next⟩ := ih (used_after a cap)
    refine ⟨fun k ↦ Nat.casesOn k r s, rfl, last, ?_, ?_⟩
    · rintro (_ | k)
      · exact cap
      · exact bound k
    · rintro (_ | k) hk
      · change Emit r e g (s 0)
        rw [first]
        exact a
      · exact next k (Nat.lt_of_succ_lt_succ hk)

-- Count one delimiter per occurrence, even for an empty payload.
private theorem series_limit {A : Type} (f : A → Bits) (xs : List A) (b : ℕ)
    (bound : ∀ a ∈ xs, (f a).length ≤ b) :
    (series f xs).length ≤ xs.length * (2 * b + 1) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have head := bound a List.mem_cons_self
    have tail := ih fun z hz ↦ bound z (List.mem_cons_of_mem _ hz)
    rw [series_cons, pack_length, List.length_cons, Nat.succ_mul xs.length]
    omega

-- Both a gate's ports and the complete permutation are tables of physical addresses.
private theorem address_limit {m : ℕ} (f : Fin m → Fin d) :
    (series tally (List.ofFn fun i ↦ (f i).val)).length ≤ m * (2 * d + 1) := by
  apply (series_limit _ _ d ?_).trans
  · rw [List.length_ofFn]
  · intro j hj
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    rw [tally_length]
    exact (f i).isLt.le

private theorem instruction_limit (g : Step d) : g.bits.length ≤ 16 * (d + 1) := by
  have code : g.gate.code ≤ 6 := by cases g.gate <;> decide
  have ports := (address_limit g.ports).trans (Nat.mul_le_mul_right _ g.gate.arity_bound)
  rw [Step.bits, gateBits, Timeline.workPorts, pack_length, tally_length]
  omega

private theorem prefix_limit (gs : List (Step d)) {k t : ℕ} (le : k ≤ t) :
    (stepBits (gs.take k)).length ≤ t * (33 * (d + 1) ^ 1) := by
  refine (series_limit Step.bits _ (16 * (d + 1)) (fun g _ ↦ instruction_limit g)).trans ?_
  exact Nat.mul_le_mul ((List.length_take_le _ _).trans le) (by rw [pow_one]; omega)

private theorem state_limit (r : Routing d n) (cap : r.used ≤ n) :
    r.bits.length ≤ 2 * (d + n + 1) ^ 2 := by
  have tab := address_limit r.perm
  rw [bits, pack_length, tally_length]
  calc
    _ ≤ 2 * (d + n) + 1 + (d + n) * (2 * (d + n) + 1) := by omega
    _ ≤ 2 * (d + n + 1) ^ 2 := by
      rw [Nat.add_comm, ← Nat.succ_mul, pow_two, Nat.mul_left_comm 2]
      exact Nat.mul_le_mul_left _ (by omega)

section Simulation

variable {I : Type} {x : I → Bits} {d n k : I → ℕ}
    {es : (i : I) → List (Event (d i))} {gs : (i : I) → List (Step (d i + n i))}

-- The element type depends on the register, but the framed bit strings do not.
private theorem event_words (h : Feasible x (fun i ↦ series Event.bits (es i))) :
    Feasible x (fun i ↦ series id ((es i).map Event.bits)) := by
  refine h.congr fun i ↦ ?_
  rw [series, series, List.flatMap_map]
  rfl

private theorem event_count (h : Feasible x (fun i ↦ series Event.bits (es i))) :
    Feasible x (fun i ↦ tally (es i).length) := by
  refine (event_words h).count_list.congr fun i ↦ ?_
  rw [List.length_map]

private theorem event_at (h : Feasible x (fun i ↦ series Event.bits (es i)))
    (index : Feasible x (fun i ↦ tally (k i))) (lt : ∀ i, k i < (es i).length) :
    Feasible x (fun i ↦ ((es i)[k i]'(lt i)).bits) := by
  refine ((event_words h).get_list index ?_).congr ?_
  · intro i
    rw [List.length_map]
    exact lt i
  · intro i
    rw [List.getElem_map]
    rfl

variable (emit : Feasible (fun i : Record ↦ request i.before i.event)
    (fun i ↦ item i.step i.after))

-- The visit index selects only the event. The permutation and counter come from
-- the preceding visit, and the new instruction joins the end of the printed prefix.
include emit in
private theorem append_step {r q : (i : I) → Routing (d i) (n i)}
    (D : Feasible x (fun i ↦ tally (d i)))
    (E : Feasible x (fun i ↦ series Event.bits (es i)))
    (K : Feasible x (fun i ↦ tally (k i)))
    (current : Feasible x (fun i ↦ pack (stepBits ((gs i).take (k i))) (r i).bits))
    (lt : ∀ i, k i < (es i).length) (pos : ∀ i, k i < (gs i).length)
    (run : ∀ i, Emit (r i) ((es i)[k i]'(lt i)) ((gs i)[k i]'(pos i)) (q i)) :
    Feasible x (fun i ↦ pack (stepBits ((gs i).take (k i + 1))) (q i).bits) := by
  let row (i : I) : Record := ⟨d i, n i, r i, _, _, q i, run i⟩
  have reply := (D.pair ((event_at E K lt).pair current.snd)).trans (emit.reindex row)
  refine ((current.fst.append reply.fst.framed).pair reply.snd).congr fun i ↦ ?_
  rw [List.take_succ_eq_append_getElem (pos i), stepBits, stepBits, series_append,
    series, series, List.flatMap_singleton]

-- Charge the clock and all intermediate configurations to the same original input.
include emit in
private theorem simulate {t : (i : I) → Routing (d i) (n i)}
    (D : Feasible x (fun i ↦ tally (d i))) (N : Feasible x (fun i ↦ tally (n i)))
    (E : Feasible x (fun i ↦ series Event.bits (es i)))
    (initial : Feasible x (fun i ↦ (start (d i) (n i)).bits))
    (trace : ∀ i, Trace (start (d i) (n i)) (es i) (gs i) (t i)) :
    Feasible x (fun i ↦ pack (stepBits (gs i)) (t i).bits) := by
  choose s first last bound next using fun i ↦ trace_path (trace i) (Nat.zero_le _)
  let time i := (es i).length
  let cfg i k := pack (stepBits ((gs i).take k)) (s i k).bits
  have clock := event_count E
  refine (Feasible.repeat_with cfg clock ?_ ?_ ?_).congr ?_
  · refine ((Feasible.nil x).pair initial).congr fun i ↦ ?_
    dsimp only [cfg]
    rw [first]
    rfl
  · have slots := (D.tally_add N).tally_bound.reindex (fun v : Visit time ↦ v.1)
    have count := clock.tally_bound.reindex (fun v : Visit time ↦ v.1)
    refine Small.pack (x := fun v : Visit time ↦ stepBits ((gs v.1).take v.2.val))
      (y := fun v ↦ (s v.1 v.2.val).bits) ?_ ?_
    · exact (count.mul (slots.clock 33 1)).of_le fun v ↦ prefix_limit _ v.2.is_le
    · exact (slots.clock 2 2).of_le fun v ↦ state_limit _ (bound v.1 v.2.val)
  · let arg (v : (i : I) × Fin (time i)) :=
      pack (x v.1) (pack (tally v.2.val) (cfg v.1 v.2.val))
    have data := Feasible.id arg
    exact append_step emit (data.fst.trans (D.reindex Sigma.fst))
      (data.fst.trans (E.reindex Sigma.fst)) data.snd.fst data.snd.snd
      (fun v ↦ v.2.isLt) (fun v ↦ (trace v.1).length_eq.symm ▸ v.2.isLt)
      (fun v ↦ next v.1 v.2.val v.2.isLt)
  · intro i
    dsimp only [cfg]
    rw [last, ← (trace i).length_eq, List.take_length]

end Simulation

variable {I : Type} {x : I → Bits} {d n : I → ℕ}

-- All old zero tests retain their numerical addresses. Append the new ones
-- in allocation order, not permutation order.
private theorem routed_zero_bits {zs : (i : I) → List (Fin (d i))}
    (D : Feasible x (fun i ↦ tally (d i))) (N : Feasible x (fun i ↦ tally (n i)))
    (Z : Feasible x (fun i ↦ zeroBits (zs i))) :
    Feasible x (fun i ↦ zeroBits ((zs i).map (Fin.castAdd (n i)) ++
      (List.finRange (n i)).map (Fin.natAdd (d i)))) := by
  let arg (v : (i : I) × Fin (n i)) := pack (x v.1) (tally v.2.val)
  have data := Feasible.id arg
  have offset := data.fst.trans (D.reindex Sigma.fst)
  have targets := N.tabulate (f := fun i j ↦ tally (d i + j.val)) (offset.tally_add data.snd)
  refine (Z.append targets).congr fun i ↦ ?_
  simp only [zeroBits, List.map_append, List.map_map, List.flatMap_append, words, List.ofFn_eq_map,
    series, List.flatMap_map, Function.comp_def, Fin.val_castAdd, Fin.val_natAdd, id]

-- The original output index points into the final table's logical block.
private theorem output_bits {r : (i : I) → Routing (d i) (n i)}
    {w : (i : I) → Fin (d i)} (state : Feasible x (fun i ↦ (r i).bits))
    (index : Feasible x (fun i ↦ tally (w i).val)) :
    Feasible x (fun i ↦ tally ((r i).live (w i)).val) := by
  refine (state.snd.get_list index ?_).congr ?_
  · intro i
    rw [List.length_ofFn]
    exact (w i).isLt.trans_le (Nat.le_add_right ..)
  · intro i
    rw [List.getElem_ofFn]
    rfl

/-- Compile a routed plan in polynomial time from the logical plan alone.
The three uniform subroutines initialize, expand and emit; the routing relation
identifies the exact target including zero order and the physical output. -/
theorem route_bits_of_steps
    (emit : Feasible (fun i : Record ↦ request i.before i.event)
      (fun i ↦ item i.step i.after))
    (expand : ∀ {I : Type} {x : I → Bits} {d : I → ℕ} {gs : (i : I) → List (Step (d i))},
      Feasible x (fun i ↦ stepBits (gs i)) → Feasible x (fun i ↦ expanded (gs i)))
    (init : ∀ {I : Type} {x : I → Bits} {d n : I → ℕ},
      Feasible x (fun i ↦ tally (d i)) → Feasible x (fun i ↦ tally (n i)) →
      Feasible x (fun i ↦ (start (d i) (n i)).bits))
    {I : Type} {d : I → ℕ} (P : (i : I) → Plan (d i))
    (Q : (i : I) → Plan (d i + operands (P i).steps)) (run : ∀ i, Routed (P i) (Q i)) :
    Feasible (fun i ↦ (P i).bits) (fun i ↦ (Q i).bits) := by
  choose t trace zeros output using run
  have data := Feasible.id (fun i ↦ (P i).bits)
  have schedule := expand (gs := fun i ↦ (P i).steps) data.snd.snd.snd
  have D := data.fst
  have N := schedule.fst
  have result := simulate emit D N schedule.snd (init D N) trace
  have Z := routed_zero_bits D N data.snd.fst
  have W := output_bits result.snd data.snd.snd.fst
  refine ((D.tally_add N).pair (Z.pair (W.pair result.fst))).congr fun i ↦ ?_
  rw [Plan.bits, zeros, output]

end SpectralSoundness.Verifier.Routing

end
