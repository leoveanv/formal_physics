/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Context
import SpectralSoundness.Access.Branches

/-!
# Recovering addressed literal answers

The arithmetic consumer sees a delimited response batch followed by the
original unpadded request. It can reprint the queries but cannot execute
the reader. Matching the entire query word includes the precision guard
and both basis assignments. Equal query words receive equal replies from
the same machine, so the first match suffices even for repeated literals.

* `lookup_reply` filters actual positions and scans to the corresponding reply.
* `requested_bits` rebuilds a query from its retained row and the supplied address.
* `datum_word` identifies that reply with the operand of the arithmetic template.
-/

public section

namespace SpectralSoundness.Access

open Compute Input Reduction Generator

variable {k Δ j : ℕ} {I : Type} {x : I → Bits}

-- Search by the complete query word. The function describing consistent replies
-- is not a subroutine: the only source of answer bytes is the second serialized list.
private theorem lookup_reply {qs : I → List Bits} {r : I → Bits → Bits} {target : I → Bits}
    (issued : Feasible x (fun i ↦ words (qs i)))
    (received : Feasible x (fun i ↦ words ((qs i).map (r i))))
    (ask : Feasible x target) (mem : ∀ i, target i ∈ qs i) :
    Feasible x (fun i ↦ r i (target i)) := by
  let hit := fun i (n : ℕ) ↦ decide ((qs i)[n]? = some (target i))
  let hits := fun i ↦ (List.range (qs i).length).filter (hit i)
  have scan : Feasible x (fun i ↦ series tally (hits i)) := by
    refine issued.count_list.range.filter_list (f := hit) ?_
    let J := (i : I) × {n // n ∈ List.range (qs i).length}
    have arg := Feasible.id (fun v : J ↦ pack (x v.1) (tally v.2.val))
    have lt (v : J) : v.2.val < (qs v.1).length := List.mem_range.mp v.2.property
    have entry := (arg.fst.trans (issued.reindex (fun v : J ↦ v.1))).get_list arg.snd lt
    refine (entry.equal (arg.fst.trans (ask.reindex (fun v : J ↦ v.1)))).congr ?_
    intro v
    simp [hit, List.getElem?_eq_getElem (lt v)]
  have nonempty (i : I) : 0 < (hits i).length := by
    obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.mp (mem i)
    exact List.length_pos_of_mem (a := n) (List.mem_filter.mpr
      ⟨List.mem_range.mpr hn, decide_eq_true (List.getElem?_eq_some_iff.mpr ⟨hn, he⟩)⟩)
  -- A repeated query can use the first matching position without dropping any frames.
  let pos := fun i ↦ (hits i)[0]'(nonempty i)
  have matched (i : I) := List.mem_filter.mp (List.getElem_mem (nonempty i))
  have bound (i : I) : pos i < ((qs i).map (r i)).length := by
    rw [List.length_map]
    exact List.mem_range.mp (matched i).1
  refine (received.get_list (scan.get_list (.const x (tally 0)) nonempty) bound).congr ?_
  intro i
  obtain ⟨_, eq⟩ := List.getElem?_eq_some_iff.mp (of_decide_eq_true (matched i).2)
  rw [List.getElem_map]
  exact congrArg (r i) eq

-- The occurrence fixes the word, while the two port assignments come from the address.
private def requested (s : Selection k Δ j) (refl : Bool) (q : Location s.active) :
    LiteralQuery :=
  let r := s.active.rows.get q.row
  ⟨(s.active.canonical.arity r).val, s.active.canonical.word r, q.out, q.src,
    s.precision + shift k Δ j refl⟩

-- All basis pairs are present at each positive occurrence and at both guards.
private theorem requested_mem (s : Selection k Δ j) (refl : Bool) (q : Location s.active) :
    requested s refl q ∈ s.demands := by
  have axis {a : ℕ} (u : Fin a → Fin 2) :
      u ∈ (List.finRange (2 ^ a)).map finFunctionFinEquiv.symm :=
    List.mem_map.mpr ⟨finFunctionFinEquiv u, List.mem_finRange _,
      finFunctionFinEquiv.symm_apply_apply _⟩
  have cells : (q.out, q.src) ∈ Postfix.cells _ 2 :=
    List.mem_flatMap.mpr ⟨q.out, axis _, List.mem_map.mpr ⟨q.src, axis _, rfl⟩⟩
  have fetched : requested s refl q ∈ s.active.fetch (s.precision + shift k Δ j refl) :=
    List.mem_flatMap.mpr ⟨s.active.rows.get q.row, List.get_mem ..,
      List.mem_map.mpr ⟨(q.out, q.src), cells, rfl⟩⟩
  rw [Selection.demands, Active.requests, List.mem_append]
  cases refl
  · simp only [shift, Bool.false_eq_true, ite_false] at fetched
    exact Or.inl fetched
  · simp only [shift, ite_true] at fetched
    exact Or.inr fetched

-- The basis length supplies the arity, not a decoded binary count of missing records.
private theorem requested_bits {s : I → Selection k Δ j} (refl : Bool)
    (q : (i : I) → Location (s i).active)
    (tape : Feasible x (fun i ↦ (s i).tape))
    (addr : Feasible x (fun i ↦ locationBits (q i))) :
    Feasible x (fun i ↦ (requested (s i) refl (q i)).encode) := by
  have parts := request_parts (t := fun i ↦ inputTables (s i).active.input)
    (p := fun i ↦ (s i).precision) (n := fun i ↦ (s i).index.val) tape
  have raw := parts.2.2.trans ((retained_literals k Δ).reindex (fun i ↦ (s i).active))
  have bound (i : I) : (q i).row.val < (s i).active.literals.length := by
    simp [Active.literals]
  unfold locationBits at addr
  refine Feasible.query ?_ addr.snd.fst addr.snd.snd
    (parts.2.1.tally_add (.const x (tally (shift k Δ j refl)))) ?_
  · exact addr.snd.fst.length.congr fun i ↦ by
      rw [LiteralQuery.basis, List.length_ofFn]
      rfl
  · refine (raw.get_list addr.fst bound).congr ?_
    intro i
    simp only [id_eq, Active.literals, List.getElem_map, requested, List.get_eq_getElem]

-- The correctness promise identifies the raw tape with the canonical rational word.
private theorem answer_eq (s : Served k Δ j) (refl : Bool) (q : Location s.selection.active) :
    s.answer (requested s.selection refl q) = (datum s refl q).word := by
  let t := requested s.selection refl q
  obtain ⟨ha, hk, hw, _⟩ := valid_demands s.selection t (requested_mem s.selection refl q)
  obtain ⟨z, hout, _⟩ := s.reader.correct t ha hk hw
  change s.reader.machine.answer t.encode = (t.read s.reader.machine).value.word
  rw [(LiteralQuery.read_of_output hout).1]
  exact s.reader.machine.answer_of_run hout

/-- Recover exactly the canonical rational pair used by an addressed operand from the
actual response batch and unpadded request, with no reader subroutine in the consumer. -/
theorem datum_word {s : I → Served k Δ j} (refl : Bool)
    (q : (i : I) → Location (s i).selection.active)
    (tape : Feasible x (fun i ↦ (s i).tape))
    (addr : Feasible x (fun i ↦ locationBits (q i))) :
    Feasible x (fun i ↦ (datum (s i) refl (q i)).word) := by
  have pair : Feasible x (fun i ↦ pack (s i).replies (s i).selection.tape) := by
    apply Feasible.unary_block
    exact tape.congr fun i ↦ by
      simp only [Served.tape, supplied, LiteralQuery.unary, tally, List.append_assoc,
        List.cons_append, List.nil_append]
  let sel := fun i ↦ (s i).selection
  let qs := fun i ↦ (sel i).demands.map LiteralQuery.encode
  have keys : Feasible x (fun i ↦ batch (qs i)) :=
    (pair.snd.trans ((active_printer k Δ j).reindex sel)).congr fun _ ↦ queries_eq _
  have replies : Feasible x (fun i ↦ batch ((qs i).map (s i).reader.machine.answer)) := by
    refine pair.fst.congr ?_
    intro i
    dsimp only [qs, sel, Served.replies]
    rw [List.map_map]
    rfl
  have ask := requested_bits (s := sel) refl q pair.snd addr
  have mem (i : I) : (requested (sel i) refl (q i)).encode ∈ qs i :=
    List.mem_map_of_mem (requested_mem (sel i) refl (q i))
  exact (lookup_reply keys.read_batch replies.read_batch ask mem).congr
    fun i ↦ answer_eq (s i) refl (q i)

end SpectralSoundness.Access

end
