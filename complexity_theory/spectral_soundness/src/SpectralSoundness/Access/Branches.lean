/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Served
public import SpectralSoundness.Access.Static

/-!
# Valid requests and two uniform branch programs

The positive prefix of the canonical input is a stable permutation
of the original positive rows. Each query issued by the prefetcher is
therefore at the actual arity of an original occurrence with exactly
its word. The printer emits a counted empty batch on the scalar tags.

The consumer uses the retained compact description to distinguish an
active evaluation from a scalar reply. Its decision is independent of
the reader's code. In both cases the entire input is a framed response
followed by the original unpadded request.

* `valid_demands` ties each query to a positive occurrence of the original input.
* `dispatch_programs` selects the active protocol or a scalar reply.
-/

public section

namespace SpectralSoundness.Access

open Generator Compute Input Reduction

variable {k Δ n j : ℕ} {Γ : LocalLiteralLanguage}

private theorem from_row (a : Active k Δ) (p : ℕ) {q : LiteralQuery}
    (mem : q ∈ a.fetch p) :
    0 < q.arity ∧ q.arity ≤ k ∧ a.language.accepts q.arity q.word ∧
      (∃ i, (a.input.arity i).val = q.arity ∧ a.input.word i = q.word) ∧ q.precision = p := by
  obtain ⟨i, hi, hq⟩ := List.mem_flatMap.mp mem
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hq
  have pos := (mem_nonemptyIndices a.canonical i).mp hi
  have hw := a.canonical.valid i
  rw [ite_eq_right pos.ne'] at hw
  exact ⟨pos, Nat.le_of_lt_succ (a.canonical.arity i).isLt, hw,
    ⟨canonicalIndex a.input i, rfl, rfl⟩, rfl⟩

/-- Both guard batches use actual original words in port order. -/
theorem valid_demands (s : Selection k Δ j) :
    ∀ q ∈ s.demands,
      0 < q.arity ∧ q.arity ≤ k ∧ s.active.language.accepts q.arity q.word ∧
      (∃ r, (s.active.input.arity r).val = q.arity ∧ s.active.input.word r = q.word) ∧
      (q.precision = s.precision + packetGuard k Δ j ∨
        q.precision = s.precision + packetReflectionGuard k Δ j) := by
  intro q h
  rcases List.mem_append.mp h with left | right
  · obtain ⟨pos, bound, valid, row, p⟩ := from_row s.active _ left
    exact ⟨pos, bound, valid, row, Or.inl p⟩
  · obtain ⟨pos, bound, valid, row, p⟩ := from_row s.active _ right
    exact ⟨pos, bound, valid, row, Or.inr p⟩

private abbrev Request := ℕ × ℕ × InputTables

private def send (r : Request) : Bits := request r.1 r.2.1 r.2.2

-- The two raw programs must agree on every promised request. The scalar
-- branch does not assume even the existence of an entry machine.
private theorem printer (active : PolyTime) :
    ∃ ask : PolyTime, ∀ (p i : ℕ) (t : InputTables),
      call ask (request p i t) = some (if t.header.tag = .active then
        active.answer (request p i t) else queries []) := by
  have parts := request_parts (t := fun r : Request ↦ r.2.2) (p := Prod.fst)
    (n := fun r ↦ r.2.1) (Feasible.id send)
  have dispatch := (active_test parts.2.2).select ((Feasible.id send).invoke active)
    (Feasible.const send (queries []))
  obtain ⟨ask, run⟩ := dispatch.compile
  exact ⟨ask, fun p i t ↦ run (p, i, t)⟩

private theorem consumer (active scalar : PolyTime) :
    ∃ finish : PolyTime, ∀ (ans : Bits) (p i : ℕ) (t : InputTables),
      call finish (supplied ans (request p i t)) =
        some (if t.header.tag = .active then active.answer (supplied ans (request p i t))
          else scalar.answer t.encode) := by
  let tape := fun v : Bits × Request ↦ supplied v.1 (send v.2)
  have before : Feasible tape (fun v ↦ send v.2) := by
    refine (Feasible.unary_block (u := Prod.fst) (v := fun v ↦ send v.2) ?_).snd
    exact (Feasible.id tape).congr fun _ ↦ by
      simp only [tape, supplied, LiteralQuery.unary, tally, List.append_assoc,
        List.nil_append, List.cons_append]
  have parts := request_parts (I := Bits × Request)
    (t := fun v ↦ v.2.2.2) (p := fun v ↦ v.2.1)
    (n := fun v ↦ v.2.2.1) before
  have dispatch := (active_test parts.2.2).select ((Feasible.id tape).invoke active)
    (parts.2.2.invoke scalar)
  obtain ⟨finish, run⟩ := dispatch.compile
  exact ⟨finish, fun ans p i t ↦ run (ans, p, i, t)⟩

/-- Combine the actual active and scalar branches. Both programs are fixed
before the input language. The supplied active evaluator is an internal
subroutine obligation, not a premise of the local-access result. -/
theorem dispatch_programs (hj : 0 < j)
    (active : Feasible (Served.tape (k := k) (Δ := Δ) (j := j))
      (fun a ↦ a.result hj)) :
    ∃ ask finish : PolyTime,
      (∀ s : Selection k Δ j, call ask s.tape = some (queries s.demands)) ∧
      (∀ s : Served k Δ j, call finish s.tape = some (s.result hj)) ∧
      ∀ (Γ : LocalLiteralLanguage) (n : ℕ) (H : InputHamiltonianSpec Γ k Δ n),
        (inputTables H).header.tag ≠ .active → ∀ p i,
        let x := request p i (inputTables H)
        call ask x = some (queries []) ∧
        ∀ ans, call finish (supplied ans x) = some (scalarResponse (inputTables H).header.tag) := by
  obtain ⟨a, pre⟩ := (active_printer k Δ j).compile
  obtain ⟨b, post⟩ := active.compile
  obtain ⟨scalar, reply⟩ := scalar_dispatch
  obtain ⟨_, values⟩ := reply k
  obtain ⟨ask, ha⟩ := printer a
  obtain ⟨finish, hb⟩ := consumer b scalar
  refine ⟨ask, finish, ?_, ?_, ?_⟩
  · intro s
    rw [Selection.tape, ha, ite_eq_left s.active.live]
    exact congrArg some (a.answer_of_run (pre s))
  · intro s
    rw [Served.tape, Selection.tape, hb, ite_eq_left s.selection.active.live]
    exact congrArg some (b.answer_of_run (post s))
  · intro Γ n H hs p i x
    unfold x
    rw [ha, ite_eq_right hs]
    refine ⟨rfl, fun ans ↦ ?_⟩
    rw [hb, ite_eq_right hs]
    exact congrArg some (scalar.answer_of_run (values Γ Δ n H).2.1)

end SpectralSoundness.Access

end
