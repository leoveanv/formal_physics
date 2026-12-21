/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Interface
public import SpectralSoundness.Compute.Requests
public import SpectralSoundness.Compute.Query

/-!
# One clocked program for a query protocol

A query printer and an answer consumer can be fixed independently
of the entry reader. Given an actual reader, simulate the printer,
read its counted batch, simulate the reader on each distinct position
and feed the delimited answers and the unchanged request to the consumer.

The program is total even if the request has no prescribed behavior.
On a successful printer trace the answer bytes agree exactly with
the separated protocol. The bound also includes every separate clock,
with multiplicity, in addition to the composite program's own clock.

* `responses_eq` identifies the ordered list returned by the reader.
* `protocol` gives the combined program and charges all the constituent clocks.
-/

public section

namespace SpectralSoundness.Access

open Compute Reduction

/-- Counted request serialization is the ordinary batch of actual input words. -/
theorem queries_eq (qs : List LiteralQuery) :
    queries qs = batch (qs.map LiteralQuery.encode) := by
  simp only [queries, batch, List.length_map, List.flatMap_map,
    LiteralQuery.unary, sized, tally, List.append_assoc, List.singleton_append]

-- Successful reader runs, not a separately selected collection of approximations.
private theorem answers_eq (S : PolyTime) (qs : List LiteralQuery) :
    (qs.mapM fun q ↦ call S q.encode) = some (qs.map fun q ↦ S.answer q.encode) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.mapM_cons, show call S q.encode = some (S.answer q.encode) from S.answer_eq _, ih]
    rfl

/-- Exact response framing, including an empty batch. -/
theorem responses_eq (S : PolyTime) (qs : List LiteralQuery) :
    responses S qs = some (batch ((qs.map LiteralQuery.encode).map S.answer)) := by
  rw [responses, answers_eq]
  simp only [List.map_map, List.flatMap_map, List.length_map, Function.comp_def,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, batch, LiteralQuery.unary,
    tally, sized, List.append_assoc, List.singleton_append]

private abbrev Printed (ask : PolyTime) :=
  {z : Bits × List LiteralQuery // call ask z.1 = some (queries z.2)}

private def requestOf {ask : PolyTime} (i : Printed ask) : Bits := i.val.1

private def callsOf {ask : PolyTime} (i : Printed ask) : List Bits :=
  i.val.2.map LiteralQuery.encode

private def repliesOf {ask : PolyTime} (S : PolyTime) (i : Printed ask) : Bits :=
  batch ((callsOf i).map S.answer)

/-- Convert a total program into the corresponding subroutine on a family
of instances. The equation pins the intermediate bytes. -/
theorem lift_call {I : Type} {x y : I → Bits} (S : PolyTime)
    (h : ∀ i, call S (x i) = some (y i)) : Feasible x y :=
  Feasible.of_machine S h

private theorem printed (ask : PolyTime) :
    Feasible (requestOf (ask := ask)) (fun i ↦ batch (callsOf i)) :=
  lift_call ask fun i ↦ i.property.trans (congrArg some (queries_eq _))

private theorem supplied_eq (ans x : Bits) : supplied ans x = sized ans ++ x := by
  simp only [supplied, sized, LiteralQuery.unary, tally, List.append_assoc, List.singleton_append]

-- The subprogram is given a real binary argument. The printer proof used
-- in the index set is never made available as data.
private theorem feed (ask S : PolyTime) :
    Feasible (requestOf (ask := ask)) (fun i ↦ supplied (repliesOf S i) (requestOf i)) :=
  ((printed ask).batch_call S).sized_word.append (Feasible.id _) |>.congr
    fun _ ↦ (supplied_eq ..).symm

/-- Running an actual clock on a computed argument incurs polynomial cost. -/
theorem charge_small {I : Type} {s : I → ℕ} {y : I → Bits} (S : PolyTime)
    (h : Small s (width y)) : Small s (fun i ↦ charge S (y i)) :=
  h.clock S.C S.d

/-- Compile the full three-stage query protocol. Neither the tape nor a
witness of successful parsing can affect the program or polynomial chosen. -/
theorem protocol (ask finish S : PolyTime) :
    ∃ M : PolyTime, ∃ K d : ℕ, ∀ (x : Bits) (qs : List LiteralQuery),
      call ask x = some (queries qs) →
      let ans := batch ((qs.map LiteralQuery.encode).map S.answer)
      responses S qs = some ans ∧
      call M x = call finish (supplied ans x) ∧
      charge ask x + (qs.map fun q ↦ charge S q.encode).sum +
        charge finish (supplied ans x) + charge M x ≤ K * (x.length + 1) ^ d := by
  have data := feed ask S
  obtain ⟨M, hM⟩ := (data.invoke finish).compile
  have first := Small.self (width (requestOf (ask := ask)))
  have charges := ((charge_small ask first).add ((printed ask).batch_charge S)).add
    (charge_small finish data.growth)
  obtain ⟨K, d, price⟩ := charges.add (charge_small M first)
  refine ⟨M, K, d, ?_⟩
  intro x qs h ans
  let i : Printed ask := ⟨(x, qs), h⟩
  have hprice := price i
  simp only [callsOf, List.map_map] at hprice
  exact ⟨responses_eq S qs, (hM i).trans (finish.answer_eq _).symm, hprice⟩

end SpectralSoundness.Access

end
