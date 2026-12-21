/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Inspect
public import SpectralSoundness.Access.Key

/-!
# Attaching a bounded decision to its variable occurrence

A local routing decision names either a Boolean constant or a pair
of qubit words. Its branch bit is read by the machine. Only on the
second branch does the reader need the occurrence index, kept in
the caller's frame throughout the scan.

* `request_fields` retains the compact description from the reply tape.
* `decide_word_of_fetch` uses the actual address lookup only within the
  fiber in which a read was requested.
-/

public section

namespace SpectralSoundness.Access

open Compute Generator Reduction

variable {I : Type} {k Δ j : ℕ} {x : I → Bits} {s : I → Served k Δ j}

/-- The compact tape, precision and occurrence index are separately accessible
after reading the answer batch. -/
theorem request_fields (h : Feasible x (fun i ↦ (s i).tape)) :
    Feasible x (fun i ↦ (s i).selection.active.tape) ∧
    Feasible x (fun i ↦ tally (s i).selection.precision) ∧
    Feasible x (fun i ↦ tally (s i).selection.index.val) := by
  have req := h.trans ((served_fields k Δ j).reindex s)
  have parts := request_parts (t := fun i ↦ inputTables (s i).selection.active.input)
    (n := fun i ↦ (s i).selection.index.val) (p := fun i ↦ (s i).selection.precision) req
  exact ⟨parts.2.2, parts.2.1, parts.1⟩

private theorem read_case {a : Active k Δ} (d : Decision (Location a))
    (h : d.bits.headD false = true) : ∃ q, d = .read q := by
  cases d with
  | constant => contradiction
  | read q => exact ⟨q, rfl⟩

private theorem const_case {a : Active k Δ} (d : Decision (Location a))
    (h : d.bits.headD false = false) (f : Location a → RatPair) :
    (if d.bits.tail.headD false then (RatPair.mk 1 0).word else (RatPair.mk 0 0).word) =
      (d.value f).word := by
  cases d with
  | constant b => cases b <;> rfl
  | read => contradiction

/-- A decision may return a constant without querying the table. On a read, it
recovers precisely the supplied row and the two basis words from the decision.
The lookup premise is an internal subroutine interface. -/
theorem decide_word_of_fetch (refl : Bool)
    (fetch : ∀ {J : Type} {y : J → Bits} {t : J → Served k Δ j}
        (q : (i : J) → Location (t i).selection.active),
      Feasible y (fun i ↦ (t i).tape) →
      Feasible y (fun i ↦ locationBits (q i)) →
      Feasible y (fun i ↦ (datum (t i) refl (q i)).word))
    (r : (i : I) → Fin (s i).selection.active.rows.length)
    (d : (i : I) → Decision (Location (s i).selection.active))
    (tape : Feasible x (fun i ↦ (s i).tape))
    (row : Feasible x (fun i ↦ tally (r i).val))
    (code : Feasible x (fun i ↦ (d i).bits))
    (valid : ∀ i, (d i).atRow (r i)) :
    Feasible x (fun i ↦ ((d i).value (datum (s i) refl)).word) := by
  refine code.head.branch ?_ ?_
  · let J := {i // (d i).bits.headD false = true}
    choose q hq using fun v : J ↦ read_case (d v.val) v.property
    have rr (v : J) : (q v).row = r v.val := by
      have h := valid v.val
      rw [hq v] at h
      exact h
    let u := fun v : J ↦ v.val
    have loc := (row.reindex u).pair (code.tail.reindex u)
    have addr : Feasible (fun v ↦ x (u v)) (fun v ↦ locationBits (q v)) := by
      refine loc.congr fun v ↦ ?_
      dsimp only [u]
      rw [hq v, locationBits, ← rr v]
      rfl
    refine (fetch (t := fun v : J ↦ s v.val) q (tape.reindex u) addr).congr ?_
    intro v
    rw [hq v]
    rfl
  · let J := {i // (d i).bits.headD false = false}
    have ctrl := code.tail.head.reindex (fun i : J ↦ i.val)
    exact (ctrl.ite (.const _ (RatPair.mk 1 0).word) (.const _ (RatPair.mk 0 0).word)).congr
      fun v ↦ const_case _ v.property _

end SpectralSoundness.Access

end
