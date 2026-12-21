/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Numbers

/-!
# Batches of calls to the same fixed machine

A batch is a list of self-delimiting binary requests. Read every record
and simulate the fixed machine on its payload. The order and multiplicity
are unchanged. The entire result can be used as input to another program.

There are two different costs to track. The compiled simulation has
its own all-tape clock, supplied by the compiler. Separately, the sum of
the original clocks of the called machine is bounded in the length of
the instruction that requested the batch.

* `read_batch` and `batch_call` preserve the ordered list, including duplicate requests.
* `batch_charge` bounds the sum of the individual reader clocks.
-/

public section

namespace SpectralSoundness.Compute

variable {I : Type} {x : I → Bits} {qs : I → List Bits}

/-- Every payload is at most as long as its enclosing batch. -/
theorem le_batch {q : Bits} {l : List Bits} (h : q ∈ l) : q.length ≤ (batch l).length := by
  have one : (sized q).length ≤ (l.flatMap sized).length := by
    rw [List.length_flatMap]
    exact List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map.mpr ⟨q, h, rfl⟩)
  simp only [sized, List.length_append, List.length_cons, tally_length] at one
  rw [batch, List.length_append, List.length_cons]
  omega

/-- Drop the empty suffix after parsing an entire batch tape. -/
theorem Feasible.read_batch (h : Feasible x (fun i ↦ batch (qs i))) :
    Feasible x (fun i ↦ words (qs i)) :=
  (h.append (nil x)).parse_batch.fst

/-- Return one exact program answer per payload occurrence, in the original order. -/
theorem Feasible.batch_call (h : Feasible x (fun i ↦ batch (qs i))) (S : PolyTime) :
    Feasible x (fun i ↦ batch ((qs i).map S.answer)) := by
  apply print_batch
  let domain := fun v : (i : I) × {q // q ∈ qs i} ↦ pack (x v.1) v.2.val
  exact h.read_batch.map_list (f := fun _ ↦ S.answer) (out := fun v ↦ v)
    ((id domain).snd.invoke S)

/-- Sum the original clocks over all requests, not only the distinct words. -/
theorem Feasible.batch_charge (h : Feasible x (fun i ↦ batch (qs i))) (S : PolyTime) :
    Small (width x) (fun i ↦ ((qs i).map fun q ↦ S.C * (q.length + 1) ^ S.d).sum) := by
  have count := h.read_batch.count_list.tally_bound
  refine Small.sum_list (f := fun _ q ↦ S.C * (q.length + 1) ^ S.d) count ?_
  have size := h.growth.reindex (fun v : (i : I) × {q // q ∈ qs i} ↦ v.1)
  exact (size.of_le (g := fun v ↦ v.2.val.length) (fun v ↦ le_batch v.2.property)).clock S.C S.d

end SpectralSoundness.Compute

end
