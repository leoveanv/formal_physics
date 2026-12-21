/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Bounded

/-!
# Uniform specialization on the fibers of a bounded descriptor

A finite selector can choose a separately verified fixed program for each
reachable pattern. The source of a bit must still be a uniform computation.
When a fiber is nonempty it is enough to reason with one of its members
and prove correctness on every other member. No witness of membership
is supplied to the resulting program.

* `finite_fibers` dispatches on the image of the computed key.
* `of_finite_image` handles constant answers on fibers; `bounded_nat` handles counters.
-/

public section

namespace SpectralSoundness.Compute.Feasible

variable {I A : Type} {x y : I → Bits}

/-- Any uniform encoding can serve as the key. An unrealized fiber has no
output obligation. -/
theorem finite_fibers {e : A → Bits} {key : I → A}
    (test : Feasible x (fun i ↦ e (key i))) (inj : Function.Injective e)
    (bound : Set.Finite (Set.range key))
    (local_program : ∀ i, Feasible (fun j : {j // key j = key i} ↦ x j.val) (fun j ↦ y j.val)) :
    Feasible x y := by
  classical
  let _ := bound.to_subtype
  let select (i : I) : Set.range key := ⟨key i, Set.mem_range_self _⟩
  refine finite select (inj.comp Subtype.val_injective) test ?_
  rintro ⟨a, i, rfl⟩
  exact (local_program i).reindex fun j : {j // select j = select i} ↦
    ⟨j.val, congrArg Subtype.val j.property⟩

/-- If the data are equal throughout each fiber, computation can be by a
finite table, without choosing an answer as a function of the input. -/
theorem of_finite_image {e : A → Bits} {key : I → A}
    (test : Feasible x (fun i ↦ e (key i))) (inj : Function.Injective e)
    (bound : Set.Finite (Set.range key)) (eq : ∀ i j, key i = key j → y i = y j) :
    Feasible x y :=
  test.finite_fibers inj bound fun i ↦
    (const _ (y i)).congr fun j ↦ eq i j.val j.property.symm

/-- Dispatch on the value of a counter already proved bounded by a fixed
parameter. Unlike a unary conversion, the branch test takes a binary word. -/
theorem bounded_nat {f : I → ℕ} (test : Feasible x (fun i ↦ (f i).bits))
    (K : ℕ) (bound : ∀ i, f i ≤ K)
    (cases : ∀ j ≤ K, Feasible (fun i : {i // f i = j} ↦ x i.val) (fun i ↦ y i.val)) :
    Feasible x y :=
  test.bounded bits_injective (List.range (K + 1))
    (fun i ↦ List.mem_range.mpr (Nat.lt_succ_of_le (bound i)))
    fun j hj ↦ cases j (Nat.le_of_lt_succ (List.mem_range.mp hj))

end SpectralSoundness.Compute.Feasible

end
