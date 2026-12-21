/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Finite
public import SpectralSoundness.Compute.Compare
public import SpectralSoundness.Compute.Digits
public import SpectralSoundness.Compute.Tally
public import SpectralSoundness.Compute.Repeat
public import SpectralSoundness.Complexity.BitEncoding

/-!
# Branches and finite tables of operations

The selector is presented by bits, not by a free mathematical index.
On a fixed finite set each possible case can be tested by comparing
to a constant word. A conditional computation may use the fact that its
branch was selected. This allows partial operations to be used on their
proper domain without introducing an oracle for that domain.

* `cases_on` and `select` guard two computations by a computed bit.
* `finite` branches on coded finite data, and `binary` converts tallies to bits.
-/

public section

namespace SpectralSoundness.Compute

/-- Binary data without leading zeros determine the natural number. -/
theorem bits_injective : Function.Injective Nat.bits := by
  intro a b eq
  rw [← Complexity.appendBits_reverse_bits a, ← Complexity.appendBits_reverse_bits b, eq]

namespace Feasible

variable {I A : Type} {x y z : I → Bits}

/-- Reuse a program when the alternative input descriptions are pointwise equal. -/
theorem of_input (h : Feasible x y) (eq : ∀ i, x i = z i) : Feasible z y :=
  (funext eq : x = z) ▸ h

/-- An executable decision suffices for branching on a proposition. -/
theorem cases_on {p : I → Prop} [DecidablePred p]
    (flag : Feasible x (fun i ↦ [decide (p i)]))
    (yes : Feasible (fun i : {i // p i} ↦ x i.val) (fun i ↦ y i.val))
    (no : Feasible (fun i : {i // ¬p i} ↦ x i.val) (fun i ↦ y i.val)) :
    Feasible x y := by
  refine flag.branch ?_ ?_
  · exact yes.reindex fun i : {i // decide (p i)} ↦ ⟨i.val, of_decide_eq_true i.property⟩
  · exact no.reindex fun i : {i // decide (p i) = false} ↦ ⟨i.val, of_decide_eq_false i.property⟩

/-- Compute a conditional with two total operand programs. -/
theorem select {p : I → Prop} [DecidablePred p]
    (flag : Feasible x (fun i ↦ [decide (p i)])) (yes : Feasible x y) (no : Feasible x z) :
    Feasible x (fun i ↦ if p i then y i else z i) :=
  (flag.ite yes no).congr fun _ ↦ by simp

/-- Test data equality by comparing canonical encodings. -/
theorem test_eq [DecidableEq A] {f g : I → A} {e : A → Bits} (inj : Function.Injective e)
    (a : Feasible x (fun i ↦ e (f i))) (b : Feasible x (fun i ↦ e (g i))) :
    Feasible x (fun i ↦ [decide (f i = g i)]) :=
  (a.equal b).congr fun _ ↦ by simp [inj.eq_iff]

/-- Equality test without expanding either integer to a unary count. -/
theorem bits_eq {f g : I → ℕ} (a : Feasible x (fun i ↦ (f i).bits))
    (b : Feasible x (fun i ↦ (g i).bits)) : Feasible x (fun i ↦ [decide (f i = g i)]) :=
  test_eq bits_injective a b

/-- Dispatch on the value of an encoded finite object. -/
theorem finite [Finite A] (key : I → A) {e : A → Bits}
    (inj : Function.Injective e) (h : Feasible x (fun i ↦ e (key i)))
    (cases : ∀ a, Feasible (fun i : {i // key i = a} ↦ x i.val) (fun i ↦ y i.val)) :
    Feasible x y :=
  by
    classical
    exact dispatch key (fun a ↦ test_eq inj h (const x (e a))) cases

/-- Convert a tally into binary by counting the number of visited bits. -/
theorem binary {n : I → ℕ} (h : Feasible x (fun i ↦ tally (n i))) :
    Feasible x (fun i ↦ (n i).bits) := by
  have cap : Small (width x) n :=
    h.growth.of_le fun _ ↦ le_of_eq (tally_length _).symm
  refine repeat_with (fun _ j ↦ j.bits) h (nil x) ?_ ?_
  · refine (cap.reindex (fun v : Visit n ↦ v.1)).of_le ?_
    intro v
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_of_lt_succ v.2.isLt)
  · let domain := fun v : (i : I) × Fin (n i) ↦ pack (x v.1)
      (pack (tally v.2.val) v.2.val.bits)
    exact (id domain).snd.snd.increment

end Feasible

end SpectralSoundness.Compute

end
