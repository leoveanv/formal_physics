/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Numbers
import Mathlib.Data.Set.Finite.List

/-!
# Branching on bounded data

A reader can dispatch on a computed key even when the key type is infinite.
Only the possible values need a fixed finite cover. Restricting the key to
this cover leaves its bits unchanged, so the finite dispatcher still pays
for the actual comparisons.

* `pack_injective` and `series_injective` justify using framed data as keys.
* `Feasible.bounded` combines programs supplied on a covering list.
* `Feasible.finite_value` reads a fixed table on a finite range.
* `Feasible.bounded_bits` handles words up to a fixed length.
-/

public section

namespace SpectralSoundness.Compute

variable {I A : Type}

-- A zero marker ends the first word; a one marker forces matching payload bits.
private theorem pack_eq_iff {a b c d : Bits} : pack a b = pack c d ↔ a = c ∧ b = d := by
  induction a generalizing c with
  | nil => cases c <;> simp [pack, frame]
  | cons x a ih =>
    cases c with
    | nil => simp [pack, frame]
    | cons y c =>
      change (true :: x :: pack a b = true :: y :: pack c d) ↔ _
      simp only [List.cons.injEq, true_and, ih, and_assoc]

/-- The first frame determines the split even if either word is empty. -/
theorem pack_injective : Function.Injective (fun p : Bits × Bits ↦ pack p.1 p.2) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ eq
  exact Prod.ext (pack_eq_iff.mp eq).1 (pack_eq_iff.mp eq).2

-- Even an empty payload contributes a delimiter to the series.
private theorem series_eq_nil {e : A → Bits} {xs : List A} (eq : series e xs = []) :
    xs = [] := by
  simpa [eq] using count_le_series e xs

/-- Framing each encoded element preserves injectivity without a separate count. -/
theorem series_injective {e : A → Bits} (h : Function.Injective e) :
    Function.Injective (series e) := by
  intro xs ys
  induction xs generalizing ys with
  | nil => exact fun eq ↦ (series_eq_nil eq.symm).symm
  | cons a xs ih =>
    cases ys with
    | nil => exact series_eq_nil
    | cons b ys =>
      rw [series_cons, series_cons, pack_eq_iff, h.eq_iff, List.cons.injEq]
      exact fun eq ↦ ⟨eq.1, ih eq.2⟩

namespace Feasible

variable {x y : I → Bits}

-- The subtype records the cover for the proof, not as an additional input tape.
private theorem on_finite_set {e : A → Bits} {f : I → A} (test : Feasible x (fun i ↦ e (f i)))
    (inj : Function.Injective e) {s : Set A} (hs : s.Finite) (cover : ∀ i, f i ∈ s)
    (cases : ∀ a ∈ s, Feasible (fun i : {i // f i = a} ↦ x i.val) (fun i ↦ y i.val)) :
    Feasible x y := by
  let _ := hs.to_subtype
  let key (i : I) : s := ⟨f i, cover i⟩
  refine finite key (inj.comp Subtype.val_injective) test ?_
  intro a
  exact (cases a.val a.property).reindex fun i : {i // key i = a} ↦
    ⟨i.val, congrArg Subtype.val i.property⟩

/-- A fixed list covering the key suffices; duplicate entries need no extra evidence. -/
theorem bounded {e : A → Bits} {f : I → A} (test : Feasible x (fun i ↦ e (f i)))
    (inj : Function.Injective e) (l : List A) (cover : ∀ i, f i ∈ l)
    (cases : ∀ a ∈ l, Feasible (fun i : {i // f i = a} ↦ x i.val) (fun i ↦ y i.val)) :
    Feasible x y :=
  on_finite_set test inj l.finite_toSet cover cases

/-- Only values on the finite range of the computed key enter the lookup table. -/
theorem finite_value {e : A → Bits} {f : I → A} (test : Feasible x (fun i ↦ e (f i)))
    (inj : Function.Injective e) (finite : Set.Finite (Set.range f)) (value : A → Bits) :
    Feasible x (fun i ↦ value (f i)) := by
  refine on_finite_set test inj finite Set.mem_range_self ?_
  intro a _
  exact (const _ (value a)).congr fun i ↦ congrArg value i.property.symm

/-- A uniform length bound gives a finite set of possible bit-string branches. -/
theorem bounded_bits {w : I → Bits} (test : Feasible x w) (K : ℕ)
    (le : ∀ i, (w i).length ≤ K)
    (cases : ∀ u : Bits, Feasible (fun i : {i // w i = u} ↦ x i.val) (fun i ↦ y i.val)) :
    Feasible x y :=
  on_finite_set (f := w) test Function.injective_id (List.finite_length_le Bool K) le
    (fun u _ ↦ cases u)

end Feasible

end SpectralSoundness.Compute

end
