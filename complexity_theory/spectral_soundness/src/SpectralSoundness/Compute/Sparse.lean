/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Convert
public import SpectralSoundness.Compute.Coordinates
public import SpectralSoundness.Compute.Lists

/-!
# Search over sparse addresses

Compute a test on every actual record, retaining either its frame or no
bits. Testing whether a filtered sequence is empty then implements the
existence test. No bound on a numerical address is involved.

The simulated machine maintains a duplicate-free list of set addresses.
A deletion can therefore remove all matches, while an insertion is
suppressed precisely when the bit was already set.

* `filter_list` and `any_list` process variable lists with a computed predicate.
* `present` and `write` read and update the set of occupied addresses.
-/

public section

namespace SpectralSoundness.Compute.Feasible

open Complexity.BitRAM

variable {I A : Type} {x : I → Bits} {xs : I → List A} {e : A → Bits}
    {f : I → A → Bool}

private theorem filter_bits (e : A → Bits) (p : A → Bool) (l : List A) :
    (l.flatMap fun a ↦ if p a then frame (e a) else []) = series e (l.filter p) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    split <;> rfl

/-- Keep exactly the records passing the given uniform test, in order. -/
theorem filter_list (h : Feasible x (fun i ↦ series e (xs i)))
    (test : Feasible (fun v : (i : I) × {a // a ∈ xs i} ↦ pack (x v.1) (e v.2.val))
      (fun v ↦ [f v.1 v.2.val])) :
    Feasible x (fun i ↦ series e ((xs i).filter (f i))) := by
  let dom := fun v : (i : I) × {a // a ∈ xs i} ↦ pack (x v.1) (e v.2.val)
  have step := test.ite (id dom).snd.framed (nil dom)
  exact (h.flat_map_list (f := fun i a ↦ if f i a then frame (e a) else []) step).congr
    fun _ ↦ filter_bits ..

/-- A filtered table is empty exactly when no test succeeds. -/
theorem any_list (h : Feasible x (fun i ↦ series e (xs i)))
    (test : Feasible (fun v : (i : I) × {a // a ∈ xs i} ↦ pack (x v.1) (e v.2.val))
      (fun v ↦ [f v.1 v.2.val])) :
    Feasible x (fun i ↦ [(xs i).any (f i)]) := by
  refine ((h.filter_list (f := f) test).is_empty.not_bit).congr ?_
  intro i
  have eq (l : List A) : (series e l).isEmpty = l.isEmpty := by
    cases l with
    | nil => rfl
    | cons a l =>
      have := count_le_series e (a :: l)
      simp only [List.length_cons] at this
      cases h' : series e (a :: l) with
      | nil => rw [h', List.length_nil] at this; omega
      | cons => rfl
  rw [eq]
  apply congrArg (fun b ↦ [b])
  apply Bool.eq_iff_iff.mpr
  simp

variable {addr value : I → ℕ} {ones : I → List ℕ}

/-- A sparse memory read compares addresses by their canonical binary digits. -/
theorem present (h : Feasible x (fun i ↦ series Nat.bits (ones i)))
    (a : Feasible x (fun i ↦ (addr i).bits)) :
    Feasible x (fun i ↦ [decide (addr i ∈ ones i)]) := by
  let dom := fun v : (i : I) × {t // t ∈ ones i} ↦ pack (x v.1) v.2.val.bits
  have target := (id dom).fst.trans (a.reindex (fun v : (i : I) × {t // t ∈ ones i} ↦ v.1))
  refine (h.any_list (f := fun i t ↦ decide (t = addr i)) ((id dom).snd.bits_eq target)).congr ?_
  intro i
  apply congrArg (fun b ↦ [b])
  apply Bool.eq_iff_iff.mpr
  simp

/-- Simulate an actual sparse update, including suppression of a redundant set. -/
theorem write (h : Feasible x (fun i ↦ series Nat.bits (ones i)))
    (a : Feasible x (fun i ↦ (addr i).bits)) (v : Feasible x (fun i ↦ (value i).bits))
    (clean : ∀ i, (ones i).Nodup) :
    Feasible x (fun i ↦ series Nat.bits (writeOnes (ones i) (addr i) (value i))) := by
  let dom := fun z : (i : I) × {t // t ∈ ones i} ↦ pack (x z.1) z.2.val.bits
  have target := (id dom).fst.trans (a.reindex (fun z : (i : I) × {t // t ∈ ones i} ↦ z.1))
  have miss := ((id dom).snd.bits_eq target).not_bit
  have erased := h.filter_list (f := fun i t ↦ !decide (t = addr i)) miss
  have keep := (h.present a).select h (a.framed.append h)
  refine (v.odd.select keep erased).congr ?_
  intro i
  unfold writeOnes
  rcases Nat.mod_two_eq_zero_or_one (value i) with hv | hv
  · have eq : (fun t ↦ !decide (t = addr i)) = (fun t ↦ t != addr i) := by
      funext t
      apply Bool.eq_iff_iff.mpr
      simp
    simp [hv, (clean i).erase_eq_filter, eq]
  · by_cases hm : addr i ∈ ones i <;> simp [hv, hm, series]

end SpectralSoundness.Compute.Feasible

end
