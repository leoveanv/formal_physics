/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Basic.Real.Basic
import SpectralSoundness.Walk.Square
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
# Augmenting the square by co-support edges

There are two different counting conventions. The square has eight labels at every
vertex, even when some coincide or fix the vertex. Each additional co-support edge
counts only once, regardless of how many input rows contain its endpoints.

* `squareMultiplicity` counts the translations, unit shears and their inverses.
* `CoSupport.multiplicity` adds the distinct neighbors and pads with loops to degree `d`.
* `CoSupport.gap_le_energy` transfers `square_gap` to these integer weights. Reversing
  each forward move doubles its squared displacement; extra edges cannot reduce it.

The normalized kernel uses the row counts and the lower bound on holding multiplicity.
-/

public section

namespace SpectralSoundness.Walk

open Finset

/-- Padded square, indexed by the excess of the side length over two. -/
abbrev Vertex (m : ℕ) := ZMod (m + 2) × ZMod (m + 2)

/-- Count a permutation label and its inverse separately, even at a fixed point. -/
@[expose] def pairMultiplicity {V : Type*} [DecidableEq V] (p : V ≃ V) (x y : V) : ℕ :=
  (if p x = y then 1 else 0) + (if p y = x then 1 else 0)

variable {m D d : ℕ}

/-- The two unit translations and two unit shears, each with its reverse label. -/
@[expose] def squareMultiplicity (x y : Vertex m) : ℕ :=
  pairMultiplicity (Equiv.prodCongrLeft fun _ ↦ Equiv.addRight 1) x y +
  pairMultiplicity (Equiv.prodCongrRight fun _ ↦ Equiv.addRight 1) x y +
  pairMultiplicity (Equiv.prodCongrLeft Equiv.addRight) x y +
  pairMultiplicity (Equiv.prodCongrRight Equiv.addRight) x y

/-- The distinct other wires occurring with each wire, including empty neighborhoods
for unused vertices. The degree bound is independent of the padded square size. -/
structure CoSupport (m D : ℕ) where
  /-- Finite sets remove duplicate pairs before they are added to the walk. -/
  neighbors : Vertex m → Finset (Vertex m)
  /-- A wire is not counted among its own co-support neighbors. -/
  loopless : ∀ x, x ∉ neighbors x
  /-- Each unordered pair supplies one step in each direction. -/
  symm : ∀ x y, y ∈ neighbors x ↔ x ∈ neighbors y
  /-- The uniform degree bound used to choose the padding. -/
  card_le : ∀ x, (neighbors x).card ≤ D

-- The reverse label has one preimage, even when it coincides with the forward label.
private lemma sum_pairMultiplicity {V : Type*} [Fintype V] [DecidableEq V] (p : V ≃ V)
    (x : V) : ∑ y, pairMultiplicity p x y = 2 := by
  simp only [pairMultiplicity, sum_add_distrib, p.sum_comp (fun y ↦ if y = x then 1 else 0)]
  simp

private lemma sum_squareMultiplicity (x : Vertex m) : ∑ y, squareMultiplicity x y = 8 := by
  simp only [squareMultiplicity, sum_add_distrib, sum_pairMultiplicity]

-- Exchanging endpoints turns the reverse-label contribution into the forward one.
private lemma pair_energy {V : Type*} [Fintype V] [DecidableEq V] (p : V ≃ V) (f : V → ℝ) :
    ∑ x, ∑ y, (pairMultiplicity p x y : ℝ) * (f y - f x) ^ 2 =
      2 * ∑ x, (f (p x) - f x) ^ 2 := by
  simp only [pairMultiplicity, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul]
  rw [sum_comm (f := fun x y ↦ if p y = x then (f y - f x) ^ 2 else 0)]
  simp only [sum_ite_eq, mem_univ, ite_true, sub_sq_comm (f _) (f (p _)), two_mul]

-- The four forward displacements in the sealed gap have exactly two labelled copies.
private lemma square_gap_le_energy (f : Vertex m → ℝ) (hf : ∑ x, f x = 0) :
    (1 / 10000 : ℝ) * (∑ x, f x ^ 2) ≤
      (∑ x, ∑ y, (squareMultiplicity x y : ℝ) * (f y - f x) ^ 2) / 2 := by
  refine (square_gap m f hf).trans_eq ?_
  simp only [squareMultiplicity, Nat.cast_add, add_mul, sum_add_distrib, pair_energy, ← mul_add]
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rfl

namespace CoSupport

variable (s : CoSupport m D)

/-- Integer adjacency. The last summand is padding only; loops already contributed
by square labels are included in the eight and never discarded. -/
@[expose] def multiplicity (d : ℕ) (x y : Vertex m) : ℕ :=
  squareMultiplicity x y + (if y ∈ s.neighbors x then 1 else 0) +
    (if x = y then d - (8 + (s.neighbors x).card) else 0)

/-- Reversing a step preserves its full multiplicity, including the added edges. -/
theorem multiplicity_symm (d : ℕ) (x y : Vertex m) :
    s.multiplicity d x y = s.multiplicity d y x := by
  have hp (p : Vertex m ≃ Vertex m) : pairMultiplicity p x y = pairMultiplicity p y x :=
    Nat.add_comm _ _
  by_cases h : x = y
  · subst y
    rfl
  simp only [multiplicity, squareMultiplicity, hp, s.symm x y, h, Ne.symm h, ite_false]

/-- Padding completes each row to degree `d` despite the varying co-support degrees. -/
theorem sum_multiplicity (hd : 2 * (8 + D) ≤ d) (x : Vertex m) :
    ∑ y, s.multiplicity d x y = d := by
  simp only [multiplicity, sum_add_distrib, sum_squareMultiplicity,
    ← card_eq_sum_ite (subset_univ (s.neighbors x)), sum_ite_eq, mem_univ, ite_true]
  exact Nat.add_sub_of_le (by have := s.card_le x; omega)

/-- At least half the steps hold, already from padding alone. -/
theorem le_twice_multiplicity_self (hd : 2 * (8 + D) ≤ d) (x : Vertex m) :
    d ≤ 2 * s.multiplicity d x x := by
  simp only [multiplicity, s.loopless x, ite_false, ite_true]
  have := s.card_le x
  omega

/-- Each distinct co-support pair has a dedicated step, independently of the square. -/
theorem one_le_multiplicity_of_mem (d : ℕ) {x y : Vertex m} (h : y ∈ s.neighbors x) :
    1 ≤ s.multiplicity d x y := by
  simp only [multiplicity, h, ite_true]
  omega

/-- The unnormalized Laplacian gap survives adding co-support edges and padding loops. -/
theorem gap_le_energy (d : ℕ) (f : Vertex m → ℝ) (hf : ∑ x, f x = 0) :
    (1 / 10000 : ℝ) * (∑ x, f x ^ 2) ≤
      (∑ x, ∑ y, (s.multiplicity d x y : ℝ) * (f y - f x) ^ 2) / 2 := by
  refine (square_gap_le_energy f hf).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact Nat.cast_le.mpr (by unfold multiplicity; omega)

end CoSupport

end SpectralSoundness.Walk

end
