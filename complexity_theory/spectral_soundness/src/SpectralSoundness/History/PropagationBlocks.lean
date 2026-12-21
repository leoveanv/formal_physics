/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.History.Catalog
public import SpectralSoundness.Hamiltonian.EnergyBounds

/-!
# Spectator blocks of a work and clock operator

A propagation test has two sets of active ports and two sets of spectators.
Reindexing the physical basis by these four pieces lets us evaluate it without
factoring the state. In particular there is no restriction on the other clock bits.

* `fill` inserts an active word alongside a fixed assignment of all spectator bits.
* `embed_action` recovers the action of an embedded work gate on each such slice.
* `paired_expectation` groups the joint quadratic form by both spectator assignments.
-/

@[expose] public section

namespace SpectralSoundness.History.Propagation

open Hamiltonian Matrix Finset

variable {a b D T : ℕ}

/-- A basis word on the physical wires omitted from a placement. -/
abbrev Rest (g : Fin a ↪ Fin D) := {j // j ∉ Set.range g} → Fin 2

/-- Fill the declared ports in their given order and the remaining wires from a spectator word. -/
noncomputable def fill (g : Fin a ↪ Fin D) (x : Work a) (c : Rest g) : Work D :=
  (wireBasis g).symm (x, c)

/-- Restriction reads exactly the supplied active word. -/
theorem fill_active (g : Fin a ↪ Fin D) (x : Work a) (c : Rest g) :
    fill g x c ∘ g = x :=
  congrArg Prod.fst ((wireBasis g).apply_symm_apply (x, c))

/-- The selected active word does not affect a spectator wire. -/
theorem fill_rest (g : Fin a ↪ Fin D) (x : Work a) (c : Rest g)
    (j : Fin D) (hj : j ∉ Set.range g) :
    fill g x c j = c ⟨j, hj⟩ :=
  congrFun (congrArg Prod.snd ((wireBasis g).apply_symm_apply (x, c))) ⟨j, hj⟩

-- The equality test in the embedded matrix is exactly equality of spectator words.
private theorem outside (g : Fin a ↪ Fin D) (x y : Work a) (c d : Rest g) :
    (∀ j, j ∉ Set.range g → fill g x c j = fill g y d j) ↔ c = d := by
  constructor
  · intro h
    funext j
    rw [← fill_rest g x c j j.property, ← fill_rest g y d j j.property]
    exact h _ j.property
  · rintro rfl j hj
    rw [fill_rest g x c j hj, fill_rest g y c j hj]

-- A single reindexing lemma handles both the work action and the full physical test.
private theorem block_action {A B I : Type} [Fintype A] [Finite B] [Fintype I]
    [DecidableEq B] (e : A × B ≃ I) (M : Matrix A A ℂ) (H : Matrix I I ℂ)
    (entry : ∀ x y c d, H (e (x, c)) (e (y, d)) = if c = d then M x y else 0)
    (v : I → ℂ) (x : A) (c : B) :
    (H *ᵥ v) (e (x, c)) = (M *ᵥ fun y ↦ v (e (y, c))) x := by
  let _ := Fintype.ofFinite B
  unfold mulVec dotProduct
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [entry, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

/-- At fixed spectator bits the full work gate acts as its local matrix. -/
theorem embed_action (g : Fin a ↪ Fin D) (U : QuditOperator 2 (Fin a))
    (v : Work D → ℂ) (x : Work a) (c : Rest g) :
    (embedOperator g U *ᵥ v) (fill g x c) = (U *ᵥ fun y ↦ v (fill g y c)) x := by
  refine block_action (wireBasis g).symm U (embedOperator g U) ?_ v x c
  intro i j k l
  change embedOperator g U (fill g i k) (fill g j l) = _
  rw [embedOperator_entry]
  simp only [outside, fill_active]

variable (g : Fin a ↪ Fin D) (s : Fin b ↪ Fin T)

/-- Regroup the local work and clock words, then restore both sets of spectator bits. -/
noncomputable def paired :
    Work (a + b) × (Rest g × Rest s) ≃ Work (D + T) :=
  (((Fin.appendEquiv a b).symm.prodCongr (Equiv.refl _)).trans
    (Equiv.prodProdProdComm _ _ _ _)).trans
    (((wireBasis g).symm.prodCongr (wireBasis s).symm).trans (Fin.appendEquiv D T))

/-- The same spectator bits can be used for either endpoint of the residual. -/
theorem paired_append (x : Work a) (z : Work b) (c : Rest g) (d : Rest s) :
    paired g s (Fin.append x z, (c, d)) = Fin.append (fill g x c) (fill s z d) := by
  change paired g s (Fin.appendEquiv a b (x, z), (c, d)) = _
  simp only [paired, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.symm_apply_apply]
  rfl

variable (p : Fin (a + b) ↪ Fin (D + T))
    (work : ∀ j, p (Fin.castAdd b j) = Fin.castAdd T (g j))
    (clock : ∀ j, p (Fin.natAdd a j) = Fin.natAdd D (s j))

include work clock

-- The two kinds of omitted wire are disjoint, including if either set is empty.
private theorem append_outside (x y : Work D) (z w : Work T) :
    (∀ j, j ∉ Set.range p → Fin.append x z j = Fin.append y w j) ↔
      (∀ j, j ∉ Set.range g → x j = y j) ∧ (∀ j, j ∉ Set.range s → z j = w j) := by
  constructor
  · intro h
    constructor
    · intro j hj
      have off : Fin.castAdd T j ∉ Set.range p := by
        rintro ⟨k, hk⟩
        induction k using Fin.addCases with
        | left i => exact hj ⟨i, Fin.castAdd_inj.mp ((work i).symm.trans hk)⟩
        | right i =>
          rw [clock, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at hk
          omega
      simpa only [Fin.append_left] using h _ off
    · intro j hj
      have off : Fin.natAdd D j ∉ Set.range p := by
        rintro ⟨k, hk⟩
        induction k using Fin.addCases with
        | left i =>
          rw [work, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at hk
          omega
        | right i => exact hj ⟨i, (Fin.natAdd_inj D).mp ((clock i).symm.trans hk)⟩
      simpa only [Fin.append_right] using h _ off
  · rintro ⟨hg, hs⟩ j
    induction j using Fin.addCases with
    | left i =>
      intro hi
      rw [Fin.append_left, Fin.append_left]
      exact hg i (by rintro ⟨k, rfl⟩; exact hi ⟨_, work k⟩)
    | right i =>
      intro hi
      rw [Fin.append_right, Fin.append_right]
      exact hs i (by rintro ⟨k, rfl⟩; exact hi ⟨_, clock k⟩)

-- The local matrix reads the active word in work-first order.
private theorem paired_active (x : Work (a + b)) (c : Rest g × Rest s) :
    paired g s (x, c) ∘ p = x := by
  obtain ⟨⟨y, z⟩, rfl⟩ := (Fin.appendEquiv a b).surjective x
  change paired g s (Fin.append y z, (c.1, c.2)) ∘ p = Fin.append y z
  rw [paired_append]
  funext j
  induction j using Fin.addCases with
  | left i =>
    rw [Function.comp_apply, work, Fin.append_left, Fin.append_left]
    exact congrFun (fill_active g y c.1) i
  | right i =>
    rw [Function.comp_apply, clock, Fin.append_right, Fin.append_right]
    exact congrFun (fill_active s z c.2) i

private theorem paired_entry (M : QuditOperator 2 (Fin (a + b)))
    (x y : Work (a + b)) (c d : Rest g × Rest s) :
    embedOperator p M (paired g s (x, c)) (paired g s (y, d)) =
      if c = d then M x y else 0 := by
  rw [embedOperator_entry, paired_active g s p work clock, paired_active g s p work clock]
  obtain ⟨⟨u, z⟩, rfl⟩ := (Fin.appendEquiv a b).surjective x
  obtain ⟨⟨v, w⟩, rfl⟩ := (Fin.appendEquiv a b).surjective y
  have eq (i : Work a) (j : Work b) (k : Rest g × Rest s) :
      paired g s (Fin.appendEquiv a b (i, j), k) =
        Fin.append (fill g i k.1) (fill s j k.2) := paired_append ..
  simp only [eq, append_outside g s p work clock, outside, ← Prod.ext_iff]

/-- The embedded quadratic form is a sum of local forms, one per spectator pair. -/
theorem paired_expectation (M : QuditOperator 2 (Fin (a + b))) (v : Work (D + T) → ℂ) :
    (star v ⬝ᵥ embedOperator p M *ᵥ v).re =
      ∑ d : Rest s, ∑ c : Rest g,
        let u := fun x ↦ v (paired g s (x, (c, d)))
        (star u ⬝ᵥ M *ᵥ u).re := by
  unfold dotProduct
  rw [← (paired g s).sum_comp, Fintype.sum_prod_type_right,
    Fintype.sum_prod_type_right, Complex.re_sum]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun c _ ↦ congrArg Complex.re (sum_congr rfl fun x _ ↦ ?_)
  rw [block_action _ _ _ (paired_entry g s p work clock M)]
  rfl

end SpectralSoundness.History.Propagation

end
