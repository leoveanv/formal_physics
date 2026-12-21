/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Boolean
import SpectralSoundness.Hamiltonian.EnergyBounds

/-!
# Basis columns of the majority network

We compute the full matrix of the reversible circuit used by the majority
measurement. For each NOT, controlled NOT and Toffoli,
the ordered embedding carries the local target update to the corresponding
work wire and leaves every other wire unchanged. The resulting single nonzero
entry selects the input column for the rest of the circuit.

* `result_matrix` iterates this selection over the initial column, the nested
  row and cell traversals, and the final output copy. It identifies the product
  with the action of `resultWord` without any initialization hypothesis.
-/

public section

namespace SpectralSoundness.Verifier.Vote

open History Matrix Compute
open scoped Matrix

variable {m d n : ℕ}

-- On active ports, injectivity commutes the single-wire update with restriction.
-- On idle ports, the embedded identity requires exactly the missing equalities.
private theorem toggle_entry (p : Fin n ↪ Fin d) (t : Fin n) (f : Work n → Work n)
    (u v : Work d) (b : Fin 2) (hf : f (v ∘ p) = toggle t b (v ∘ p)) :
    embedOperator p (Gate.classicalGate f) u v =
      if u = toggle (p t) b v then 1 else 0 := by
  have active : toggle (p t) b v ∘ p = f (v ∘ p) := by
    rw [hf]
    exact Function.update_comp_eq_of_injective v p.injective t (v (p t) + b)
  have idle (j : Fin d) (hj : j ∉ Set.range p) : toggle (p t) b v j = v j :=
    Function.update_of_ne (fun h ↦ hj ⟨t, h.symm⟩) _ _
  have split : ((∀ j, j ∉ Set.range p → u j = v j) ∧ u ∘ p = f (v ∘ p)) ↔
      u = toggle (p t) b v := by
    constructor
    · rintro ⟨hout, hin⟩
      funext j
      by_cases hj : j ∈ Set.range p
      · obtain ⟨i, rfl⟩ := hj
        exact congrFun (hin.trans active.symm) i
      · exact (hout j hj).trans (idle j hj).symm
    · rintro rfl
      exact ⟨idle, active⟩
  simp only [Hamiltonian.embedOperator_entry, Gate.classicalGate, Matrix.of_apply, ← ite_and, split]

-- The sole port is the target of NOT; the other gates use the last port.
private theorem flip_entry {t : Fin d} {v : Work d} (u : Work d) :
    (flip t).matrix u v = if u = flipWord t v then 1 else 0 := by
  apply toggle_entry (n := 1) (flip t).ports 0 (fun z i ↦ z i + 1) u v 1
  funext i
  rw [Subsingleton.elim i 0, toggle, Function.update_self]

private theorem add_bit_entry {a t : Fin d} {h : a ≠ t} {v : Work d} (u : Work d) :
    (addBit a t h).matrix u v = if u = addWord a t v then 1 else 0 := by
  apply toggle_entry (n := 2) (addBit a t h).ports 1 Gate.controlledAction u v (v a)
  funext i
  rw [Gate.controlledAction, toggle, Function.update_apply]
  rfl

private theorem add_product_entry {a b t : Fin d} {ab : a ≠ b} {ha : a ≠ t} {hb : b ≠ t}
    {v : Work d} (u : Work d) :
    (addProduct a b t ab ha hb).matrix u v = if u = productWord a b t v then 1 else 0 := by
  apply toggle_entry (n := 3) (addProduct a b t ab ha hb).ports 2 Gate.toffoliAction u v
    (v a * v b)
  funext i
  rw [Gate.toffoliAction, toggle, Function.update_apply]
  rfl

-- The first gate selects a single column of the remaining product.
private theorem product_cons {g : Step d} {v w : Work d}
    (h : ∀ x, g.matrix x v = if x = w then 1 else 0) (gs : List (Step d)) (u : Work d) :
    product (g :: gs) u v = product gs u w := by
  simp only [product, Matrix.mul_apply, h, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq']

-- Each block can hand its updated word directly to an arbitrary remaining circuit.
private theorem product_blocks {α : Type} (block : α → List (Step d))
    (step : α → Work d → Work d)
    (h : ∀ i gs u v, product (block i ++ gs) u v = product gs u (step i v))
    (is : List α) (gs : List (Step d)) (u v : Work d) :
    product (is.flatMap block ++ gs) u v =
      product gs u (is.foldl (fun w i ↦ step i w) v) := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons, List.append_assoc, h, ih, List.foldl_cons]

private theorem product_update (q : Fin d) (i j : Fin m) (gs : List (Step (size m d)))
    (u v : Work (size m d)) :
    product (update q i j ++ gs) u v = product gs u (updateWord q i j v) := by
  simp only [update, List.cons_append, List.nil_append]
  rw [product_cons add_bit_entry, product_cons add_product_entry, product_cons add_product_entry]
  rfl

-- The two nested block traversals have the same row-major order as the Boolean folds.
private theorem product_interior (m : ℕ) (q : Fin d) (gs : List (Step (size m d)))
    (u v : Work (size m d)) :
    product (interior m q ++ gs) u v =
      product gs u ((List.finRange m).foldl (fun w i ↦
        (List.finRange m).foldl (fun z j ↦ updateWord q i j z) w) v) := by
  unfold interior
  apply product_blocks
  intro i
  exact product_blocks (update q i) (updateWord q i) (product_update q i) (List.finRange m)

/-- Each column of the majority network is the basis vector of its updated word,
even if the scratch bits and the designated output start nonzero. -/
theorem result_matrix {m d : ℕ} (hm : 0 < m) (q : Fin d)
    (u v : Work (size m d)) :
    product (gates m hm q) u v = if u = resultWord m hm q v then 1 else 0 := by
  have base (i : Fin (m + 1)) (gs : List (Step (size m d))) (x y : Work (size m d)) :
      product ([flip (cell d i 0)] ++ gs) x y = product gs x (flipWord (cell d i 0) y) :=
    product_cons flip_entry gs x
  rw [gates, List.append_assoc, List.map_eq_flatMap, product_blocks _ _ base,
    product_interior, product_cons add_bit_entry, product, Matrix.one_apply]
  rfl

end SpectralSoundness.Verifier.Vote

end
