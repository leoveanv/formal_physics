/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Hamiltonian.EmbedProjector
public import SpectralSoundness.Hamiltonian.ProjectorEnsemble
import SpectralSoundness.Hamiltonian.EnergyBounds

/-!
# Commutation on disjoint site lists

A color can be measured jointly once the declared supports of its rows are disjoint.
For fixed endpoint words, at most one intermediate word contributes to a product of two
disjointly embedded matrices. Its entries are forced by the two idle-site identities.
The resulting entry is symmetric in the two factors, with no assumption on either matrix.

* `commute_embedOperator_of_disjoint` works with the ranges of arbitrary ordered injections.
* `commute_ensemble_of_disjoint` uses the finite supports in the ensemble's layout. It applies
  to both the original and the repeated ensemble.
-/

public section

namespace SpectralSoundness.Repetition

open Hamiltonian

variable {q : ℕ} {ι κ δ : Type} [Fintype κ] [DecidableEq κ]
    {p : ι ↪ κ} {r : δ ↪ κ}

open Classical in
-- Outside the union the endpoints must agree; on each support the other factor acts as one.
private theorem disjoint_mul_entry (A : QuditOperator q ι) (B : QuditOperator q δ)
    (hd : Disjoint (Set.range p) (Set.range r)) (x y : κ → Fin q) :
    (embedOperator p A * embedOperator r B) x y =
      if ∀ i, i ∉ Set.range p ∪ Set.range r → x i = y i then
        A (x ∘ p) (y ∘ p) * B (x ∘ r) (y ∘ r) else 0 := by
  classical
  -- The second factor fixes the first support and the first fixes everything outside it.
  let z := fun i ↦ if i ∈ Set.range p then y i else x i
  have hx : ∀ i, i ∉ Set.range p → x i = z i := fun _ hi ↦ (ite_eq_right hi).symm
  have hp : z ∘ p = y ∘ p := funext fun i ↦ ite_eq_left (Set.mem_range_self i)
  have hr : z ∘ r = x ∘ r := funext fun i ↦
    ite_eq_right (fun hi ↦ Set.disjoint_left.mp hd hi (Set.mem_range_self i))
  have hy : (∀ i, i ∉ Set.range r → z i = y i) ↔
      ∀ i, i ∉ Set.range p ∪ Set.range r → x i = y i := by
    constructor
    · intro h i hi
      exact (hx i (fun h' ↦ hi (.inl h'))).trans (h i (fun h' ↦ hi (.inr h')))
    · intro h i hi
      by_cases h' : i ∈ Set.range p
      · exact ite_eq_left h'
      · exact (hx i h').symm.trans (h i fun h'' ↦ h''.elim h' hi)
  rw [Matrix.mul_apply, Fintype.sum_eq_single z]
  · rw [embedOperator_entry, embedOperator_entry, ite_eq_left hx, hp, hr, mul_ite, mul_zero]
    exact ite_cond_congr (propext hy)
  · intro w hw
    rw [embedOperator_entry, embedOperator_entry]
    split
    · rename_i h₁
      split
      · rename_i h₂
        exfalso
        apply hw
        funext i
        by_cases hi : i ∈ Set.range p
        · exact (h₂ i (Set.disjoint_left.mp hd hi)).trans (ite_eq_left hi).symm
        · exact (h₁ i hi).symm.trans (hx i hi)
      · exact mul_zero _
    · exact zero_mul _

/-- Two ordered local operators commute after embedding whenever the ranges are disjoint.
The arities may differ and neither matrix needs to be a projector. -/
theorem commute_embedOperator_of_disjoint (A : QuditOperator q ι) (B : QuditOperator q δ)
    (hd : Disjoint (Set.range p) (Set.range r)) :
    Commute (embedOperator p A) (embedOperator r B) := by
  classical
  change embedOperator p A * embedOperator r B = embedOperator r B * embedOperator p A
  ext x y
  rw [disjoint_mul_entry A B hd, disjoint_mul_entry B A hd.symm]
  exact if_congr (by rw [Set.union_comm]) (mul_comm _ _) rfl

/-- Disjointness in the layout suffices for commutation of the two global rejection
projectors, without a separate algebraic promise about rows of a color. -/
theorem commute_ensemble_of_disjoint {n k g M : ℕ} (H : ProjectorEnsemble n q k g M)
    {i j : Fin M} (hd : Disjoint (Finset.univ.map (H.layout.wires i))
      (Finset.univ.map (H.layout.wires j))) :
    Commute (embedProjector (H.layout.wires i) (H.term i)).1
      (embedProjector (H.layout.wires j) (H.term j)).1 := by
  apply commute_embedOperator_of_disjoint (H.term i).1 (H.term j).1
  simpa only [Finset.coe_map, Finset.coe_univ, Set.image_univ] using Finset.disjoint_coe.mpr hd

end SpectralSoundness.Repetition

end
