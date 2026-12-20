/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Projection
import SpectralSoundness.State.Simultaneous

/-!
# Union bound for the component projection of one row

The failure of a tensor of pass projectors is charged to its individual factors on
the original, possibly entangled state. Exposing a coordinate moves all other coordinates
into the reference. In particular, a role test still sees the packets outside its
component as spectators, not as slots on which to impose further symmetry.

* `mass_one_sub_wireTensor_mul_le` writes the tensor as a product of single tests
  and applies the projective union bound.
* `loss_le_sum_blocks` applies this twice, first to the row's wires and then to
  the roles of each wire. The slot predicate is the one used by the physical checks.
-/

public section

namespace SpectralSoundness.Input

open State Packets Physical.Plan

section Tensor

variable {K : Type*} [Fintype K] [DecidableEq K] {D : K → Type*} [∀ i, DecidableEq (D i)]
    (T : ∀ i, Matrix (D i) (D i) ℂ)

-- Splitting off one coordinate leaves exactly a tensor of identities on its complement.
private theorem recoveryTest_piSplitAt (i : K) :
    recoveryTest (Equiv.piSplitAt i D) (T i) =
      wireTensor (fun j ↦ if j = i then T j else 1) := by
  ext x y
  rw [recoveryTest, Matrix.submatrix_apply, Matrix.kronecker_apply,
    ← wireTensor_one (A := fun j : {j // j ≠ i} ↦ D j.val), wireTensor_apply,
    wireTensor_apply, Fintype.prod_eq_mul_prod_subtype_ne _ i, ite_eq_left rfl]
  refine congrArg (T i (x i) (y i) * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
  rw [ite_eq_right j.property]
  rfl

variable [∀ i, Fintype (D i)]

-- The enumeration visits each factor once. A missing coordinate acts as the identity.
private theorem prod_recoveryTest_piSplitAt (l : List K) (hl : l.Nodup) :
    (l.map fun i ↦ recoveryTest (Equiv.piSplitAt i D) (T i)).prod =
      wireTensor (fun j ↦ if j ∈ l then T j else 1) := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, List.not_mem_nil, ite_false, wireTensor_one]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, recoveryTest_piSplitAt, ih hl, wireTensor_mul]
    refine congrArg wireTensor (funext fun j ↦ ?_)
    by_cases hj : j = i
    · subst j
      simp only [ite_true, hi, ite_false, Matrix.mul_one, List.mem_cons_self]
    · simp only [List.mem_cons, hj, false_or, ite_false, Matrix.one_mul]

/-- Sum the individual failure masses in their own coordinates. No independence
is needed: each local matrix acts on every choice of the other coordinates. -/
theorem mass_one_sub_wireTensor_mul_le {E : Type*} [Fintype E]
    (hT : ∀ i, IsStarProjection (T i)) (ψ : Matrix (∀ i, D i) E ℂ) :
    mass ((1 - wireTensor T) * ψ) ≤
      ∑ i, mass ((1 - T i) * fiber (Equiv.piSplitAt i D) ψ) := by
  have h := mass_one_sub_simultaneousProduct_mul_le
    (fun i ↦ isStarProjection_recoveryTest (Equiv.piSplitAt i D) (hT i)) ψ
  rw [simultaneousProduct, prod_recoveryTest_piSplitAt T _ (Finset.nodup_toList _)] at h
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, ← recoveryTest_one_sub,
    mass_recoveryTest_mul] at h
  exact h

end Tensor

-- A finset of slots and the corresponding predicate need not use the same enumeration.
-- Extensional equality of the predicates identifies the entire spectator-preserving test.
private theorem packetAcceptOn_subtype_eq {X F A : Type} [Fintype X] [DecidableEq X]
    [Fintype F] [DecidableEq F] [Fintype A] [DecidableEq A] (p q : X → Prop)
    [u : Fintype (Subtype p)] [v : Fintype (Subtype q)] (h : ∀ x, p x ↔ q x) :
    packetAcceptOn (Function.Embedding.subtype p) F A =
      packetAcceptOn (Function.Embedding.subtype q) F A := by
  have he : p = q := funext fun x ↦ propext (h x)
  subst q
  have huv : u = v := Subsingleton.elim _ _
  subst v
  rfl

variable {N G B g : ℕ} {F I E : Type} (p : Physical.Plan N G B g F I)
    [Fintype F] [DecidableEq F] (keep : Fin N → Finset (Fin N))

-- The decoder and the physical check use different descriptions of the very same slots.
private theorem componentAccept_eq_wireTensor (x : Fin N) :
    p.componentAccept keep x = wireTensor (fun _ : Fin (2 * G - 1) ↦
      packetAcceptOn (p.slotPorts (keep x) x) F (F → F)) := by
  unfold componentAccept
  refine congrArg wireTensor (funext fun _ ↦ ?_)
  exact packetAcceptOn_subtype_eq _ _ (p.mem_componentSlots keep x)

/-- A row pays only for failures of its own wire-role blocks. The sets of retained
sites may differ between wires, and packets off those sites are never tested. -/
theorem loss_le_sum_blocks [Fintype E] (i : I) (s : Finset (Fin N))
    (hs : ∀ x, x ∈ s ↔ x ∈ Set.range (p.row i).ports)
    (ψ : Matrix (Fin N → Fin p.dimension) E ℂ) :
    p.loss keep i ψ ≤ ∑ x ∈ s, ∑ j : Fin (2 * G - 1),
      mass ((1 - packetAcceptOn (p.slotPorts (keep x) x) F (F → F)) *
        p.blockFiber x j (p.regroupState ψ)) := by
  classical
  rw [loss_eq, rowPass]
  refine (mass_one_sub_wireTensor_mul_le _ ?_ _).trans ?_
  · intro x
    split
    · exact p.isStarProjection_componentAccept keep x
    · exact IsStarProjection.one _
  -- Outside the support the full cloud passes identically, even for malformed words.
  rw [← Finset.sum_subset (Finset.subset_univ s) ?_]
  · refine Finset.sum_le_sum fun x hx ↦ ?_
    rw [ite_eq_left ((hs x).mp hx), componentAccept_eq_wireTensor]
    exact mass_one_sub_wireTensor_mul_le _ (fun _ ↦ isStarProjection_packetAcceptOn _) _
  · intro x _ hx
    rw [ite_eq_right (mt (hs x).mpr hx), sub_self, Matrix.zero_mul]
    simp only [mass, Matrix.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero]

end SpectralSoundness.Input

end
