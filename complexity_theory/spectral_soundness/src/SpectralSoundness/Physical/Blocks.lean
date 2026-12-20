/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Plan
public import SpectralSoundness.Packets.Honest

/-!
# Single blocks of a joint packet state

Each source has its own slot type. To inspect one role of one source, retain all other
coordinates as reference columns rather than assuming an uncorrelated state. The same
argument applies first to the source product, then to the role product.

* `wireTensor_mul_eq_iff_fiber` characterizes joint acceptance by single-coordinate tests.
* `mass_one_sub_mul_fiber_le` charges a single failure to failure of the product.
* `blockFiber` exposes one whole wire-role word, without discarding any packet.
* `uniformClouds` independently places all blocks, preserving the norm of joint input data.
-/

public section

namespace SpectralSoundness.Physical.Plan

open State Packets
open scoped Matrix

section Tensor

variable {K : Type*} [Fintype K] [DecidableEq K] {D : K → Type*} [∀ i, Fintype (D i)]
  {T : ∀ i, Matrix (D i) (D i) ℂ} {E : Type*}

/-- The product of projections on disjoint factors is an orthogonal projection. -/
theorem isStarProjection_wireTensor (hT : ∀ i, IsStarProjection (T i)) :
    IsStarProjection (wireTensor T) := by
  constructor
  · rw [IsIdempotentElem, wireTensor_mul, funext fun i ↦ (hT i).isIdempotentElem.eq]
  · rw [IsSelfAdjoint, wireTensor_star, funext fun i ↦ (hT i).isSelfAdjoint.star_eq]

variable [∀ i, DecidableEq (D i)]

-- A mismatch at any spectator makes both sides zero. Otherwise exactly one factor remains.
omit [∀ i, Fintype (D i)] in
private theorem wireTensor_single (T : ∀ i, Matrix (D i) (D i) ℂ) (i : K) :
    wireTensor (fun j ↦ if j = i then T j else 1) =
      recoveryTest (Equiv.piSplitAt i D) (T i) := by
  ext x y
  rw [wireTensor_apply, recoveryTest, Matrix.submatrix_apply, Matrix.kronecker_apply,
    Matrix.one_apply]
  by_cases h : (Equiv.piSplitAt i D x).2 = (Equiv.piSplitAt i D y).2
  · rw [ite_eq_left h, mul_one, Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [ite_eq_left rfl]
      rfl
    · intro j _ hj
      rw [ite_eq_right hj, show x j = y j from congrFun h ⟨j, hj⟩, Matrix.one_apply_eq]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h, mul_zero, Finset.prod_eq_zero (Finset.mem_univ j.val) ?_]
    rw [ite_eq_right j.property]
    exact Matrix.one_apply_ne hj

-- Placing one operator on the full product is equivalent to acting on the exposed row.
private theorem single_mul_eq_iff (T : ∀ i, Matrix (D i) (D i) ℂ) (i : K)
    (ψ : Matrix (∀ k, D k) E ℂ) :
    wireTensor (fun j ↦ if j = i then T j else 1) * ψ = ψ ↔
      T i * fiber (Equiv.piSplitAt i D) ψ = fiber (Equiv.piSplitAt i D) ψ := by
  let e := Equiv.piSplitAt i D
  have hinj : Function.Injective (fiber e (E := E)) := by
    intro M N h
    ext x r
    obtain ⟨⟨b, g⟩, rfl⟩ := e.symm.surjective x
    exact congrArg (fun m ↦ m b (g, r)) h
  rw [wireTensor_single, ← hinj.eq_iff]
  have hmul : fiber e (recoveryTest e (T i) * ψ) = T i * fiber e ψ :=
    recoverWithReference_recoveryTest_mul e (T i) ψ
  rw [hmul]

omit [∀ i, DecidableEq (D i)] in
/-- A joint state passes the product exactly when each individual projection fixes
the corresponding fiber. All other wires remain in the reference for that test. -/
theorem wireTensor_mul_eq_iff_fiber (hT : ∀ i, IsStarProjection (T i))
    (ψ : Matrix (∀ k, D k) E ℂ) :
    wireTensor T * ψ = ψ ↔
      ∀ i, T i * fiber (Equiv.piSplitAt i D) ψ = fiber (Equiv.piSplitAt i D) ψ := by
  classical
  simp_rw [← single_mul_eq_iff T]
  constructor
  · intro h i
    have hmul (j : K) : (if j = i then T j else 1) * T j = T j := by
      split
      · exact (hT j).isIdempotentElem
      · exact Matrix.one_mul _
    rw [← h, ← Matrix.mul_assoc, wireTensor_mul, funext hmul]
  · intro h
    -- Insert each imposed constraint once. The empty product is the full identity.
    suffices ∀ s : Finset K, wireTensor (fun j ↦ if j ∈ s then T j else 1) * ψ = ψ by
      simpa only [Finset.mem_univ, ite_true] using this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, ite_false, wireTensor_one, Matrix.one_mul]
    | @insert i s hi ih =>
      have hmul (j : K) : (if j = i then T j else 1) * (if j ∈ s then T j else 1) =
          if j ∈ insert i s then T j else 1 := by
        by_cases hj : j = i
        · subst j
          rw [ite_eq_left rfl, ite_eq_right hi, Matrix.mul_one,
            ite_eq_left (Finset.mem_insert_self _ _)]
        · simp only [Finset.mem_insert, hj, false_or, ite_false, Matrix.one_mul]
      rw [← funext hmul, ← wireTensor_mul, Matrix.mul_assoc, ih, h i]

/-- If the accepted branch passes a test on exposed rows, the failure of that test
on the entire input can only come from the rejected branch. -/
theorem mass_reject_fiber_le {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype Z] [Fintype E] (e : X ≃ Y × Z) (ψ : Matrix X E ℂ)
    {P : Matrix X X ℂ} {Q : Matrix Y Y ℂ} (hQ : IsStarProjection Q)
    (hfix : Q * fiber e (P * ψ) = fiber e (P * ψ)) :
    mass ((1 - Q) * fiber e ψ) ≤ mass ((1 - P) * ψ) := by
  have hsub : fiber e ((1 - P) * ψ) = fiber e ψ - fiber e (P * ψ) := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    rfl
  have h := mass_project_le hQ.one_sub (fiber e ((1 - P) * ψ))
  rw [mass_fiber, hsub, Matrix.mul_sub, Matrix.sub_mul (1 : Matrix Y Y ℂ) Q
    (fiber e (P * ψ)), Matrix.one_mul, hfix, sub_self, sub_zero] at h
  exact h

/-- A single failed factor costs no more mass than rejection of the full product.
Only the rejected branch can contribute, and taking a projection contracts it. -/
theorem mass_one_sub_mul_fiber_le [Fintype E] (hT : ∀ i, IsStarProjection (T i))
    (i : K) (ψ : Matrix (∀ k, D k) E ℂ) :
    mass ((1 - T i) * fiber (Equiv.piSplitAt i D) ψ) ≤ mass ((1 - wireTensor T) * ψ) := by
  apply mass_reject_fiber_le _ _ (hT i)
  exact (wireTensor_mul_eq_iff_fiber hT (wireTensor T * ψ)).mp
    (by rw [← Matrix.mul_assoc, (isStarProjection_wireTensor hT).isIdempotentElem.eq]) i

end Tensor

variable {N G B g : ℕ} {F I E : Type} (p : Plan N G B g F I)

/-- Coordinates retained while inspecting role j of source x. The other roles of x,
the other sources and the incoming reference are three distinct spectator registers. -/
abbrev BlockReference (x : Fin N) (j : Fin (2 * G - 1)) (E : Type) :=
  ({r // r ≠ j} → CloudSlots p.count x → F × (F → F)) ×
    ((∀ y : {y // y ≠ x}, p.Cloud y) × E)

/-- Reinterpret one whole wire-role block as the physical register. -/
@[expose] def blockFiber (x : Fin N) (j : Fin (2 * G - 1))
    (ψ : Matrix (∀ y, p.Cloud y) E ℂ) :
    Matrix (CloudSlots p.count x → F × (F → F)) (p.BlockReference x j E) ℂ :=
  fiber (Equiv.funSplitAt j _) (fiber (Equiv.piSplitAt x p.Cloud) ψ)

/-- Exposing a block is norm preserving, even on a subnormalized branch. -/
theorem mass_blockFiber [Fintype F] [DecidableEq F] [Fintype E] (x : Fin N)
    (j : Fin (2 * G - 1)) (ψ : Matrix (∀ y, p.Cloud y) E ℂ) :
    mass (p.blockFiber x j ψ) = mass ψ := by
  rw [blockFiber, mass_fiber, mass_fiber]

variable [Fintype F] [DecidableEq F]

/-- Place labeled payload tables coherently and independently across sources and roles.
The columns index joint payload assignments, not separate input states. -/
@[expose] noncomputable def uniformClouds :
    Matrix (∀ x, p.Cloud x) (Fin N → Fin (2 * G - 1) → F → F → F) ℂ :=
  wireTensor fun x ↦ uniformBlocks (fun _ : Fin (2 * G - 1) ↦ CloudSlots p.count x) F (F → F)

/-- Row sums guarantee exactly one slot per label in each honest placement. -/
theorem uniformClouds_conjTranspose_mul_self : p.uniformCloudsᴴ * p.uniformClouds = 1 := by
  apply wireTensor_isometry
  intro x
  apply uniformBlocks_conjTranspose_mul_self
  intro j
  rw [card_cloudSlots p.count p.rowSum, Fintype.card_congr p.index, Fintype.card_fin]

end SpectralSoundness.Physical.Plan

end
