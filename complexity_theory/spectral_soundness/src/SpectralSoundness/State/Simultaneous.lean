/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.State.Projection
import SpectralSoundness.Proofs.Reserve.Joint

/-!
# Simultaneous tests on one register

A symmetry check takes a product of pass projections. A color check instead starts with
row rejects and complements the product of their passes. The product uses one enumeration
of the finite index type, without requiring an order or commutativity to define it.

* `simultaneousProduct_mul_eq_iff` identifies the common fixed space for compatible tests.
* `mul_simultaneousReject` shows that one constituent failure forces joint rejection.
* `simultaneousReject_mul_eq_zero_iff` gives the common kernel on a state with reference.
* `mass_simultaneousReject_mul_le` charges the union to the sum of the individual costs.
  Splitting the difference into orthogonal branches even works for ordered products.
-/

public section

namespace SpectralSoundness.State

variable {X J R : Type*} [Fintype X] [DecidableEq X] [Fintype J]

/-- Product of pass operators, with the empty product acting as identity. -/
@[expose] noncomputable def simultaneousProduct (A : J → Matrix X X ℂ) : Matrix X X ℂ :=
  (Finset.univ.toList.map A).prod

/-- One check for the union of the failures. A zero reject contributes an identity factor. -/
@[expose] noncomputable def simultaneousReject (P : J → Matrix X X ℂ) : Matrix X X ℂ :=
  1 - simultaneousProduct fun j ↦ 1 - P j

variable {A P : J → Matrix X X ℂ}

-- All bits set in the joint measurement select the factors themselves, not their complements.
private theorem simultaneousProduct_eq_joint [DecidableEq J] (A : J → Matrix X X ℂ) :
    simultaneousProduct A = Reserve.joint A Finset.univ.toList Finset.univ := by
  simp only [simultaneousProduct, Reserve.joint, Finset.mem_univ, ite_true]

/-- An operation compatible with all the factors respects the product. -/
theorem commute_simultaneousProduct {B : Matrix X X ℂ} (h : ∀ j, Commute B (A j)) :
    Commute B (simultaneousProduct A) := by
  classical
  rw [simultaneousProduct_eq_joint]
  exact Reserve.commute_joint h _ _

/-- Compatible pass events have a projective intersection. -/
theorem isStarProjection_simultaneousProduct (hA : ∀ j, IsStarProjection (A j))
    (hc : ∀ i j, Commute (A i) (A j)) : IsStarProjection (simultaneousProduct A) := by
  classical
  rw [simultaneousProduct_eq_joint]
  exact Reserve.isStarProjection_joint hA hc _ _

/-- A single compatible factor fixes the joint output, regardless of the other factors'
projectivity or mutual commutation. -/
theorem mul_simultaneousProduct (j : J) (hj : IsStarProjection (A j))
    (hc : ∀ i, Commute (A j) (A i)) : A j * simultaneousProduct A = simultaneousProduct A := by
  classical
  rw [simultaneousProduct_eq_joint, Reserve.mul_joint (Finset.mem_toList.mpr (Finset.mem_univ j))
    hj hc, ite_eq_left (Finset.mem_univ j)]

/-- For completeness, passing each test is sufficient even before proving compatibility. -/
theorem simultaneousProduct_mul_eq_of_forall {ψ : Matrix X R ℂ} (hψ : ∀ j, A j * ψ = ψ) :
    simultaneousProduct A * ψ = ψ := by
  unfold simultaneousProduct
  induction (Finset.univ : Finset J).toList with
  | nil => exact Matrix.one_mul _
  | cons j l ih => rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, ih, hψ]

/-- The product accepts precisely the common fixed space, column by column. -/
theorem simultaneousProduct_mul_eq_iff (hA : ∀ j, IsStarProjection (A j))
    (hc : ∀ i j, Commute (A i) (A j)) (ψ : Matrix X R ℂ) :
    simultaneousProduct A * ψ = ψ ↔ ∀ j, A j * ψ = ψ := by
  refine ⟨fun h j ↦ ?_, simultaneousProduct_mul_eq_of_forall⟩
  rw [← h, ← Matrix.mul_assoc, mul_simultaneousProduct j (hA j) (hc j)]

/-- Complementing the intersection gives an orthogonal reject projector. -/
theorem isStarProjection_simultaneousReject (hP : ∀ j, IsStarProjection (P j))
    (hc : ∀ i j, Commute (P i) (P j)) : IsStarProjection (simultaneousReject P) := by
  apply IsStarProjection.one_sub
  exact isStarProjection_simultaneousProduct (fun j ↦ (hP j).one_sub) fun i j ↦
    (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc i j))

/-- A row can detect its whole failure even after the joint rejection is applied. -/
theorem mul_simultaneousReject (j : J) (hj : IsStarProjection (P j))
    (hc : ∀ i, Commute (P j) (P i)) : P j * simultaneousReject P = P j := by
  have h := mul_simultaneousProduct (A := fun i ↦ 1 - P i) j hj.one_sub fun i ↦
    (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc i))
  rw [sub_mul, one_mul, sub_eq_self] at h
  rw [simultaneousReject, mul_sub, mul_one, h, sub_zero]

/-- If every individual rejection vanishes then the joint check also vanishes. -/
theorem simultaneousReject_mul_eq_zero_of_forall {ψ : Matrix X R ℂ}
    (hψ : ∀ j, P j * ψ = 0) : simultaneousReject P * ψ = 0 := by
  rw [simultaneousReject, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm]
  apply simultaneousProduct_mul_eq_of_forall
  intro j
  rw [Matrix.sub_mul, Matrix.one_mul, hψ, sub_zero]

/-- The kernel of a simultaneous check is exactly the intersection of the row kernels. -/
theorem simultaneousReject_mul_eq_zero_iff (hP : ∀ j, IsStarProjection (P j))
    (hc : ∀ i j, Commute (P i) (P j)) (ψ : Matrix X R ℂ) :
    simultaneousReject P * ψ = 0 ↔ ∀ j, P j * ψ = 0 := by
  refine ⟨fun h j ↦ ?_, simultaneousReject_mul_eq_zero_of_forall⟩
  rw [← mul_simultaneousReject j (hP j) (hc j), Matrix.mul_assoc, h, Matrix.mul_zero]

variable [Fintype R]

/-- The failure cost of one row is paid by the full check, with no row-count factor. -/
theorem mass_mul_le_simultaneousReject (j : J) (hj : IsStarProjection (P j))
    (hc : ∀ i, Commute (P j) (P i)) (ψ : Matrix X R ℂ) :
    mass (P j * ψ) ≤ mass (simultaneousReject P * ψ) := by
  simpa only [← Matrix.mul_assoc, mul_simultaneousReject j hj hc] using
    mass_project_le hj (simultaneousReject P * ψ)

/-- The two branches of any orthogonal projection exhaust the input mass. -/
theorem mass_mul_add_mass_one_sub_mul {B : Matrix X X ℂ} (hB : IsStarProjection B)
    (ψ : Matrix X R ℂ) : mass (B * ψ) + mass ((1 - B) * ψ) = mass ψ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Reserve.mass_project ψ hB, Reserve.mass_project ψ hB.one_sub,
    Reserve.mass_eq_trace, Reserve.moment, Reserve.moment, ← Matrix.trace_add,
    ← Matrix.add_mul, ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]

-- The first factor splits the difference into its own failure and the part of the tail
-- difference surviving that factor. Contractivity suffices for the latter.
private theorem mass_one_sub_mul_le {B : Matrix X X ℂ} (hB : IsStarProjection B)
    (T : Matrix X X ℂ) (ψ : Matrix X R ℂ) :
    mass ((1 - B * T) * ψ) ≤ mass ((1 - B) * ψ) + mass ((1 - T) * ψ) := by
  have hf : (1 - B) * (1 - B * T) = 1 - B := by
    rw [mul_sub, mul_one, ← mul_assoc, hB.one_sub_mul_self, zero_mul, sub_zero]
  have hs : B * (1 - B * T) = B * (1 - T) := by
    rw [mul_sub, ← mul_assoc, hB.isIdempotentElem.eq, mul_sub]
  rw [← mass_mul_add_mass_one_sub_mul hB.one_sub, sub_sub_cancel,
    ← Matrix.mul_assoc, hf, ← Matrix.mul_assoc B, hs, Matrix.mul_assoc B]
  exact add_le_add le_rfl (mass_project_le hB _)

/-- Union bound in pass notation, suitable for products of symmetry projectors. -/
theorem mass_one_sub_simultaneousProduct_mul_le (hA : ∀ j, IsStarProjection (A j))
    (ψ : Matrix X R ℂ) :
    mass ((1 - simultaneousProduct A) * ψ) ≤ ∑ j, mass ((1 - A j) * ψ) := by
  rw [simultaneousProduct, ← Finset.sum_map_toList]
  induction (Finset.univ : Finset J).toList with
  | nil => simp [mass]
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
    exact (mass_one_sub_mul_le (hA j) _ ψ).trans (add_le_add le_rfl ih)

/-- Joint rejection costs at most the sum of the individual rejection masses. -/
theorem mass_simultaneousReject_mul_le (hP : ∀ j, IsStarProjection (P j)) (ψ : Matrix X R ℂ) :
    mass (simultaneousReject P * ψ) ≤ ∑ j, mass (P j * ψ) := by
  simpa only [simultaneousReject, sub_sub_cancel] using
    mass_one_sub_simultaneousProduct_mul_le (A := fun j ↦ 1 - P j) (fun j ↦ (hP j).one_sub) ψ

end SpectralSoundness.State

end
