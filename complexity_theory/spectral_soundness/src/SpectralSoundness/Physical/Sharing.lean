/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Copies
public import SpectralSoundness.ShareCode.Isometry
public import SpectralSoundness.State.Tensor
public import SpectralSoundness.State.Validity

/-!
# Sharing all qubits and exposing one ordered subsystem

Each qubit is included in the field alphabet and then encoded at all role nodes.
The tensor product is over the qubits, not over the state amplitudes. Fixing the
shares of the other qubits contracts a possibly entangled state against their
encoder rows. Its remaining logical amplitudes need not form a product.

* `shared_ne_zero` uses the isometry of each local map. `shared_eq_prod` spells out
  the independent copies, with a coherent sum over the full input word in each.
* `shared_eq_sum` separates the active encoders from the `spectatorSlice`.
* `shared_eq_recovered` evaluates the active factors in threshold recovery coordinates.
  The logical row lies in the qubit image, and each recovered garbage string is paired
  with the untouched string of omitted evaluations.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open Hamiltonian ShareCode State
open scoped Matrix

/-- A rectangular isometry cannot erase a nonzero witness. -/
theorem mulVec_ne_zero_of_isometry {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    {U : Matrix Y X ℂ} (hU : Uᴴ * U = 1) {v : X → ℂ} (hv : v ≠ 0) : U *ᵥ v ≠ 0 := by
  intro h
  apply hv
  rw [← Matrix.one_mulVec v, ← hU, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

variable {N G B g : ℕ} {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    (p : Plan N G B g F I)

/-- A single input bit selects the column of its legal field symbol. -/
noncomputable def qubitEncoder : Matrix (Fin (2 * G - 1) → F) (Fin 2) ℂ :=
  encoder p.slope * basisInclusion p.qubit

/-- The basis inclusion changes only the secret, not the polynomial distribution. -/
theorem qubitEncoder_apply (y : Fin (2 * G - 1) → F) (s : Fin 2) :
    p.qubitEncoder y s = encoder p.slope y (p.qubit s) := by
  rw [qubitEncoder, mul_basisInclusion]
  rfl

/-- Both the basis inclusion and the polynomial sharing preserve inner products. -/
theorem qubitEncoder_isometry (hG : 2 ≤ G) : p.qubitEncoderᴴ * p.qubitEncoder = 1 := by
  rw [qubitEncoder, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (encoder _),
    encoder_conjTranspose_mul_self _ hG, Matrix.one_mul, basisInclusion_conjTranspose_mul_self]

/-- Parallel sharing on the full joint basis, before sorting into packets. -/
noncomputable def sharing :
    Matrix ((F × F) × Fin N → Fin (2 * G - 1) → F) ((F × F) × Fin N → Fin 2) ℂ :=
  wireTensor (fun _ ↦ p.qubitEncoder)

/-- The joint linear encoder is isometric even on states entangled between copies. -/
theorem sharing_isometry (hG : 2 ≤ G) : p.sharingᴴ * p.sharing = 1 :=
  wireTensor_isometry (U := fun _ : (F × F) × Fin N ↦ p.qubitEncoder)
    fun _ ↦ p.qubitEncoder_isometry hG

/-- The shared tensor power, with all shares of each individual qubit still together. -/
noncomputable def shared (ψ : (Fin N → Fin 2) → ℂ) : ((F × F) × Fin N → Fin (2 * G - 1) → F) → ℂ :=
  p.sharing *ᵥ copies F ψ

/-- Sharing preserves nonvanishing of the tensor power without normalizing the input. -/
theorem shared_ne_zero (hG : 2 ≤ G) {ψ : (Fin N → Fin 2) → ℂ} (hψ : ψ ≠ 0) :
    p.shared ψ ≠ 0 :=
  mulVec_ne_zero_of_isometry (p.sharing_isometry hG) (copies_ne_zero F hψ)

/-- Each copy has its own sum over whole input words. The product inside a sum is
only over encoding coefficients, not over the coordinates of the input state. -/
theorem shared_eq_prod (ψ : (Fin N → Fin 2) → ℂ) (y : (F × F) × Fin N → Fin (2 * G - 1) → F) :
    p.shared ψ y = ∏ α, ∑ u : Fin N → Fin 2,
      (∏ x, encoder p.slope (y (α, x)) (p.qubit (u x))) * ψ u := by
  rw [shared, Matrix.mulVec, dotProduct, Fintype.prod_sum,
    ← (Equiv.curry (F × F) (Fin N) (Fin 2)).symm.sum_comp]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [sharing, wireTensor_apply, Fintype.prod_prod_type, copies, Finset.prod_mul_distrib]
  simp only [qubitEncoder_apply]
  rfl

variable {a : ℕ} (e : Fin a ↪ (F × F) × Fin N) (ψ : (Fin N → Fin 2) → ℂ)

open scoped Classical in
/-- Contract only the spectator qubits. All their share coordinates remain parameters,
so changing the shares of the selected qubits cannot change this logical vector. -/
noncomputable def spectatorSlice
    (z : {w // w ∉ Set.range e} → Fin (2 * G - 1) → F) : (Fin a → Fin 2) → ℂ :=
  ∑ c : {w // w ∉ Set.range e} → Fin 2,
    (∏ w, p.qubitEncoder (z w) (c w)) • (fun u ↦ copies F ψ ((wireBasis e).symm (u, c)))

/-- Contraction of spectator bits is a linear combination of uncontracted row slices.
Thus every local kernel shared by the latter is preserved, pointwise in the spectators. -/
theorem mulVec_spectatorSlice_eq_zero (H : QuditOperator 2 (Fin a))
    (h : embedOperator e H *ᵥ copies F ψ = 0)
    (z : {w // w ∉ Set.range e} → Fin (2 * G - 1) → F) :
    H *ᵥ p.spectatorSlice e ψ z = 0 := by
  rw [spectatorSlice, Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [Matrix.mulVec_smul, (embedOperator_kernel e H _).mp h c, smul_zero]

variable (y : (F × F) × Fin N → Fin (2 * G - 1) → F)

-- Split one coefficient by the range of e and put the active factors back into port order.
open scoped Classical in
private theorem sharing_split (u : Fin a → Fin 2) (c : {w // w ∉ Set.range e} → Fin 2) :
    p.sharing y ((wireBasis e).symm (u, c)) =
      (∏ i, p.qubitEncoder (y (e i)) (u i)) *
        ∏ w : {w // w ∉ Set.range e}, p.qubitEncoder (y w) (c w) := by
  let x := (wireBasis (q := 2) e).symm (u, c)
  have he : x ∘ e = u := congrArg Prod.fst ((wireBasis e).apply_symm_apply (u, c))
  have hc : (fun w : {w // w ∉ Set.range e} ↦ x w) = c :=
    congrArg Prod.snd ((wireBasis e).apply_symm_apply (u, c))
  change (∏ w, p.qubitEncoder (y w) (x w)) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range e), ← he, ← hc]
  let _ : Fintype (Set.range e) := Subtype.fintype (· ∈ Set.range e)
  exact congrArg (· * _) ((Equiv.ofInjective e e.injective).prod_comp
    (fun w ↦ p.qubitEncoder (y w) (x w))).symm

/-- Factor out the active encoder entries without discarding any spectator coordinates. -/
theorem shared_eq_sum :
    p.shared ψ y = ∑ u, (∏ i, p.qubitEncoder (y (e i)) (u i)) *
      p.spectatorSlice e ψ (fun w ↦ y w) u := by
  classical
  rw [shared, Matrix.mulVec, dotProduct, ← (wireBasis (q := 2) e).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [spectatorSlice, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [sharing_split, Pi.smul_apply, smul_eq_mul, mul_assoc]

variable (hG : 2 ≤ G) (A : Fin a → Finset (Fin (2 * G - 1))) (hA : ∀ i, (A i).card = G)

-- Each selected qubit may use a different threshold set. Even off the code, the inverse
-- recovery formula includes both the computed garbage and the original omitted shares.
private theorem qubitEncoder_recovered (i : Fin a) (s : Fin 2) :
    let r := recoverWord p.slope hG (A i) (hA i) (y (e i))
    p.qubitEncoder (y (e i)) s =
      if r.1 = p.qubit s then maximallyEntangled (↥(A i)ᶜ → F) r.2 else 0 := by
  intro r
  rw [qubitEncoder_apply]
  have h := encoder_recoverWord_symm p.slope hG (A i) (hA i) r.1 r.2 (p.qubit s)
  rw [Prod.mk.eta, Equiv.symm_apply_apply] at h
  exact h

/-- Arbitrary selected qubits recover coherently. The garbage factor is independent of
all recovered symbols; the only remaining dependence on them is the included logical slice. -/
theorem shared_eq_recovered :
    let r := fun i ↦ recoverWord p.slope hG (A i) (hA i) (y (e i))
    p.shared ψ y = (∏ i, maximallyEntangled (↥(A i)ᶜ → F) (r i).2) *
      (basisInclusion p.qubit.arrowCongrRight *ᵥ p.spectatorSlice e ψ (fun w ↦ y w))
        (fun i ↦ (r i).1) := by
  intro r
  rw [p.shared_eq_sum e, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← mul_assoc, basisInclusion_apply, mul_ite, mul_one, mul_zero]
  simp only [qubitEncoder_recovered p e y hG A hA]
  rw [Fintype.prod_ite_zero]
  exact congrArg (· * _) (ite_cond_congr (propext funext_iff.symm))

end SpectralSoundness.Physical.Plan

end
