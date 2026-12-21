/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Sharing

/-!
# Recovering an ordered subsystem of a joint input

A reject on just one copy need not leave a tensor power. Work with arbitrary amplitudes on
all copy wires instead. This lets the physical sector calculation use the same coefficient
formula before and after the rejection.

* `jointSpectatorSlice_embedOperator` moves a logical test through the contraction of the
  other wires, keeping the ports in their specified order.
* `sharing_mulVec_eq_recovered` separates this slice from the entangled pairs of missing
  evaluations. Their amplitudes do not depend on the recovered secret or the input vector.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open Hamiltonian ShareCode State
open scoped Matrix

-- In the split basis the embedded operator acts on each column of idle bits separately.
private theorem embedOperator_slice {a : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (e : Fin a ↪ W) (H : QuditOperator 2 (Fin a)) (φ : (W → Fin 2) → ℂ)
    (c : {w // w ∉ Set.range e} → Fin 2) :
    (fun u ↦ (embedOperator e H *ᵥ φ) ((wireBasis e).symm (u, c))) =
      H *ᵥ (fun u ↦ φ ((wireBasis e).symm (u, c))) := by
  classical
  -- Use the equality decision of the identity factor in the definition of the embedding.
  let _ : DecidableEq ({w // w ∉ Set.range e} → Fin 2) := fun x y ↦ Classical.propDecidable (x = y)
  funext u
  exact congrArg (fun M ↦ M u (c, ()))
    (recoverWithReference_recoveryTest_mul (wireBasis e) H (Matrix.replicateCol Unit φ))

variable {N G B g a : ℕ} {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    (p : Plan N G B g F I) (e : Fin a ↪ (F × F) × Fin N)
    (φ : ((F × F) × Fin N → Fin 2) → ℂ)

open scoped Classical in
/-- Contract a joint input against the encoder rows of all unselected qubits. The result
still has the full logical register on the selected ports, before qubit inclusion. -/
noncomputable def jointSpectatorSlice
    (z : {w // w ∉ Set.range e} → Fin (2 * G - 1) → F) : (Fin a → Fin 2) → ℂ :=
  ∑ c : {w // w ∉ Set.range e} → Fin 2,
    (∏ w, p.qubitEncoder (z w) (c w)) • (fun u ↦ φ ((wireBasis e).symm (u, c)))

/-- Contraction intertwines the embedded logical operator with its local matrix. This is
an amplitude identity, even when the spectator assignment has zero weight. -/
theorem jointSpectatorSlice_embedOperator (H : QuditOperator 2 (Fin a))
    (z : {w // w ∉ Set.range e} → Fin (2 * G - 1) → F) :
    p.jointSpectatorSlice e (embedOperator e H *ᵥ φ) z = H *ᵥ p.jointSpectatorSlice e φ z := by
  rw [jointSpectatorSlice, jointSpectatorSlice, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Matrix.mulVec_smul, embedOperator_slice]

variable (y : (F × F) × Fin N → Fin (2 * G - 1) → F) (hG : 2 ≤ G)
    (A : Fin a → Finset (Fin (2 * G - 1))) (hA : ∀ i, (A i).card = G)

-- A basis column has a single possible recovered secret. The remaining factors are
-- the amplitudes of the entangled pairs and the unchanged spectator encoder entries.
open scoped Classical in
private theorem sharing_recovered_entry (u : Fin a → Fin 2)
    (c : {w // w ∉ Set.range e} → Fin 2) :
    let r := fun i ↦ recoverWord p.slope hG (A i) (hA i) (y (e i))
    p.sharing y ((wireBasis e).symm (u, c)) =
      ((∏ i, maximallyEntangled (↥(A i)ᶜ → F) (r i).2) *
        basisInclusion p.qubit.arrowCongrRight (fun i ↦ (r i).1) u) *
        ∏ w : {w // w ∉ Set.range e}, p.qubitEncoder (y w) (c w) := by
  intro r
  let x := (wireBasis (q := 2) e).symm (u, c)
  have he : x ∘ e = u := congrArg Prod.fst ((wireBasis e).apply_symm_apply (u, c))
  have hc : (fun w : {w // w ∉ Set.range e} ↦ x w) = c :=
    congrArg Prod.snd ((wireBasis e).apply_symm_apply (u, c))
  rw [sharing, wireTensor_split (· ∈ Set.range e)]
  refine congrArg₂ (· * ·) ?_
    (congrArg (fun b : {w // w ∉ Set.range e} → Fin 2 ↦
      ∏ w : {w // w ∉ Set.range e}, p.qubitEncoder (y w) (b w)) hc)
  -- The equivalence with the range restores the ordered operands of the logical matrix.
  let _ : Fintype (Set.range e) := Subtype.fintype (· ∈ Set.range e)
  rw [wireTensor_apply, ← (Equiv.ofInjective e e.injective).prod_comp]
  have hentry (i : Fin a) : p.qubitEncoder (y (e i)) (x (e i)) =
      if (r i).1 = p.qubit (u i) then maximallyEntangled (↥(A i)ᶜ → F) (r i).2 else 0 := by
    have h := encoder_recoverWord_symm p.slope hG (A i) (hA i) (r i).1 (r i).2 (p.qubit (u i))
    rw [Prod.mk.eta, Equiv.symm_apply_apply] at h
    rw [qubitEncoder_apply, show x (e i) = u i from congrFun he i]
    exact h
  change (∏ i, p.qubitEncoder (y (e i)) (x (e i))) = _
  simp only [hentry, Fintype.prod_ite_zero, basisInclusion_apply, mul_ite, mul_one, mul_zero]
  exact ite_cond_congr (propext funext_iff.symm)

/-- Recover any ordered subsystem of the joint register. The same prefactor and basis
inclusion work for the original joint vector and for a rejection on just one copy. -/
theorem sharing_mulVec_eq_recovered :
    let r := fun i ↦ recoverWord p.slope hG (A i) (hA i) (y (e i))
    (p.sharing *ᵥ φ) y = (∏ i, maximallyEntangled (↥(A i)ᶜ → F) (r i).2) *
      (basisInclusion p.qubit.arrowCongrRight *ᵥ p.jointSpectatorSlice e φ (fun w ↦ y w))
        (fun i ↦ (r i).1) := by
  classical
  intro r
  rw [Matrix.mulVec, dotProduct, ← (wireBasis (q := 2) e).symm.sum_comp,
    Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [jointSpectatorSlice, Finset.sum_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [p.sharing_recovered_entry e y hG A hA, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_assoc]

end SpectralSoundness.Physical.Plan

end
