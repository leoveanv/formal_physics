/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Positive.Charge
public import SpectralSoundness.Physical.Completeness.Recovery
import SpectralSoundness.Positive.JointSharing

/-!
# Charging an activated rejection in its own sector

Fix the other sites and all labels of one site. Varying the recovered symbols at fixed
garbage changes neither the spectators nor the pair of missing evaluation strings. The
whole column is therefore the inclusion of a logical vector times one common scalar.

* `activatedReject_mul_encoded_eq_chargedCopy` identifies the rejected column with the
  encoding of a reject on the chosen copy alone, including the same placement amplitude.
* `mass_activated_encoded_le` gives the bound for summation over sectors. In fact the two
  masses agree, even when the sector has zero weight.
-/

public section

namespace SpectralSoundness.Physical.Plan

open Hamiltonian Packets ShareCode State
open scoped Matrix

-- The test sees only one column at a time in the recovered basis. It suffices to
-- identify its input column and the claimed output at the one row under consideration.
private theorem recoveryTest_mul_of_slices {X Y Z A : Type} [Fintype X] [Finite Y]
    [DecidableEq Y] [Finite Z] [dz : DecidableEq Z] [Fintype A] [DecidableEq A]
    (ρ : X ≃ Y × Z) (e : A ↪ Y) (H : Matrix A A ℂ) (f g : X → ℂ)
    (h : ∀ v, ∃ s, (∀ u, (ρ u).2 = (ρ v).2 → f u = (basisInclusion e *ᵥ s) (ρ u).1) ∧
      g v = (basisInclusion e *ᵥ (H *ᵥ s)) (ρ v).1) :
    recoveryTest ρ (invalidReject e H) * Matrix.replicateCol Unit f =
      Matrix.replicateCol Unit g := by
  let _ := Fintype.ofFinite Y
  ext v c
  obtain ⟨s, hslice, hg⟩ := h v
  have he : (fun b ↦ f (ρ.symm (b, (ρ v).2))) = basisInclusion e *ᵥ s := by
    funext b
    rw [hslice _ (by rw [Equiv.apply_symm_apply]), Equiv.apply_symm_apply]
  have hm := congrArg (fun M ↦ M (ρ v).1 ((ρ v).2, c))
    (recoverWithReference_recoveryTest_mul ρ (invalidReject e H) (Matrix.replicateCol Unit f))
  rw [recoverWithReference_apply, Prod.mk.eta, Equiv.symm_apply_apply] at hm
  rw [hm]
  change (invalidReject e H *ᵥ (fun b ↦ f (ρ.symm (b, (ρ v).2)))) (ρ v).1 = g v
  rw [he, Matrix.mulVec_mulVec, invalidReject_mul_basisInclusion, ← Matrix.mulVec_mulVec, hg]

variable {N G B g : ℕ} {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    (p : Plan N G B g F I)

-- Evaluation at fixed labels uses the same placement amplitude for any joint input.
private theorem placed_sharing_mulVec_of_labels (φ : ((F × F) × Fin N → Fin 2) → ℂ)
    (d : p.Placement) (z : Fin N → Fin p.dimension)
    (hd : ∀ x j s, (p.regroup z x j s).1 = d x j s) :
    p.placed ((p.sharing *ᵥ φ) ∘ p.payloadEquiv.symm) z =
      p.placementAmplitude * (p.sharing *ᵥ φ) (p.readShares d z) := by
  have h := p.placed_placedWord ((p.sharing *ᵥ φ) ∘ p.payloadEquiv.symm) d
    (p.payloadEquiv (p.readShares d z))
  rwa [placedWord_readShares _ _ _ hd, Function.comp_apply, Equiv.symm_apply_apply] at h

/-- On a legal active sector the physical test implements the logical rejection on just
one copy. The equality retains every payload amplitude in the original site basis. -/
theorem activatedReject_mul_encoded_eq_chargedCopy (hG : 2 ≤ G) (ψ : (Fin N → Fin 2) → ℂ)
    (w : Fin N) (t : p.SiteRest w) (l : p.Labels w) (hl : p.Legal w l)
    (i : I) (seed : F × F) (ha : p.vertex_active w l hl i seed) (d : p.Placement)
    (hd : ∀ u x j s, (p.regroup (p.sectorWord w t l u) x j s).1 = d x j s) :
    p.activatedReject hG w l hl i seed ha *
      Matrix.replicateCol Unit (fun u ↦ p.encoded ψ (p.sectorWord w t l u)) =
    Matrix.replicateCol Unit (fun u ↦ p.chargedCopy ψ i seed (p.sectorWord w t l u)) := by
  let A := p.vertexRoles w l hl i seed
  let hA := p.card_vertexRoles w l hl i seed ha
  let ρ := payloadRecovery p.slope hG A hA (p.vertexAddress w l hl i seed)
  let e := p.copyPorts i seed
  let y := fun u ↦ p.readShares d (p.sectorWord w t l u)
  let r := fun u a ↦ recoverWord p.slope hG (A a) (hA a) (y u (e a))
  let z := fun u (q : {q // q ∉ Set.range e}) ↦ y u q
  unfold activatedReject payloadReject
  refine recoveryTest_mul_of_slices (dz := _) _ _ _ _ _ ?_
  intro v
  let c := p.placementAmplitude * ∏ a, maximallyEntangled (↥(A a)ᶜ → F) (r v a).2
  -- Hold the recovery garbage fixed. The same coefficient formula then describes
  -- the input and the charged copy, with no division by the mass of the column.
  have hslice (φ : ((F × F) × Fin N → Fin 2) → ℂ) (u : p.Payload w)
      (huv : (ρ u).2 = (ρ v).2) :
      p.placed ((p.sharing *ᵥ φ) ∘ p.payloadEquiv.symm) (p.sectorWord w t l u) =
        (basisInclusion p.qubit.arrowCongrRight *ᵥ (c • p.jointSpectatorSlice e φ (z v)))
          (ρ u).1 := by
    have hrest (b : p.Address w) (hb : b ∉ Set.range (p.vertexAddress w l hl i seed)) :
        u b = v b := congrFun (congrArg Prod.snd huv) ⟨b, hb⟩
    have hs : z u = z v := by
      funext q j
      by_contra hne
      obtain ⟨a, he, _⟩ := p.selected_of_readShares_ne w t l d hd hl i seed hrest
        (q := q.val) (j := j) hne
      exact q.property ⟨a, he⟩
    -- Computed missing evaluations are in the garbage; the actual omitted evaluations
    -- are in the untouched registers. Neither can depend on the recovered symbols.
    have hr (a : Fin (p.row i).arity) : r u a = ((ρ u).1 a, (r v a).2) := by
      have he (b : p.Payload w) : r b a =
          ((ρ b).1 a, (ρ b).2.1 a, fun j : ↥(A a)ᶜ ↦ y b (e a) j) :=
        p.recoverWord_sectorWord hG w t l hl i seed ha d hd b a
      rw [he, he, huv]
      refine Prod.ext rfl (Prod.ext rfl (funext fun j ↦ ?_))
      by_contra hne
      obtain ⟨b, hb, hj⟩ := p.selected_of_readShares_ne w t l d hd hl i seed hrest
        (q := e a) (j := j.val) hne
      have hba := e.injective hb
      subst b
      exact (Finset.mem_compl.mp j.property) hj
    rw [p.placed_sharing_mulVec_of_labels φ d _ (hd u),
      p.sharing_mulVec_eq_recovered e φ _ hG A hA, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    change p.placementAmplitude * ((∏ a, maximallyEntangled (↥(A a)ᶜ → F) (r u a).2) *
      (basisInclusion p.qubit.arrowCongrRight *ᵥ p.jointSpectatorSlice e φ (z u))
        (fun a ↦ (r u a).1)) = _
    simp only [hr, hs, ← mul_assoc]
    rfl
  -- Only the chosen row acts on the logical slice. The scalar c survives unchanged.
  refine ⟨c • p.jointSpectatorSlice e (copies F ψ) (z v), hslice (copies F ψ), ?_⟩
  have hc := hslice (embedOperator e (p.row i).reject.val *ᵥ copies F ψ) v rfl
  rw [jointSpectatorSlice_embedOperator, ← Matrix.mulVec_smul] at hc
  exact hc

/-- Charge the full activated rejection to the same sector of the single rejected copy,
without conditioning on a positive sector probability. -/
theorem mass_activated_encoded_le (hG : 2 ≤ G) (ψ : (Fin N → Fin 2) → ℂ)
    (w : Fin N) (t : p.SiteRest w) (l : p.Labels w) (hl : p.Legal w l)
    (i : I) (seed : F × F) (ha : p.vertex_active w l hl i seed) (d : p.Placement)
    (hd : ∀ u x j s, (p.regroup (p.sectorWord w t l u) x j s).1 = d x j s) :
    mass (p.activatedReject hG w l hl i seed ha *
      Matrix.replicateCol Unit (fun u ↦ p.encoded ψ (p.sectorWord w t l u))) ≤
    mass (Matrix.replicateCol Unit (fun u ↦ p.chargedCopy ψ i seed (p.sectorWord w t l u))) := by
  rw [p.activatedReject_mul_encoded_eq_chargedCopy hG ψ w t l hl i seed ha d hd]

end SpectralSoundness.Physical.Plan

end
