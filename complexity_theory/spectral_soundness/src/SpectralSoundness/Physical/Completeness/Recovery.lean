/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Completeness.Routing
public import SpectralSoundness.Physical.Activated
public import SpectralSoundness.Physical.Logical

/-!
# Exact acceptance of an activated row-copy

Fix a placement and the garbage of the physical recovery permutation. The selected
registers interpolate exactly the selected shares of one copy. Its computed missing
values are fixed by the garbage. The actual omitted shares, together with every share
of each spectator qubit, are fixed by the unused registers and the remote sites.

* `recoverWord_sectorWord` compares the two recovery permutations port by port.
* `activatedReject_mul_encoded_sector` uses the full coefficient identity to express
  each recovered column as an included logical kernel vector times a scalar. Neither
  the column nor the scalar needs to be nonzero.
-/

public section

namespace SpectralSoundness.Physical.Plan

open Packets ShareCode State
open scoped Matrix

-- The recovery permutation moves its garbage into a column index. A column in the
-- included kernel therefore passes even the part of the test rejecting invalid symbols.
private theorem recoveryTest_mul_zero_of_slices {X Y Z A : Type} [Fintype X] [Finite Y]
    [DecidableEq Y] [Finite Z] [dz : DecidableEq Z] [Fintype A] [DecidableEq A]
    (ρ : X ≃ Y × Z) (e : A ↪ Y) (H : Matrix A A ℂ) (f : X → ℂ)
    (h : ∀ v, ∃ s, H *ᵥ s = 0 ∧ ∀ u, (ρ u).2 = (ρ v).2 →
      f u = (basisInclusion e *ᵥ s) (ρ u).1) :
    recoveryTest ρ (invalidReject e H) * Matrix.replicateCol Unit f = 0 := by
  let _ := Fintype.ofFinite Y
  ext v c
  obtain ⟨s, hs, hslice⟩ := h v
  have he : (fun b ↦ f (ρ.symm (b, (ρ v).2))) = basisInclusion e *ᵥ s := by
    funext b
    rw [hslice _ (by rw [Equiv.apply_symm_apply]), Equiv.apply_symm_apply]
  have hm := congrArg (fun M ↦ M (ρ v).1 ((ρ v).2, c))
    (recoverWithReference_recoveryTest_mul ρ (invalidReject e H) (Matrix.replicateCol Unit f))
  rw [recoverWithReference_apply, Prod.mk.eta, Equiv.symm_apply_apply] at hm
  rw [hm]
  change (invalidReject e H *ᵥ (fun b ↦ f (ρ.symm (b, (ρ v).2)))) (ρ v).1 = 0
  rw [he, Matrix.mulVec_mulVec, invalidReject_mul_basisInclusion, ← Matrix.mulVec_mulVec,
    hs, Matrix.mulVec_zero, Pi.zero_apply]

variable {N G B g : ℕ} {F I : Type} [Field F] [DecidableEq F]
    (p : Plan N G B g F I) (hG : 2 ≤ G) (w : Fin N) (t : p.SiteRest w)
    (l : p.Labels w) (hl : p.Legal w l) (i : I) (seed : F × F)
    (ha : p.vertex_active w l hl i seed) (d : p.Placement)
    (hd : ∀ u x j s, (p.regroup (p.sectorWord w t l u) x j s).1 = d x j s)

include hd in
/-- The locally computed symbol and missing evaluations agree with full-word recovery.
The last register in the full word still contains the original, unread evaluations. -/
theorem recoverWord_sectorWord (u : p.Payload w) (a : Fin (p.row i).arity) :
    let A := p.vertexRoles w l hl i seed
    let hA := p.card_vertexRoles w l hl i seed ha
    let ρ := payloadRecovery p.slope hG A hA (p.vertexAddress w l hl i seed)
    let y := p.readShares d (p.sectorWord w t l u) (p.copyPorts i seed a)
    recoverWord p.slope hG (A a) (hA a) y =
      ((ρ u).1 a, (ρ u).2.1 a, fun j : ↥(A a)ᶜ ↦ y j) := by
  intro A hA ρ y
  have he : (fun j : A a ↦ y j) = fun j ↦ u (p.vertexAddress w l hl i seed ⟨a, j⟩) :=
    funext (p.readShares_vertexAddress w t l d hd hl i seed u a)
  simp only [recoverWord_apply, he]
  rfl

variable [Fintype F] (ψ : (Fin N → Fin 2) → ℂ)

include hd in
/-- A zero of the original occurrence passes its activated test at every seed, pointwise
in the other sites and the legal labels. No assumption is made on any other occurrence. -/
theorem activatedReject_mul_encoded_sector (hz : (p.logicalProjector i).1 *ᵥ ψ = 0) :
    p.activatedReject hG w l hl i seed ha *
      Matrix.replicateCol Unit (fun u ↦ p.encoded ψ (p.sectorWord w t l u)) = 0 := by
  let A := p.vertexRoles w l hl i seed
  let hA := p.card_vertexRoles w l hl i seed ha
  let ρ := payloadRecovery p.slope hG A hA (p.vertexAddress w l hl i seed)
  let e := p.copyPorts i seed
  let y := fun u ↦ p.readShares d (p.sectorWord w t l u)
  let r := fun u a ↦ recoverWord p.slope hG (A a) (hA a) (y u (e a))
  let z := fun u (q : {q // q ∉ Set.range e}) ↦ y u q
  unfold activatedReject payloadReject
  refine recoveryTest_mul_zero_of_slices (dz := _) _ _ _ _ ?_
  intro v
  -- All factors other than the included logical vector will be constant on this fiber.
  let c := p.placementAmplitude * ∏ a, maximallyEntangled (↥(A a)ᶜ → F) (r v a).2
  refine ⟨c • p.spectatorSlice e ψ (z v), ?_, ?_⟩
  · rw [Matrix.mulVec_smul, p.mulVec_spectatorSlice_copyPorts_eq_zero ψ i seed hz, smul_zero]
  intro u huv
  have hrest (b : p.Address w) (hb : b ∉ Set.range (p.vertexAddress w l hl i seed)) :
      u b = v b := congrFun (congrArg Prod.snd huv) ⟨b, hb⟩
  have hs : z u = z v := by
    funext q j
    by_contra hne
    obtain ⟨a, he, _⟩ := p.selected_of_readShares_ne w t l d hd hl i seed hrest
      (q := q.val) (j := j) hne
    exact q.property ⟨a, he⟩
  -- For a selected qubit only its received shares may vary. The two strings of its
  -- entangled pair stay fixed for distinct reasons: recovery garbage and idle payloads.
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
  rw [p.encoded_eq_recovered ψ d _ (hd u) e hG A hA, Matrix.mulVec_smul, Pi.smul_apply,
    smul_eq_mul]
  change p.placementAmplitude * ((∏ a, maximallyEntangled (↥(A a)ᶜ → F) (r u a).2) *
    (basisInclusion p.qubit.arrowCongrRight *ᵥ p.spectatorSlice e ψ (z u))
      (fun a ↦ (r u a).1)) = _
  simp only [hr, hs, ← mul_assoc]
  rfl

end SpectralSoundness.Physical.Plan

end
