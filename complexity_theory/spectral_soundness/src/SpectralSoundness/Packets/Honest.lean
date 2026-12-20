/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Packets.Uniform
public import SpectralSoundness.State.Channel
public import SpectralSoundness.State.Validity
public import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Honest placement passes every local symmetry and distinctness test

An injection identifies the checked slots of a wire-role block. Split off their
complement into the reference. A permutation in the checked coordinates extends by
the identity, and a collision there is also a collision in the full block. Thus even
an arbitrary globally accepted state passes the local test, amplitude by amplitude.

* `splitSlots` retains all spectator packets and `packetAccept_mul_fiber` proves
  acceptance in the split coordinates.
* `packetAcceptOn` pulls the local test tensored with identity back to the original
  slots. `packetAcceptOn_mul_uniformPlacement` proves acceptance before any regrouping.
* `uniformBlocks` independently superposes placements for all wire-role blocks.
  With equally many slots and labels in each block the product is isometric
  and passes the specified block tests even for entangled input amplitudes.
-/

public section

namespace SpectralSoundness.Packets

open State ShareCode
open scoped Matrix

section Slots

variable {I J P F A R : Type*}

open scoped Classical in
/-- Read the selected slots in their specified order and retain all other coordinates
in their original indexing. This permutation works for empty and full selections. -/
@[expose] noncomputable def splitSlots (e : J ↪ I) (P : Type*) :
    (I → P) ≃ (J → P) × ({i // i ∉ Set.range e} → P) :=
  let ports := (Equiv.ofInjective e e.injective).symm.arrowCongr (Equiv.refl P)
  (Equiv.piEquivPiSubtypeProd (· ∈ Set.range e) (fun _ ↦ P)).trans
    (ports.prodCongr (Equiv.refl _))

/-- The selected word is the restriction along the injection. The complement uses
no ordering of the selected slots. -/
theorem splitSlots_apply (e : J ↪ I) (x : I → P) :
    splitSlots e P x = (x ∘ e, x ∘ Subtype.val) := rfl

/-- Permuting just the first word and then reassembling has the same effect as an
ambient slot permutation which fixes all spectators. -/
theorem splitSlots_symm_comp (e : J ↪ I) (x : J → P) (y : {i // i ∉ Set.range e} → P)
    (σ : Equiv.Perm J) :
    (splitSlots e P).symm (x ∘ σ, y) = (splitSlots e P).symm (x, y) ∘ σ.viaEmbedding e := by
  apply (splitSlots e P).injective
  rw [Equiv.apply_symm_apply, splitSlots_apply]
  have h := (splitSlots e P).apply_symm_apply (x, y)
  rw [splitSlots_apply, Prod.mk.injEq] at h
  refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)
  · change x (σ j) = (splitSlots e P).symm (x, y) (σ.viaEmbedding e (e j))
    rw [Equiv.Perm.viaEmbedding_apply]
    exact (congrFun h.1 (σ j)).symm
  · change y i = (splitSlots e P).symm (x, y) (σ.viaEmbedding e i.val)
    rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ i.property]
    exact (congrFun h.2 i).symm

-- Moving the spectator to the reference is reversible. Thus the split test and
-- its physical pullback agree on acceptance, not only on acceptance probability.
private theorem recoveryTest_mul_eq_iff_fiber {X B G : Type*} [Fintype X] [Fintype B]
    [Finite G] [DecidableEq G] (ρ : X ≃ B × G) (H : Matrix B B ℂ) (ψ : Matrix X R ℂ) :
    recoveryTest ρ H * ψ = ψ ↔ H * fiber ρ ψ = fiber ρ ψ := by
  have hinj : Function.Injective (fiber ρ (E := R)) := by
    intro M N h
    ext x r
    obtain ⟨⟨b, g⟩, rfl⟩ := ρ.symm.surjective x
    exact congrArg (fun m ↦ m b (g, r)) h
  have hmul : fiber ρ (recoveryTest ρ H * ψ) = H * fiber ρ ψ :=
    recoverWithReference_recoveryTest_mul ρ H ψ
  rw [← hinj.eq_iff, hmul]

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype F] [DecidableEq F] [Fintype A] [DecidableEq A]

open scoped Classical in
/-- Physical matrix for a test on the selected slots only. The identity on the remaining
packets preserves the entire external reference, including its correlations. -/
@[expose] noncomputable def packetAcceptOn (e : J ↪ I) (F A : Type*) [Fintype F]
    [DecidableEq F] [Fintype A] [DecidableEq A] : Matrix (I → F × A) (I → F × A) ℂ :=
  recoveryTest (splitSlots e (F × A)) (packetAccept J F A)

/-- The test on the selected slots remains a projection on the full word. -/
theorem isStarProjection_packetAcceptOn (e : J ↪ I) : IsStarProjection (packetAcceptOn e F A) :=
  isStarProjection_recoveryTest _ (isStarProjection_packetAccept J F A)

/-- Testing in physical coordinates is equivalent to keeping the untouched slots in
reference columns and testing the remaining rows. -/
theorem packetAcceptOn_mul_eq_iff (e : J ↪ I) (ψ : Matrix (I → F × A) R ℂ) :
    packetAcceptOn e F A * ψ = ψ ↔
      packetAccept J F A * fiber (splitSlots e (F × A)) ψ = fiber (splitSlots e (F × A)) ψ :=
  recoveryTest_mul_eq_iff_fiber _ _ _

/-- Any accepted joint state remains accepted on every injected subblock. The label
and the payload always move together, and no spectator coordinate gets summed out. -/
theorem packetAccept_mul_fiber (e : J ↪ I) {ψ : Matrix (I → F × A) R ℂ}
    (hψ : packetAccept I F A * ψ = ψ) :
    packetAccept J F A * fiber (splitSlots e (F × A)) ψ = fiber (splitSlots e (F × A)) ψ := by
  obtain ⟨hs, hd⟩ := (packetAccept_mul_eq_iff ψ).mp hψ
  apply (packetAccept_mul_eq_iff _).mpr
  constructor
  · rintro x ⟨y, r⟩ σ
    rw [fiber_apply, fiber_apply, splitSlots_symm_comp]
    exact hs _ _ _
  · rintro x ⟨y, r⟩ hx
    rw [fiber_apply]
    apply hd
    -- If the full labels were injective, restricting them along e would certify x.
    intro hi
    apply hx
    have he : (splitSlots e (F × A)).symm (x, y) ∘ e = x :=
      congrArg Prod.fst ((splitSlots e (F × A)).apply_symm_apply (x, y))
    rw [← he, ← Function.comp_assoc]
    exact hi.comp e.injective

/-- In the original coordinates every local test fixes the whole accepting subspace. -/
theorem packetAcceptOn_mul_of_packetAccept_mul (e : J ↪ I) {ψ : Matrix (I → F × A) R ℂ}
    (hψ : packetAccept I F A * ψ = ψ) : packetAcceptOn e F A * ψ = ψ :=
  (packetAcceptOn_mul_eq_iff e ψ).mpr (packetAccept_mul_fiber e hψ)

/-- Every subset test fixes the placement matrix itself, hence all its columns. -/
theorem packetAcceptOn_mul_uniformPlacement (e : J ↪ I) :
    packetAcceptOn e F A * uniformPlacement I F A = uniformPlacement I F A :=
  packetAcceptOn_mul_of_packetAccept_mul e (packetAccept_mul_uniformPlacement I F A)

/-- The same test passes on a placed state entangled with an arbitrary reference. -/
theorem packetAcceptOn_mul_uniformPlacement_mul (e : J ↪ I) (ψ : Matrix (F → A) R ℂ) :
    packetAcceptOn e F A * (uniformPlacement I F A * ψ) = uniformPlacement I F A * ψ := by
  rw [← Matrix.mul_assoc, packetAcceptOn_mul_uniformPlacement]

end Slots

section Blocks

variable {K F A R : Type*} [Fintype K]

/-- Independently place each wire-role block. The input is one joint assignment of
payload words, so different blocks may be correlated. -/
@[expose] noncomputable def uniformBlocks (I : K → Type*) [∀ k, Fintype (I k)]
    [∀ k, DecidableEq (I k)] (F A : Type*) [Fintype F] [DecidableEq F] [DecidableEq A] :
    Matrix (∀ k, I k → F × A) (K → F → A) ℂ :=
  wireTensor (fun k ↦ uniformPlacement (I k) F A)

variable {I : K → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    [Fintype F] [DecidableEq F] [DecidableEq A]

/-- Independent placement choices give a product of transition amplitudes. -/
theorem uniformBlocks_apply (x : ∀ k, I k → F × A) (a : K → F → A) :
    uniformBlocks I F A x a = ∏ k, uniformPlacement (I k) F A (x k) (a k) := rfl

variable [DecidableEq K] [Fintype A]

/-- Equal slot and label counts in each block suffice for a joint isometry. -/
theorem uniformBlocks_conjTranspose_mul_self (h : ∀ k, Fintype.card (I k) = Fintype.card F) :
    (uniformBlocks I F A)ᴴ * uniformBlocks I F A = 1 :=
  wireTensor_isometry (U := fun k ↦ uniformPlacement (I k) F A)
    fun k ↦ uniformPlacement_conjTranspose_mul_self (h k)

/-- All placement tuples have the same complex coefficient times the original joint
amplitude. No product assumption on the sorted data is used. -/
theorem uniformBlocks_mul_placeAll (ψ : Matrix (K → F → A) R ℂ) (d : ∀ k, I k ≃ F)
    (a : K → F → A) (r : R) :
    (uniformBlocks I F A * ψ) (fun k ↦ placeAll (d k) (a k)) r =
      (∏ k, uniformAmplitude (I k ≃ F)) * ψ a r := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single a]
  · simp only [uniformBlocks_apply, uniformPlacement_placeAll, ite_true]
  · intro b hb
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hb
    rw [uniformBlocks_apply, Finset.prod_eq_zero (Finset.mem_univ k) ?_, zero_mul]
    rw [uniformPlacement_placeAll, ite_eq_right hk.symm]

/-- A collision in just one block forces the entire joint amplitude to vanish. -/
theorem uniformBlocks_mul_eq_zero (ψ : Matrix (K → F → A) R ℂ) {x : ∀ k, I k → F × A}
    (k : K) (hx : ¬ Function.Injective (Prod.fst ∘ x k)) (r : R) :
    (uniformBlocks I F A * ψ) x r = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [uniformBlocks_apply, Finset.prod_eq_zero (Finset.mem_univ k) ?_, zero_mul]
  exact uniformPlacement_eq_zero hx _

/-- A simultaneous test may choose a different subset in each wire-role block. Empty
subsets allow some blocks to go completely unchecked. -/
theorem wireTensor_packetAcceptOn_mul_uniformBlocks_mul {J : K → Type*}
    [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)] (e : ∀ k, J k ↪ I k)
    (ψ : Matrix (K → F → A) R ℂ) :
    wireTensor (fun k ↦ packetAcceptOn (e k) F A) * (uniformBlocks I F A * ψ) =
      uniformBlocks I F A * ψ := by
  rw [← Matrix.mul_assoc, uniformBlocks, wireTensor_mul]
  simp only [packetAcceptOn_mul_uniformPlacement]

end Blocks

end SpectralSoundness.Packets

end
