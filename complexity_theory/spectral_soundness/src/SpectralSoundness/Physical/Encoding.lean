/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Sharing
public import SpectralSoundness.Physical.Honest
public import SpectralSoundness.Packets.Roles

/-!
# The encoded vector of a single physical packet block

In role j the share of copy (a, b) is the b entry of the packet labeled a + zⱼ b.
The inverse subtraction works on every basis assignment, not only polynomial words.
Consequently we can route the entire shared vector by a permutation before coherently
placing packets and packing them into the actual physical sites.

* `encoded` is the witness on those sites and `encoded_ne_zero` proves nonvanishing.
* `bijective_labels_of_encoded_ne_zero` and `encoded_eq_of_labels` characterize the
  possible label sectors and their amplitudes, including all unused registers.
* `encoded_eq_recovered` separates a chosen subsystem, its omitted shares and the
  other qubits. `mulVec_spectatorSlice_copyPorts_eq_zero` gives the logical kernel
  identity at every spectator assignment for a row of any one copy.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open Packets ShareCode State
open scoped Matrix

variable {N G B g : ℕ} {F I : Type} [Field F] (p : Plan N G B g F I)

/-- Route all qubit shares to label-indexed packet tables. In each role translation of
one copy coordinate by a multiple of the other is a permutation of the whole affine plane. -/
def payloadEquiv :
    ((F × F) × Fin N → Fin (2 * G - 1) → F) ≃ (Fin N × Fin (2 * G - 1) → F → F → F) where
  toFun y k l b := y ((l - p.slope k.2 * b, b), k.1) k.2
  invFun a w j := a (w.2, j) (requestedLabel p.slope w.1 j) w.1.2
  left_inv y := by
    funext w j
    simp only [requestedLabel, add_sub_cancel_right]
  right_inv a := by
    funext k l b
    simp only [requestedLabel, sub_add_cancel]

/-- Subtracting the role-dependent shift identifies the unique copy at a register. -/
theorem payloadEquiv_apply (y : (F × F) × Fin N → Fin (2 * G - 1) → F)
    (x : Fin N) (j : Fin (2 * G - 1)) (l b : F) :
    p.payloadEquiv y (x, j) l b = y ((l - p.slope j * b, b), x) j := rfl

/-- To read a copy one uses exactly its requested label and its second coordinate. -/
theorem payloadEquiv_symm_apply (a : Fin N × Fin (2 * G - 1) → F → F → F)
    (α : F × F) (x : Fin N) (j : Fin (2 * G - 1)) :
    p.payloadEquiv.symm a (α, x) j = a (x, j) (requestedLabel p.slope α j) α.2 := rfl

/-- Locate every share in an assignment with the specified placement. No share is
interpolated here: the inverse placement gives the slot, and b gives the register. -/
def readShares (d : p.Placement) (z : Fin N → Fin p.dimension)
    (w : (F × F) × Fin N) (j : Fin (2 * G - 1)) : F :=
  (p.regroup z w.2 j ((d w.2 j).symm (requestedLabel p.slope w.1 j))).2 w.1.2

/-- The inverse affine address reads back the entire payload at every slot, even a
slot that will not be used by a particular row test. -/
theorem readShares_lookup (d : p.Placement) (z : Fin N → Fin p.dimension) (x : Fin N)
    (j : Fin (2 * G - 1)) (s : CloudSlots p.count x) (b : F) :
    p.readShares d z ((d x j s - p.slope j * b, b), x) j = (p.regroup z x j s).2 b := by
  simp only [readShares, requestedLabel, sub_add_cancel, Equiv.symm_apply_apply]

variable [Fintype F]

/-- In a fixed legal sector the list of shares retains all the information beyond
labels, including the payloads of other copies and the unselected roles. -/
theorem placedWord_readShares (d : p.Placement) (z : Fin N → Fin p.dimension)
    (hd : ∀ x j s, (p.regroup z x j s).1 = d x j s) :
    p.placedWord d (p.payloadEquiv (p.readShares d z)) = z := by
  apply p.regroup.injective
  rw [regroup_placedWord]
  funext x j s
  exact Prod.ext (hd x j s).symm (funext fun b ↦ p.readShares_lookup d z x j s b)

variable [DecidableEq F] (ψ : (Fin N → Fin 2) → ℂ)

/-- The one-block physical vector. Its construction uses neither row acceptance nor
a threshold selection; both are properties to be studied on the resulting state. -/
noncomputable def encoded : (Fin N → Fin p.dimension) → ℂ :=
  p.placed (p.shared ψ ∘ p.payloadEquiv.symm)

/-- Every legal placement has the same multiple of the joint amplitude in copy order. -/
theorem encoded_placedWord (d : p.Placement) (a : Fin N × Fin (2 * G - 1) → F → F → F) :
    p.encoded ψ (p.placedWord d a) = p.placementAmplitude * p.shared ψ (p.payloadEquiv.symm a) :=
  p.placed_placedWord _ d a

/-- Any collision in the full cloud excludes that basis word from the support. -/
theorem encoded_eq_zero_of_not_injective (z : Fin N → Fin p.dimension)
    (x : Fin N) (j : Fin (2 * G - 1)) (h : ¬ Function.Injective (Prod.fst ∘ p.regroup z x j)) :
    p.encoded ψ z = 0 :=
  p.placed_eq_zero_of_not_injective _ z x j h

/-- On the support, the physical labels themselves determine a bijection in every block. -/
theorem bijective_labels_of_encoded_ne_zero {z : Fin N → Fin p.dimension} (hz : p.encoded ψ z ≠ 0)
    (x : Fin N) (j : Fin (2 * G - 1)) : Function.Bijective (Prod.fst ∘ p.regroup z x j) :=
  p.bijective_labels_of_placed_ne_zero _ hz x j

/-- A nonzero shared coefficient remains nonzero after routing and any one placement. -/
theorem encoded_ne_zero (hG : 2 ≤ G) {ψ : (Fin N → Fin 2) → ℂ} (hψ : ψ ≠ 0) :
    p.encoded ψ ≠ 0 := by
  obtain ⟨y, hy⟩ := Function.ne_iff.mp (p.shared_ne_zero hG hψ)
  refine Function.ne_iff.mpr ⟨p.placedWord (fun x _ ↦ p.slotLabelEquiv x) (p.payloadEquiv y), ?_⟩
  rw [encoded_placedWord, Equiv.symm_apply_apply, Pi.zero_apply]
  exact mul_ne_zero p.placementAmplitude_ne_zero hy

variable (d : p.Placement) (z : Fin N → Fin p.dimension)
    (hd : ∀ x j s, (p.regroup z x j s).1 = d x j s)

include hd in
/-- Pointwise evaluation in a fixed label sector uses the inverse lookup on every copy.
The statement also holds at zero-amplitude choices of the payloads. -/
theorem encoded_eq_of_labels :
    p.encoded ψ z = p.placementAmplitude * p.shared ψ (p.readShares d z) := by
  have h := p.encoded_placedWord ψ d (p.payloadEquiv (p.readShares d z))
  rwa [placedWord_readShares _ _ _ hd, Equiv.symm_apply_apply] at h

include hd in
/-- The full coefficient formula in site coordinates. For copy (a, b) the inverse
placement at a + zⱼ b gives the slot and the second coordinate selects its payload. -/
theorem encoded_eq_prod_of_labels :
    p.encoded ψ z = p.placementAmplitude * ∏ α : F × F, ∑ u : Fin N → Fin 2,
      (∏ x, encoder p.slope
        (fun j ↦ (p.regroup z x j ((d x j).symm (α.1 + p.slope j * α.2))).2 α.2)
        (p.qubit (u x))) * ψ u := by
  rw [p.encoded_eq_of_labels ψ d z hd, shared_eq_prod]
  rfl

include hd in
/-- Recover any ordered set of qubits at fixed labels. The two strings in each garbage
factor are the interpolated and actual omitted shares. The logical vector depends on
all other qubits' shares but on none of the selected qubits' shares. -/
theorem encoded_eq_recovered {a : ℕ} (e : Fin a ↪ (F × F) × Fin N) (hG : 2 ≤ G)
    (A : Fin a → Finset (Fin (2 * G - 1))) (hA : ∀ i, (A i).card = G) :
    let y := p.readShares d z
    let r := fun i ↦ recoverWord p.slope hG (A i) (hA i) (y (e i))
    p.encoded ψ z = p.placementAmplitude *
      ((∏ i, maximallyEntangled (↥(A i)ᶜ → F) (r i).2) *
        (basisInclusion p.qubit.arrowCongrRight *ᵥ p.spectatorSlice e ψ (fun w ↦ y w))
          (fun i ↦ (r i).1)) := by
  rw [p.encoded_eq_of_labels ψ d z hd, p.shared_eq_recovered e ψ _ hG A hA]

/-- For an input zero of this row, every logical slice in the factorization is in its
kernel. Neither the copy nor the spectator values need to be chosen in advance. -/
theorem mulVec_spectatorSlice_copyPorts_eq_zero (i : I) (α : F × F)
    (hψ : embedOperator (p.row i).ports (p.row i).reject.val *ᵥ ψ = 0)
    (y : {w // w ∉ Set.range (p.copyPorts i α)} → Fin (2 * G - 1) → F) :
    (p.row i).reject.val *ᵥ p.spectatorSlice (p.copyPorts i α) ψ y = 0 :=
  p.mulVec_spectatorSlice_eq_zero _ ψ _ (p.embedOperator_copyPorts_mulVec_copies i α hψ) y

end SpectralSoundness.Physical.Plan

end
