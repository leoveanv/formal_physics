/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Packets.Duplicates
public import Mathlib.LinearAlgebra.Matrix.ToLin
import SpectralSoundness.Proofs.Reserve.Born
import SpectralSoundness.State.Projection
import Mathlib.LinearAlgebra.Projection

/-!
# Soft packet checks on one connected wire-role block

A checked edge accepts symmetric amplitudes with different labels on its two slots.
A physical check may impose additional constraints, so only inclusion of its accepting
range in this local space is needed. The swap displacement vanishes on acceptance and
costs at most four times the rejected mass. The equal-label projection is a contraction
and costs at most that rejected mass.

For an arbitrary joint state, average the exchange bounds and charge every illegal row
to a transported collision. Legal rows pay only the symmetry loss. This proves the
soft-check estimate without conditioning the state or assuming a global symmetry.

* `edgeAccept` is the two-slot check tensored implicitly with identity elsewhere.
* `mass_edge_le_of_subprojector` derives both local estimates from a physical check.
* `mass_one_sub_packetAccept_le` combines the local estimates for a connected graph.
* `mass_one_sub_packetAccept_le_of_subprojectors` uses only the physical check losses.
-/

public section

namespace SpectralSoundness.Packets

open Equiv

variable {I : Type*} [Fintype I] [DecidableEq I]

-- The two summands in a swap average are interchanged by the swap itself.
private theorem swap_mul_average (X : Type*) [Fintype X] [DecidableEq X] (i j : I) :
    slotPermutation X (swap i j) * ((2 : ℂ)⁻¹ • (1 + slotPermutation X (swap i j))) =
      (2 : ℂ)⁻¹ • (1 + slotPermutation X (swap i j)) := by
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, ← slotPermutation_mul,
    swap_mul_self, slotPermutation_one, add_comm]

-- Averaging an involution gives a projection even when many words are fixed by it.
private theorem isStarProjection_swap_average (X : Type*) [Fintype X] [DecidableEq X]
    (i j : I) : IsStarProjection ((2 : ℂ)⁻¹ • (1 + slotPermutation X (swap i j))) := by
  constructor
  · rw [IsIdempotentElem, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
      swap_mul_average, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  · apply Matrix.isHermitian_iff_isSelfAdjoint.mp
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, conjTranspose_slotPermutation, swap_inv, star_inv₀, star_ofNat]

-- Exchanging the endpoints merely reverses the equality of their labels.
private theorem commute_equalLabels_swap (F A : Type*) [Fintype F] [DecidableEq F]
    [Fintype A] [DecidableEq A] (i j : I) :
    Commute (equalLabels F A i j) (slotPermutation (F × A) (swap i j)) := by
  have h : equalLabels F A j i = equalLabels F A i j := by
    unfold equalLabels
    congr 1
    funext x
    simp only [eq_comm]
  apply Commute.symm
  rw [commute_iff_eq, slotPermutation_mul_equalLabels, swap_apply_left, swap_apply_right, h]

/-- The maximal local accepting projector for the two designated slots: remove their
collision sector and average just their exchange, moving payloads with the labels. -/
@[expose] noncomputable def edgeAccept (F A : Type*) [Fintype F] [DecidableEq F]
    [Fintype A] [DecidableEq A] (i j : I) : Matrix (I → F × A) (I → F × A) ℂ :=
  ((2 : ℂ)⁻¹ • (1 + slotPermutation (F × A) (swap i j))) * (1 - equalLabels F A i j)

/-- The two local tests commute because the exchange preserves label equality. -/
theorem isStarProjection_edgeAccept (F A : Type*) [Fintype F] [DecidableEq F]
    [Fintype A] [DecidableEq A] (i j : I) : IsStarProjection (edgeAccept F A i j) := by
  apply (isStarProjection_swap_average (F × A) i j).mul
    (isStarProjection_equalLabels F A i j).one_sub
  exact ((Commute.one_left _).sub_left
    (((Commute.one_right _).add_right (commute_equalLabels_swap F A i j)).smul_right _)).symm

/-- The exchange already fixes the output of the local test. -/
theorem swap_mul_edgeAccept (F A : Type*) [Fintype F] [DecidableEq F]
    [Fintype A] [DecidableEq A] (i j : I) :
    slotPermutation (F × A) (swap i j) * edgeAccept F A i j = edgeAccept F A i j := by
  rw [edgeAccept, ← Matrix.mul_assoc, swap_mul_average]

/-- Local acceptance has no support on the collision sector, regardless of payload. -/
theorem equalLabels_mul_edgeAccept (F A : Type*) [Fintype F] [DecidableEq F]
    [Fintype A] [DecidableEq A] (i j : I) : equalLabels F A i j * edgeAccept F A i j = 0 := by
  have hc := ((Commute.one_right _).add_right (commute_equalLabels_swap F A i j)).smul_right
    ((2 : ℂ)⁻¹)
  rw [edgeAccept, ← Matrix.mul_assoc, hc.eq, Matrix.mul_assoc,
    (isStarProjection_equalLabels F A i j).mul_one_sub_self, Matrix.mul_zero]

/-- The edge check imposes exactly the two local conditions and no restriction on the
other slots. In particular any accepting block enforcing them lies in its range. -/
theorem edgeAccept_mul_eq_iff {F A R : Type*} [Fintype F] [DecidableEq F] [Fintype A]
    [DecidableEq A] (i j : I) (ψ : Matrix (I → F × A) R ℂ) :
    edgeAccept F A i j * ψ = ψ ↔
      slotPermutation (F × A) (swap i j) * ψ = ψ ∧ equalLabels F A i j * ψ = 0 := by
  constructor
  · intro h
    constructor
    · rw [← h, ← Matrix.mul_assoc, swap_mul_edgeAccept]
    · rw [← h, ← Matrix.mul_assoc, equalLabels_mul_edgeAccept, Matrix.zero_mul]
  · rintro ⟨hs, hd⟩
    rw [edgeAccept, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hd, sub_zero,
      Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hs, ← two_smul ℂ,
      inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

variable {β : Type*} [Fintype β]

-- Range inclusion is the only relation needed between the physical and local tests.
-- The complement reverses this inclusion, so the local rejection is a subevent.
private theorem mass_reject_le_of_range_le {α : Type*} [Fintype α] [DecidableEq α]
    (ψ : Matrix α β ℂ) {P Q : Matrix α α ℂ} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hsub : LinearMap.range P.toLin' ≤ LinearMap.range Q.toLin') :
    mass ((1 - Q) * ψ) ≤ mass ((1 - P) * ψ) := by
  have hid : IsIdempotentElem Q.toLin' := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hQ.isIdempotentElem.eq]
  have hfix : Q * P = P := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul]
    exact (LinearMap.IsIdempotentElem.comp_eq_right_iff hid _).mpr hsub
  apply Reserve.mass_le_of_mul_eq_left ψ hQ.one_sub hP.one_sub
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hfix, sub_self, sub_zero]

variable {F A : Type*} [Fintype F] [DecidableEq F] [Fintype A] [DecidableEq A]

/-- A physical accepting subprojector can enforce additional tests. Its rejected mass
alone controls both edge costs; there is no invariance assumption on the input. -/
theorem mass_edge_le_of_subprojector (ψ : Matrix (I → F × A) β ℂ) (i j : I)
    {P : Matrix (I → F × A) (I → F × A) ℂ} (hP : IsStarProjection P)
    (hsub : LinearMap.range P.toLin' ≤ LinearMap.range (edgeAccept F A i j).toLin') :
    mass (ψ - slotPermutation (F × A) (swap i j) * ψ) ≤ 4 * mass ((1 - P) * ψ) ∧
      mass (equalLabels F A i j * ψ) ≤ mass ((1 - P) * ψ) := by
  let φ := (1 - edgeAccept F A i j) * ψ
  have hφ : mass φ ≤ mass ((1 - P) * ψ) :=
    mass_reject_le_of_range_le ψ hP (isStarProjection_edgeAccept F A i j) hsub
  constructor
  · -- Only the rejected amplitude moves, and the swap preserves its norm.
    have heq : ψ - slotPermutation (F × A) (swap i j) * ψ =
        φ - slotPermutation (F × A) (swap i j) * φ := by
      unfold φ
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc,
        swap_mul_edgeAccept, sub_sub_sub_cancel_right]
    rw [heq]
    refine (State.mass_sub_le _ _).trans ?_
    rw [mass_slotPermutation_mul]
    linarith only [hφ]
  · -- The collision projection kills the accepted branch and contracts the rest.
    have heq : equalLabels F A i j * φ = equalLabels F A i j * ψ := by
      unfold φ
      rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, equalLabels_mul_edgeAccept,
        sub_zero]
    rw [← heq]
    exact (State.mass_project_le (isStarProjection_equalLabels F A i j) φ).trans hφ

-- On legal rows the loss is the symmetry displacement. On illegal rows the entire
-- input is discarded, so it suffices to add the two separate failure masses.
private theorem mass_packet_loss_le_add (ψ : Matrix (I → F × A) β ℂ) :
    mass ((1 - packetAccept I F A) * ψ) ≤
      mass ((1 - distinctLabels I F A) * ψ) + mass ((1 - symmetrizer I (F × A)) * ψ) := by
  simp only [mass, ← Finset.sum_add_distrib, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply,
    packetAccept_mul_apply, distinctLabels_mul_apply]
  refine Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ ?_
  split
  · exact le_add_of_nonneg_left (sq_nonneg _)
  · exact le_add_of_nonneg_right (sq_nonneg _)

-- The collision cost contributes powers two and six, and symmetry contributes four.
private theorem soft_cost_le {n e : ℝ} (hn : 1 ≤ n) (he : 0 ≤ e) :
    n ^ 2 * (2 * (e + 16 * n ^ 4 * e)) + 16 * n ^ 4 * e ≤ 100 * n ^ 6 * e := by
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by decide : 2 ≤ 6)) he
  have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by decide : 4 ≤ 6)) he
  linarith only [h₂, h₄, show 0 ≤ n ^ 6 * e by positivity]

/-- With at most one slot every word is legal and every permutation acts trivially.
The loss is exactly zero even without a graph or an error budget. -/
theorem mass_one_sub_packetAccept_eq_zero_of_subsingleton [Subsingleton I]
    (ψ : Matrix (I → F × A) β ℂ) : mass ((1 - packetAccept I F A) * ψ) = 0 := by
  have h : packetAccept I F A * ψ = ψ := by
    apply (packetAccept_mul_eq_iff ψ).mpr
    constructor
    · intro x r σ
      rw [show x ∘ σ = x from funext fun i ↦ congrArg x (Subsingleton.elim (σ i) i)]
    · intro x _ hx
      exact (hx (fun _ _ _ ↦ Subsingleton.elim _ _)).elim
  rw [Matrix.sub_mul, Matrix.one_mul, h, sub_self]
  simp only [mass, Matrix.zero_apply, norm_zero, sq, zero_mul, Finset.sum_const_zero]

variable {G : SimpleGraph I}

/-- On one connected wire-role block, small displacement and collision mass on each
allowed edge suffice for the symmetric distinct-label packet test. The result includes
singletons and unnormalized states entangled with an arbitrary finite reference. -/
theorem mass_one_sub_packetAccept_le (hG : G.Connected) (ψ : Matrix (I → F × A) β ℂ)
    {e : ℝ} (he : 0 ≤ e)
    (hs : ∀ i j, G.Adj i j → mass (ψ - slotPermutation (F × A) (swap i j) * ψ) ≤ 4 * e)
    (hd : ∀ i j, G.Adj i j → mass (equalLabels F A i j * ψ) ≤ e) :
    mass ((1 - packetAccept I F A) * ψ) ≤ 100 * (Fintype.card I : ℝ) ^ 6 * e := by
  have := hG.nonempty
  have hn : 1 ≤ (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  exact (mass_packet_loss_le_add ψ).trans ((add_le_add
    (mass_one_sub_distinctLabels_le hG ψ he hs hd)
    (mass_one_sub_symmetrizer_le hG ψ he hs)).trans (soft_cost_le hn he))

/-- Each edge may be covered by a different accepting subprojector or by the same
physical check. No local or global displacement equation is required of the state. -/
theorem mass_one_sub_packetAccept_le_of_subprojectors (hG : G.Connected)
    (ψ : Matrix (I → F × A) β ℂ) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i j, G.Adj i j → ∃ P : Matrix (I → F × A) (I → F × A) ℂ,
      IsStarProjection P ∧ LinearMap.range P.toLin' ≤ LinearMap.range (edgeAccept F A i j).toLin' ∧
      mass ((1 - P) * ψ) ≤ e) :
    mass ((1 - packetAccept I F A) * ψ) ≤ 100 * (Fintype.card I : ℝ) ^ 6 * e := by
  refine mass_one_sub_packetAccept_le hG ψ he ?_ ?_
  · intro i j hij
    obtain ⟨P, hP, hsub, hcost⟩ := h i j hij
    exact (mass_edge_le_of_subprojector ψ i j hP hsub).1.trans
      (mul_le_mul_of_nonneg_left hcost (by norm_num))
  · intro i j hij
    obtain ⟨P, hP, hsub, hcost⟩ := h i j hij
    exact (mass_edge_le_of_subprojector ψ i j hP hsub).2.trans hcost

end SpectralSoundness.Packets

end
