/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Plan
public import SpectralSoundness.Packets.Honest

/-!
# Uniform placement in the physical site basis

Start from one joint amplitude table indexed by all payload registers. One independent
bijection per wire and role assigns the labels to slots. The bijection moves an entire
packet, including the payload table indexed by the second coordinate of a copy.

* `placed` pulls the uniform superposition of placements back to the physical sites.
* `placed_placedWord` evaluates this vector at a specified family of bijections. The
  same nonzero coefficient multiplies every payload amplitude in every placement.
* `bijective_labels_of_placed_ne_zero` excludes all other label words. The plan's row
  sums are what turn absence of collisions into coverage of the entire field.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open Packets ShareCode
open scoped Matrix

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I)

/-- A legal placement specifies the label at every slot, separately for each wire-role. -/
abbrev Placement := (x : Fin N) → Fin (2 * G - 1) → CloudSlots p.count x ≃ F

/-- Row sums and the field indexing supply one concrete placement in each block. -/
def slotLabelEquiv (x : Fin N) : CloudSlots p.count x ≃ F :=
  (cloudSlotsEquiv p.count p.rowSum x).trans p.index.symm

variable [Fintype F]

/-- Place a full payload assignment at the chosen bijections and pack it into sites. -/
def placedWord (d : p.Placement) (a : Fin N × Fin (2 * G - 1) → F → F → F) :
    Fin N → Fin p.dimension :=
  p.regroup.symm (fun x j ↦ placeAll (d x j) (a (x, j)))

/-- The cloud coordinates recover the complete packets, including their common label. -/
theorem regroup_placedWord (d : p.Placement) (a : Fin N × Fin (2 * G - 1) → F → F → F) :
    p.regroup (p.placedWord d a) = fun x j ↦ placeAll (d x j) (a (x, j)) :=
  p.regroup.apply_symm_apply _

variable [DecidableEq F]

/-- Every tuple of placements has this amplitude, with one normalizing factor per block. -/
noncomputable def placementAmplitude : ℂ :=
  ∏ k : Fin N × Fin (2 * G - 1), uniformAmplitude (CloudSlots p.count k.1 ≃ F)

/-- Every block has at least one bijection, so no factor in the product vanishes. -/
theorem placementAmplitude_ne_zero : p.placementAmplitude ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
  have : Nonempty (CloudSlots p.count k.1 ≃ F) := ⟨p.slotLabelEquiv k.1⟩
  intro h
  have hn := star_uniformAmplitude_mul (CloudSlots p.count k.1 ≃ F)
  rw [h, mul_zero] at hn
  exact inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hn.symm

variable (v : (Fin N × Fin (2 * G - 1) → F → F → F) → ℂ)

/-- Coherently place a joint payload state, then undo the change from sites to clouds. -/
noncomputable def placed (z : Fin N → Fin p.dimension) : ℂ :=
  (uniformBlocks (fun k : Fin N × Fin (2 * G - 1) ↦ CloudSlots p.count k.1) F (F → F) *ᵥ v)
    (fun k ↦ p.regroup z k.1 k.2)

/-- Fixed labels leave exactly one contributing placement for the entire payload word. -/
theorem placed_placedWord (d : p.Placement) (a : Fin N × Fin (2 * G - 1) → F → F → F) :
    p.placed v (p.placedWord d a) = p.placementAmplitude * v a := by
  rw [placed, regroup_placedWord]
  exact uniformBlocks_mul_placeAll
    (I := fun k : Fin N × Fin (2 * G - 1) ↦ CloudSlots p.count k.1)
    (Matrix.replicateCol Unit v) (fun k ↦ d k.1 k.2) a ()

/-- Collision rows have zero amplitude regardless of the payload state. -/
theorem placed_eq_zero_of_not_injective (z : Fin N → Fin p.dimension)
    (x : Fin N) (j : Fin (2 * G - 1)) (h : ¬ Function.Injective (Prod.fst ∘ p.regroup z x j)) :
    p.placed v z = 0 :=
  uniformBlocks_mul_eq_zero (I := fun k : Fin N × Fin (2 * G - 1) ↦ CloudSlots p.count k.1)
    (Matrix.replicateCol Unit v) (x := fun k ↦ p.regroup z k.1 k.2) (x, j) h ()

/-- Every nonzero coefficient has all labels exactly once in every wire-role block. -/
theorem bijective_labels_of_placed_ne_zero {z : Fin N → Fin p.dimension} (hz : p.placed v z ≠ 0)
    (x : Fin N) (j : Fin (2 * G - 1)) : Function.Bijective (Prod.fst ∘ p.regroup z x j) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨?_, Fintype.card_congr (p.slotLabelEquiv x)⟩
  exact of_not_not fun h ↦ hz (p.placed_eq_zero_of_not_injective v z x j h)

end SpectralSoundness.Physical.Plan

end
