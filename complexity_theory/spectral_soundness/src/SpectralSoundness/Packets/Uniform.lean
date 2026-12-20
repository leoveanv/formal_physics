/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Packets.Sorting
public import SpectralSoundness.ShareCode.Isometry

/-!
# Coherent placement of a full label set

For one wire and role, a payload word is indexed by labels, not by physical slots. Sum
its placements over all bijections from slots to labels. The labels distinguish the
summands even when payload values coincide. Consequently the adjoint can contract a
column by reading just these placements, without summing over illegal words.

* `uniformPlacement_conjTranspose_mul_self` normalizes this map for equal finite sizes.
* `sortedSlice_uniformPlacement_mul` recovers the input amplitudes up to one common
  scalar, keeping every reference column. Duplicate labels have zero amplitude.
* `packetAccept_mul_uniformPlacement` gives whole-block acceptance, used to deduce
  acceptance on arbitrary subsets of slots in `Packets.Honest`.
-/

public section

namespace SpectralSoundness.Packets

open ShareCode
open scoped Matrix

variable {I F A R : Type*} [Fintype F]

/-- Place all labels, using the full sector so that the payload needs no subtype indices. -/
@[expose] def placeAll (e : I ≃ F) (a : F → A) : I → F × A :=
  let labels : ↥(Finset.univ : Finset F) ≃ F := Equiv.subtypeUnivEquiv Finset.mem_univ
  place (e.trans labels.symm) (a ∘ Subtype.val)

/-- The bijection selects the label and its entire payload together. -/
theorem placeAll_apply (e : I ≃ F) (a : F → A) (i : I) :
    placeAll e a i = (e i, a (e i)) := rfl

/-- A placed word determines both the placement and the input word, even if some
payloads are identical. This is the orthogonality needed for coherent placement. -/
theorem placeAll_eq_iff {e d : I ≃ F} {a b : F → A} :
    placeAll e a = placeAll d b ↔ e = d ∧ a = b := by
  constructor
  · intro h
    have he : e = d := Equiv.ext fun i ↦ congrArg Prod.fst (congrFun h i)
    subst d
    refine ⟨rfl, funext fun l ↦ ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective l
    exact congrArg Prod.snd (congrFun h i)
  · rintro ⟨rfl, rfl⟩
    rfl

variable [Fintype I] [DecidableEq I] [DecidableEq F] [DecidableEq A]

/-- Superpose every bijection with the same positive real amplitude. Equal cardinalities
are needed for normalization, not for the entry formula. -/
@[expose] noncomputable def uniformPlacement (I F A : Type*) [Fintype I] [DecidableEq I]
    [Fintype F] [DecidableEq F] [DecidableEq A] : Matrix (I → F × A) (F → A) ℂ :=
  Matrix.of fun x a ↦ ∑ e : I ≃ F, if x = placeAll e a then uniformAmplitude (I ≃ F) else 0

/-- Each summand places one entire word, not independent choices for its slots. -/
theorem uniformPlacement_apply (x : I → F × A) (a : F → A) :
    uniformPlacement I F A x a =
      ∑ e : I ≃ F, if x = placeAll e a then uniformAmplitude (I ≃ F) else 0 := rfl

/-- On a placed row the placement sum has a single possible contributor. -/
theorem uniformPlacement_placeAll (e : I ≃ F) (a b : F → A) :
    uniformPlacement I F A (placeAll e a) b = if a = b then uniformAmplitude (I ≃ F) else 0 := by
  rw [uniformPlacement_apply, Fintype.sum_eq_single e]
  · simp only [placeAll_eq_iff, true_and]
  · exact fun d hd ↦ ite_eq_right fun h ↦ hd (placeAll_eq_iff.mp h).1.symm

/-- No placement contributes to a row with repeated labels. -/
theorem uniformPlacement_eq_zero {x : I → F × A} (hx : ¬ Function.Injective (Prod.fst ∘ x))
    (a : F → A) : uniformPlacement I F A x a = 0 := by
  refine Finset.sum_eq_zero fun e _ ↦ ite_eq_right fun h ↦ hx ?_
  rw [h]
  exact e.injective

variable [Fintype A]

/-- The adjoint reads one row per placement of the specified payload word. -/
theorem uniformPlacement_conjTranspose_mul_apply (ψ : Matrix (I → F × A) R ℂ) (a : F → A)
    (r : R) :
    ((uniformPlacement I F A)ᴴ * ψ) a r =
      ∑ e : I ≃ F, star (uniformAmplitude (I ≃ F)) * ψ (placeAll e a) r := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, uniformPlacement_apply, star_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [apply_ite star, star_zero, ite_mul, zero_mul, Fintype.sum_ite_eq']

/-- Orthogonal placements give an exact isometry, including for the empty label set. -/
theorem uniformPlacement_conjTranspose_mul_self (h : Fintype.card I = Fintype.card F) :
    (uniformPlacement I F A)ᴴ * uniformPlacement I F A = 1 := by
  have : Nonempty (I ≃ F) := Fintype.card_eq.mp h
  ext a b
  rw [uniformPlacement_conjTranspose_mul_apply, Matrix.one_apply]
  by_cases hab : a = b
  · simp only [uniformPlacement_placeAll, hab, ite_true, star_uniformAmplitude_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · simp only [uniformPlacement_placeAll, hab, ite_false, mul_zero, Finset.sum_const_zero]

/-- Every placement carries the same multiple of the input amplitude. The reference
can include other wires, roles, and purifying registers. -/
theorem uniformPlacement_mul_placeAll (ψ : Matrix (F → A) R ℂ) (e : I ≃ F) (a : F → A)
    (r : R) :
    (uniformPlacement I F A * ψ) (placeAll e a) r = uniformAmplitude (I ≃ F) * ψ a r := by
  simp only [Matrix.mul_apply, uniformPlacement_placeAll, ite_mul, zero_mul, Fintype.sum_ite_eq]

/-- In the sorting coordinates the entire payload-reference matrix is recovered at
any placement, with no phase depending on the placement or the payload. -/
theorem sortedSlice_uniformPlacement_mul (ψ : Matrix (F → A) R ℂ)
    (e : I ≃ ↥(Finset.univ : Finset F)) (a : F → A) (r : R) :
    sortedSlice (uniformPlacement I F A * ψ) e (a ∘ Subtype.val) r =
      uniformAmplitude (I ≃ F) * ψ a r := by
  let labels : ↥(Finset.univ : Finset F) ≃ F := Equiv.subtypeUnivEquiv Finset.mem_univ
  exact uniformPlacement_mul_placeAll ψ (e.trans labels) a r

/-- Arbitrary superpositions retain zero amplitude at every collision row. -/
theorem uniformPlacement_mul_eq_zero (ψ : Matrix (F → A) R ℂ) {x : I → F × A}
    (hx : ¬ Function.Injective (Prod.fst ∘ x)) (r : R) :
    (uniformPlacement I F A * ψ) x r = 0 := by
  simp only [Matrix.mul_apply, uniformPlacement_eq_zero hx, zero_mul, Finset.sum_const_zero]

/-- A slot permutation only reindexes the placement sum. Together with absence of
collisions this puts every column in the accepting subspace. -/
theorem packetAccept_mul_uniformPlacement (I F A : Type*) [Fintype I] [DecidableEq I]
    [Fintype F] [DecidableEq F] [Fintype A] [DecidableEq A] :
    packetAccept I F A * uniformPlacement I F A = uniformPlacement I F A := by
  refine (packetAccept_mul_eq_iff _).mpr ⟨?_, fun _ a hx ↦ uniformPlacement_eq_zero hx a⟩
  intro x a σ
  rw [uniformPlacement_apply, uniformPlacement_apply]
  -- Undo the permutation on the slot side of the bijection, never on the payload.
  let t := Equiv.equivCongr σ (Equiv.refl F)
  refine Fintype.sum_equiv t _ _ fun e ↦ ?_
  have he : x ∘ σ = placeAll e a ↔ x = placeAll (t e) a :=
    σ.symm.comp_symm_eq (placeAll e a) x
  simp only [he]

end SpectralSoundness.Packets

end
