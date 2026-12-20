/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Exposure
import SpectralSoundness.Physical.Branch

/-!
# Observing success only on the tested row

An input occurrence sees the cloud operations on its own ports. For each of the two
readouts, absorb all other operations into the reference by isometry. The row projection
also acts trivially there, so the two local descriptions use the same spectator words.

* `fiber_wireTensor_ite` places factors on a subset and keeps the complement unchanged.
* `mass_embedOperator_readSuccess_project_le` compares any logical test on the successful
  branch to that test on the full joint decoder. Taking the logical pass test will bound
  the cost of the other branches by the row loss alone.
-/

public section

namespace SpectralSoundness.Physical.Plan

open State
open scoped Matrix

-- The identity on spectator words is a product of the individual idle identities.
-- Thus the selected factors act on each reference column separately.
private theorem fiber_wireTensor_ite {K E : Type} [Fintype K] [DecidableEq K]
    {A : K → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    (s : K → Prop) [DecidablePred s] (P : ∀ j, Matrix (A j) (A j) ℂ)
    (ψ : Matrix (∀ j, A j) E ℂ) :
    fiber (Equiv.piEquivPiSubtypeProd s A)
        (wireTensor (fun j ↦ if s j then P j else 1) * ψ) =
      wireTensor (fun j : Subtype s ↦ P j) * fiber (Equiv.piEquivPiSubtypeProd s A) ψ := by
  have h : wireTensor (fun j ↦ if s j then P j else 1) =
      recoveryTest (Equiv.piEquivPiSubtypeProd s A) (wireTensor (fun j : Subtype s ↦ P j)) := by
    ext x y
    rw [wireTensor_split s]
    simp only [ite_eq_left (Subtype.property (p := s) _),
      ite_eq_right (Subtype.property (p := fun j ↦ ¬ s j) _), wireTensor_one]
    rfl
  rw [h]
  exact recoverWithReference_recoveryTest_mul _ _ _

variable {N G B g : ℕ} {F I E : Type} (p : Plan N G B g F I)
    [Field F] [Fintype F] [DecidableEq F] [Fintype E] (hG : 2 ≤ G)
    (heavy : Finset (Fin N)) (keep : Fin N → Finset (Fin N)) (i : I) (seed : F × F)

/-- The measured all-success contribution is present in the joint decoder for every
logical test on the row. No lightness or success is required on a spectator wire. -/
theorem mass_embedOperator_readSuccess_project_le (ψ : Matrix p.Word E ℂ)
    (hl : ∀ a, (p.row i).ports a ∉ heavy) (H : QuditOperator 2 (Fin (p.row i).arity)) :
    mass (embedOperator (p.row i).ports H *
        p.readSuccess keep hG seed (p.project keep i ψ)) ≤
      mass (embedOperator (p.row i).ports H * p.decode hG heavy keep seed ψ) := by
  classical
  let s := fun x ↦ x ∈ Set.range (p.row i).ports
  let _ : DecidablePred s := fun _ ↦ Classical.propDecidable _
  let _ : Fintype (Subtype s) := Subtype.fintype s
  have hs : ∀ x : Subtype s, x.val ∉ heavy := by
    rintro ⟨x, a, rfl⟩
    exact hl a
  let U := fun x ↦ basisInclusion (p.successBasis keep x hG seed)
  have hU : ∀ x, (U x)ᴴ * U x = 1 := fun _ ↦ basisInclusion_conjTranspose_mul_self _
  -- The omitted dilations differ, but each preserves mass for this fixed seed.
  rw [readSuccess, decode, State.mass_embedOperator_decode (p.row i).ports hU,
    State.mass_embedOperator_decode (p.row i).ports (p.decodeWire_isometry hG heavy keep seed)]
  -- Use the same decision procedure for the support in the projector and the fiber.
  have hrow : p.rowPass keep i =
      wireTensor (fun x ↦ if s x then p.componentAccept keep x else 1) := by
    unfold rowPass
    apply congrArg wireTensor
    funext x
    exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [project, hrow, fiber_wireTensor_ite]
  let ports := (Equiv.ofInjective (p.row i).ports (p.row i).ports.injective).symm.arrowCongr
    (Equiv.refl (Fin 2))
  exact p.mass_mul_decode_success_le hG heavy keep seed (K := Subtype s) Subtype.val hs
    (fiber (Equiv.piEquivPiSubtypeProd s p.Cloud) ψ) (H.submatrix id ports)

end SpectralSoundness.Physical.Plan

end
