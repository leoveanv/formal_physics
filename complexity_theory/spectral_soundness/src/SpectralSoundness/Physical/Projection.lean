/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Block
public import SpectralSoundness.Physical.Symmetry
public import SpectralSoundness.State.Locality

/-!
# Projecting only the clouds of the row under analysis

The decoder acts on every wire. The probability of simultaneous success on all
wires need not be large. For a given row, project only its wires onto the symmetric,
collision-free subspaces of their kept slots. The projected state is not normalized.

* `rowPass` and `project` act in cloud coordinates. Other wires are spectators.
* `projectSites` returns the projected amplitudes to the physical sites.
* `loss` measures discarded squared mass, including all references.
-/

public section

namespace SpectralSoundness.Physical.Plan

open State

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I)
    [Fintype F] [DecidableEq F] (keep : Fin N → Finset (Fin N)) (i : I)

/-- Use the component projector on the wires in this row and leave all other wires
unchanged. This is a device for the proof, not another priced outcome. -/
@[expose] noncomputable def rowPass :
    Matrix (∀ x, p.Cloud x) (∀ x, p.Cloud x) ℂ := by
  classical
  exact wireTensor fun x ↦ if x ∈ Set.range (p.row i).ports then p.componentAccept keep x else 1

/-- All factors act on separate source wires. -/
theorem rowPass_projector : IsStarProjection (p.rowPass keep i) := by
  classical
  apply isStarProjection_wireTensor
  intro x
  split
  · exact p.isStarProjection_componentAccept keep x
  · exact IsStarProjection.one _

variable {E : Type}

/-- Successful branch in cloud coordinates, without conditioning. -/
@[expose] noncomputable def project (ψ : Matrix (∀ x, p.Cloud x) E ℂ) :
    Matrix (∀ x, p.Cloud x) E ℂ := p.rowPass keep i * ψ

/-- Successful branch of the site-basis word, with the original reference. -/
@[expose] noncomputable def projectSites (ψ : Matrix (Fin N → Fin p.dimension) E ℂ) :
    Matrix (Fin N → Fin p.dimension) E ℂ :=
  (p.project keep i (p.regroupState ψ)).submatrix p.regroup id

/-- Squared norm lost to component failures in the observed row. -/
@[expose] noncomputable def loss [Fintype E] (ψ : Matrix (Fin N → Fin p.dimension) E ℂ) : ℝ :=
  mass (ψ - p.projectSites keep i ψ)

/-- Projecting the relevant wires twice gives the same branch. -/
theorem rowPass_project (ψ : Matrix (∀ x, p.Cloud x) E ℂ) :
    p.rowPass keep i * p.project keep i ψ = p.project keep i ψ := by
  unfold project
  rw [← Matrix.mul_assoc, (p.rowPass_projector keep i).isIdempotentElem.eq]

/-- The physical comparison and the decoder use the identical projected state. -/
theorem regroupState_projectSites (ψ : Matrix (Fin N → Fin p.dimension) E ℂ) :
    p.regroupState (p.projectSites keep i ψ) = p.project keep i (p.regroupState ψ) := by
  ext x e
  simp only [regroupState, projectSites, Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq]

/-- Subtracting the projected state computes the complementary projective event,
also when the input vector is not normalized. -/
theorem loss_eq [Fintype E] (ψ : Matrix (Fin N → Fin p.dimension) E ℂ) :
    p.loss keep i ψ = mass ((1 - p.rowPass keep i) * p.regroupState ψ) := by
  rw [loss, ← p.mass_regroupState, Matrix.sub_mul, Matrix.one_mul]
  change mass (p.regroupState ψ - p.regroupState (p.projectSites keep i ψ)) = _
  rw [regroupState_projectSites]
  rfl

end SpectralSoundness.Physical.Plan

end
