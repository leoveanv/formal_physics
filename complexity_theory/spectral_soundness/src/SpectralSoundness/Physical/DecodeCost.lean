/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Decode
public import SpectralSoundness.State.Locality

/-!
# Testing one row of the joint decoder

The row's active ports are a subset of wires, not a new decoding choice. Move the
complementary clouds into the reference, use the same local matrices on the active
clouds, and restore the port order for the logical test. The omitted operations are
isometries for each seed, so they cannot affect this cost even through entanglement.

* `decodedRowCost` evaluates the rejection mass in these local coordinates.
* `mass_embedOperator_decode` proves exact agreement for every input and seed.
* `mass_embedOperator_uniformDecode` takes the common uniform average afterwards.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I)
    [Field F] [Fintype F] [DecidableEq F] (hG : 2 ≤ G)
    (heavy : Finset (Fin N)) (keep : Fin N → Finset (Fin N)) {E : Type*} [Fintype E]

/-- Decode only the wires used by the occurrence. The unused cloud values become
reference labels, along with all the old labels and the active decoding records. -/
noncomputable def decodedRowCost (i : I) (seed : F × F) (ψ : Matrix (∀ x, p.Cloud x) E ℂ) : ℝ :=
  let row := p.row i
  let s := fun x ↦ x ∈ Set.range row.ports
  let _ : DecidablePred s := fun _ ↦ Classical.propDecidable _
  let _ : Fintype (Subtype s) := Subtype.fintype s
  let ports := (Equiv.ofInjective row.ports row.ports.injective).symm.arrowCongr
    (Equiv.refl (Fin 2))
  let localState := State.fiber (Equiv.piEquivPiSubtypeProd s p.Cloud) ψ
  mass (row.reject.val.submatrix id ports * State.decode
    (fun x : Subtype s ↦ p.decodeWire hG heavy keep seed x) localState)

/-- The input projector on the joint decoded state costs exactly the support-only
calculation. This holds also on heavy wires, failures and partly invalid rows. -/
theorem mass_embedOperator_decode (i : I) (seed : F × F) (ψ : Matrix (∀ x, p.Cloud x) E ℂ) :
    mass (embedOperator (p.row i).ports (p.row i).reject.val * p.decode hG heavy keep seed ψ) =
      p.decodedRowCost hG heavy keep i seed ψ :=
  State.mass_embedOperator_decode (p.row i).ports (p.decodeWire_isometry hG heavy keep seed)
    (p.row i).reject.val ψ

/-- All input occurrences can be evaluated on the very same state, using the same
uniform seed law and no postselection or change of normalization. -/
theorem mass_embedOperator_uniformDecode (i : I) (ψ : Matrix (∀ x, p.Cloud x) E ℂ) :
    mass (embedOperator (p.row i).ports (p.row i).reject.val * p.uniformDecode hG heavy keep ψ) =
      (Fintype.card (F × F) : ℝ)⁻¹ * ∑ seed, p.decodedRowCost hG heavy keep i seed ψ := by
  rw [mass_mul_uniformDecode]
  simp only [mass_embedOperator_decode]

end SpectralSoundness.Physical.Plan

end
