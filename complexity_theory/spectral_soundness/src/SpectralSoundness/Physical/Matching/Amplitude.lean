/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Exposure.Reference
import SpectralSoundness.Hamiltonian.EnergyBounds

/-!
# A single rejected decoder amplitude

Expand the success isometry in the packet basis before taking any squared norms.
A fixed output row and reference fix all decoder records and all unobserved bits,
but allow coherent interference among the tested bits.

* `referenceWeight` selects this precise fiber of the decoded state.
* `logicalProjector_readSuccess_apply` sums the original input amplitudes in this
  fiber against the entries of the logical row in its port order.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open State Hamiltonian

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I)
    [Field F] [DecidableEq F] (keep : Fin N → Finset (Fin N)) (i : I)
    (hG : 2 ≤ G) (seed : F × F)

variable (b : Fin N → Fin 2) (r : ∀ x, p.SuccessReference keep x)

open Classical in
/-- The coefficient of the unchanged records and idle logical wires, at one specified
output. In particular it does not demand equality of the tested qubits. -/
noncomputable def referenceWeight (c : p.Word) : ℂ :=
  if (∀ x, r x = (p.successBasis keep x hG seed (c x)).2) ∧
    (∀ x, x ∉ Set.range (p.row i).ports → b x = p.successBits keep hG seed c x)
  then 1 else 0

open Classical in
-- Tensoring basis injections gives a single Kronecker delta on the full output.
private theorem success_entry (c : p.Word) :
    wireTensor (fun x ↦ basisInclusion (p.successBasis keep x hG seed))
      (fun x ↦ (b x, r x)) c =
    if b = p.successBits keep hG seed c then
      if ∀ x, r x = (p.successBasis keep x hG seed (c x)).2 then 1 else 0
    else 0 := by
  rw [wireTensor_apply]
  by_cases hb : b = p.successBits keep hG seed c
  · rw [ite_eq_left hb]
    split
    next hr =>
      refine Finset.prod_eq_one fun x _ ↦ ?_
      rw [basisInclusion_apply, ite_eq_left (Prod.ext (congrFun hb x) (hr x))]
    next hr =>
      obtain ⟨x, hx⟩ := not_forall.mp hr
      apply Finset.prod_eq_zero (Finset.mem_univ x)
      rw [basisInclusion_apply, ite_eq_right (fun h ↦ hx (congrArg Prod.snd h))]
  · rw [ite_eq_right hb]
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hb
    apply Finset.prod_eq_zero (Finset.mem_univ x)
    rw [basisInclusion_apply, ite_eq_right (fun h ↦ hx (congrArg Prod.fst h))]

variable [Fintype F] {E : Type}

/-- Matrix entry of the actual logical reject following the joint readout, with
no partial trace, probability division or product-state hypothesis. -/
theorem logicalProjector_readSuccess_apply (ψ : Matrix p.Word E ℂ) (e : E) :
    ((p.logicalProjector i).1 * p.readSuccess keep hG seed ψ) b (r, e) =
      ∑ c, p.referenceWeight keep i hG seed b r c *
        (p.row i).reject.val (b ∘ (p.row i).ports)
          (p.successBits keep hG seed c ∘ (p.row i).ports) * ψ c e := by
  classical
  rw [Matrix.mul_apply]
  simp only [readSuccess, State.decode_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.sum_eq_single (p.successBits keep hG seed c)]
  · rw [success_entry, ite_eq_left rfl]
    change embedOperator (p.row i).ports (p.row i).reject.val b
      (p.successBits keep hG seed c) * _ = _
    rw [embedOperator_entry, referenceWeight]
    rw [ite_and]
    split_ifs <;> simp only [zero_mul, one_mul, mul_zero]
  · intro a ha
    rw [success_entry, ite_eq_right ha, zero_mul, mul_zero]

end SpectralSoundness.Physical.Plan

end
