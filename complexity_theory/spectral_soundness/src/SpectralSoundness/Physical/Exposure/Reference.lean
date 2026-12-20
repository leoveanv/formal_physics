/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Exposure.Permutation

/-!
# Placement symmetry with an arbitrary reference

The successful basis readout sends each word to a logical string and a joint record.
For a row-pass vector, independently permuting the retained packets on that row
preserves the input coefficient. The resulting readout merely permutes columns,
even after restricting to an event transported along with the word.

* `legalFor_of_rowPass` removes collisions only on the tested wires.
* `readSuccess_eq_sum` groups amplitudes by the complete readout record.
* `successCost_permuteWord` transports an event without changing its logical cost.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open State

variable {N G B g : ℕ} {F I E : Type} (p : Plan N G B g F I)
    (keep : Fin N → Finset (Fin N)) [DecidableEq F]

/-- Apply the designated sector action independently to each wire of the word. -/
noncomputable def permuteWord (σ : ∀ x, p.SlotAction keep x) : Equiv.Perm p.Word :=
  Equiv.piCongrRight fun x ↦ p.permuteCloud keep x (σ x)

/-- A placement change cannot affect the sector controlling any port's readout. -/
theorem componentLabels_permuteWord (σ : ∀ x, p.SlotAction keep x) (c : p.Word) (x : Fin N) :
    p.componentLabels keep x (p.permuteWord keep σ c x) = p.componentLabels keep x (c x) :=
  p.componentLabels_permuteCloud keep x (σ x) (c x)

variable (i : I) [Fintype F]

/-- Nonzero coefficients on a row-pass vector have distinct labels at every
observed role. There is no condition on the other wires. -/
theorem legalFor_of_rowPass {φ : Matrix p.Word E ℂ} (hφ : p.rowPass keep i * φ = φ)
    {c : p.Word} {e : E} (hc : φ c e ≠ 0) : p.legalFor keep i c := by
  classical
  intro a j
  by_contra hn
  apply hc
  rw [← hφ, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun d _ ↦ mul_eq_zero_of_left ?_ _
  rw [rowPass, wireTensor_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ ((p.row i).ports a))
  rw [ite_eq_left (show (p.row i).ports a ∈ Set.range (p.row i).ports from ⟨a, rfl⟩)]
  exact p.componentAccept_apply_eq_zero keep _ _ _ j hn

/-- The row projector enforces coefficient equality in each legal orbit, not just
a symmetry of its marginal distribution on classical records. -/
theorem rowPass_permuteWord (σ : ∀ x, p.SlotAction keep x)
    (hσ : ∀ x, x ∉ Set.range (p.row i).ports → σ x = fun _ _ ↦ Equiv.refl _)
    {φ : Matrix p.Word E ℂ} (hφ : p.rowPass keep i * φ = φ) (c : p.Word) (e : E) :
    φ (p.permuteWord keep σ c) e = φ c e := by
  classical
  rw [← hφ, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun d _ ↦ congrArg (· * φ d e) ?_
  rw [rowPass, wireTensor_apply, wireTensor_apply]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  change (if x ∈ Set.range (p.row i).ports then p.componentAccept keep x else 1)
    (p.permuteCloud keep x (σ x) (c x)) (d x) = _
  split
  · exact p.componentAccept_apply_perm keep x (c x) (d x)
      (σ x (p.componentLabels keep x (c x)))
  · rename_i hx
    rw [hσ x hx, permuteCloud_refl]

variable [Field F] (hG : 2 ≤ G) (seed : F × F)

/-- The logical basis string prior to applying the input projector. -/
noncomputable def successBits (c : p.Word) : Fin N → Fin 2 :=
  fun x ↦ (p.successBasis keep x hG seed (c x)).1

/-- The placement, labels and all readout garbage, without the output qubits. -/
noncomputable def successRecord (c : p.Word) : ∀ x, p.SuccessReference keep x :=
  fun x ↦ (p.successBasis keep x hG seed (c x)).2

open scoped Classical in
/-- Each column sums coherently over its own record. The original reference
is never combined with a different value of that reference. -/
theorem readSuccess_eq_sum (ψ : Matrix p.Word E ℂ) (b : Fin N → Fin 2)
    (r : ∀ x, p.SuccessReference keep x) (e : E) :
    p.readSuccess keep hG seed ψ b (r, e) =
      ∑ c, if b = p.successBits keep hG seed c ∧ r = p.successRecord keep hG seed c
        then ψ c e else 0 := by
  rw [readSuccess, State.decode_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [wireTensor_apply, basisInclusion_apply, Fintype.prod_boole, ite_mul, one_mul,
    zero_mul]
  apply ite_cond_congr
  simp only [successBits, successRecord, funext_iff, Prod.ext_iff, forall_and]

-- Retain all the logical bits while changing only the column index.
private theorem readSuccess_permuteWord (σ : ∀ x, p.SlotAction keep x)
    (ψ : Matrix p.Word E ℂ) :
    p.readSuccess keep hG seed (ψ.submatrix (p.permuteWord keep σ) id) =
      (p.readSuccess keep hG seed ψ).submatrix id
        ((Equiv.piCongrRight fun x ↦ p.permuteSuccess keep x (σ x)).prodCongr
          (Equiv.refl E)) := by
  classical
  ext b ⟨r, e⟩
  let ρ := Equiv.piCongrRight fun x ↦ p.permuteSuccess keep x (σ x)
  change p.readSuccess keep hG seed _ b (r, e) = p.readSuccess keep hG seed ψ b (ρ r, e)
  rw [readSuccess_eq_sum, readSuccess_eq_sum, ← Equiv.sum_comp (p.permuteWord keep σ)
    (fun c ↦ if b = p.successBits keep hG seed c ∧ ρ r = p.successRecord keep hG seed c
      then ψ c e else 0)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hb : p.successBits keep hG seed (p.permuteWord keep σ c) =
      p.successBits keep hG seed c := by
    funext x
    have h := congrArg Prod.fst (p.successBasis_permuteCloud keep x (σ x) hG seed (c x))
    exact h
  have hr : p.successRecord keep hG seed (p.permuteWord keep σ c) =
      ρ (p.successRecord keep hG seed c) := by
    funext x
    exact congrArg Prod.snd (p.successBasis_permuteCloud keep x (σ x) hG seed (c x))
  simp only [hb, hr, ρ.injective.eq_iff, Matrix.submatrix_apply, id_eq]

/-- Pulling an event back through any row-supported placement permutation preserves
the absolute cost. This holds for zero-mass sectors and arbitrary payloads. -/
theorem successCost_permuteWord [Fintype E] (σ : ∀ x, p.SlotAction keep x)
    (hσ : ∀ x, x ∉ Set.range (p.row i).ports → σ x = fun _ _ ↦ Equiv.refl _)
    {φ : Matrix p.Word E ℂ} (hφ : p.rowPass keep i * φ = φ) (event : p.Word → Prop) :
    p.successCost keep i hG seed (p.restrictWord (event ∘ p.permuteWord keep σ) φ) =
      p.successCost keep i hG seed (p.restrictWord event φ) := by
  have hp : p.restrictWord (event ∘ p.permuteWord keep σ) φ =
      (p.restrictWord event φ).submatrix (p.permuteWord keep σ) id := by
    ext c e
    simp only [restrictWord, Matrix.of_apply, Function.comp_apply, Matrix.submatrix_apply, id_eq,
      p.rowPass_permuteWord keep i σ hσ hφ]
  rw [hp, successCost, readSuccess_permuteWord, successCost]
  let ρ := (Equiv.piCongrRight fun x ↦ p.permuteSuccess keep x (σ x)).prodCongr (Equiv.refl E)
  let ψ := p.readSuccess keep hG seed (p.restrictWord event φ)
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact ρ.sum_comp (fun r ↦ ‖((p.logicalProjector i).1 * ψ) b r‖ ^ 2)

end SpectralSoundness.Physical.Plan

end
