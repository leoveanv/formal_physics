/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.DecodeWire

/-!
# One joint decoded state for all input rows

For a fixed seed apply the cloud dilations on every wire in parallel. Their records join
the original reference, so an input check acts only on the output qubits. Mixing over
seeds then requires one additional reference coordinate, not a separate seed per wire.

* `regroupState` takes physical site amplitudes to cloud coordinates without changing mass.
* `decode` uses one fixed seed everywhere and `mass_decode` proves trace preservation.
* `uniformDecode` keeps the common uniform seed in the reference. The cost of any
  operator on this state is the arithmetic mean of its fixed-seed costs.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open ShareCode

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I)
    [Fintype F] [DecidableEq F] {E : Type*}

/-- Read every packet at its original physical slot, now grouped by logical source. -/
def regroupState (ψ : Matrix (Fin N → Fin p.dimension) E ℂ) : Matrix (∀ x, p.Cloud x) E ℂ :=
  ψ.submatrix p.regroup.symm id

/-- Regrouping neither traces out a packet nor assumes the state came from an encoding. -/
theorem mass_regroupState [Fintype E] (ψ : Matrix (Fin N → Fin p.dimension) E ℂ) :
    mass (p.regroupState ψ) = mass ψ :=
  p.regroup.symm.sum_comp (fun a ↦ ∑ e, ‖ψ a e‖ ^ 2)

variable [Field F] (hG : 2 ≤ G) (heavy : Finset (Fin N)) (keep : Fin N → Finset (Fin N))

/-- The output columns retain every local measurement outcome and the old reference. -/
abbrev DecodeReference (E : Type*) := (∀ x, p.WireReference keep x) × E

/-- One parallel decoder, independent of which logical row will eventually be tested. -/
noncomputable def decode (seed : F × F) (ψ : Matrix (∀ x, p.Cloud x) E ℂ) :
    Matrix (Fin N → Fin 2) (p.DecodeReference keep E) ℂ :=
  State.decode (p.decodeWire hG heavy keep seed) ψ

/-- All input words contribute coherently for fixed qubit, record and reference labels. -/
theorem decode_apply (seed : F × F) (ψ : Matrix (∀ x, p.Cloud x) E ℂ)
    (b : Fin N → Fin 2) (r : ∀ x, p.WireReference keep x) (e : E) :
    p.decode hG heavy keep seed ψ b (r, e) =
      ∑ a, (∏ x, p.decodeWire hG heavy keep seed x (b x, r x) (a x)) * ψ a e :=
  State.decode_apply _ _ _ _ _

/-- Joint success amplitudes on any collection of light wires, in particular on a row
support. Each local output is given by `successBasis_apply` on a legal placement. The
right side is independent of the seed, which only selects the readout coordinates. -/
theorem decode_on_success {K : Type*} [Fintype K] [DecidableEq K] (wire : K → Fin N)
    (hx : ∀ i, wire i ∉ heavy) (seed : F × F) (ψ : Matrix (∀ i, p.Cloud (wire i)) E ℂ)
    (c : ∀ i, p.Cloud (wire i)) (e : E) :
    let y := fun i ↦ p.successBasis keep (wire i) hG seed (c i)
    State.decode (fun i ↦ p.decodeWire hG heavy keep seed (wire i)) ψ
      (fun i ↦ (y i).1) ((fun i ↦ Sum.inr (y i).2), e) =
      (State.wireTensor (fun i ↦ p.componentAccept keep (wire i)) * ψ) c e := by
  simp only [State.decode_apply, Matrix.mul_apply, State.wireTensor_apply, decodeWire_success,
    decoderPass, hx, ite_false]

/-- No branch mass is lost, even for an entangled, subnormalized input. -/
theorem mass_decode [Fintype E] (seed : F × F) (ψ : Matrix (∀ x, p.Cloud x) E ℂ) :
    mass (p.decode hG heavy keep seed ψ) = mass ψ :=
  State.mass_decode (p.decodeWire_isometry hG heavy keep seed) ψ

/-- A common uniform choice independent of the input. Its orthogonal reference tag
ensures that different seeds cannot interfere under any logical test. -/
noncomputable def uniformDecode (ψ : Matrix (∀ x, p.Cloud x) E ℂ) :
    Matrix (Fin N → Fin 2) ((F × F) × p.DecodeReference keep E) ℂ :=
  Matrix.of fun b z ↦ uniformAmplitude (F × F) * p.decode hG heavy keep z.1 ψ b z.2

-- Squaring amplitudes supplies one inverse cardinality, rather than its square root.
private theorem mass_uniform_columns {S X R : Type*} [Fintype S] [Fintype X] [Fintype R]
    (A : S → Matrix X R ℂ) :
    mass (Matrix.of fun x (z : S × R) ↦ uniformAmplitude S * A z.1 x z.2) =
      (Fintype.card S : ℝ)⁻¹ * ∑ s, mass (A s) := by
  have ha : ‖uniformAmplitude S‖ ^ 2 = (Fintype.card S : ℝ)⁻¹ := by
    rw [uniformAmplitude, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [mass, Fintype.sum_prod_type, Matrix.of_apply, norm_mul, mul_pow, ha, Finset.mul_sum]
  exact Finset.sum_comm

variable [Fintype E]

/-- Every mixed output retains the original mass. The seed space is nonempty for a field. -/
theorem mass_uniformDecode (ψ : Matrix (∀ x, p.Cloud x) E ℂ) :
    mass (p.uniformDecode hG heavy keep ψ) = mass ψ := by
  rw [uniformDecode, mass_uniform_columns (fun seed ↦ p.decode hG heavy keep seed ψ)]
  have h : (Fintype.card (F × F) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [mass_decode, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ h, one_mul]

/-- An arbitrary test on the logical outputs sees the average of its fixed-seed costs.
In particular the same mixture works for all rows, with all reset branches included. -/
theorem mass_mul_uniformDecode {Y : Type*} [Fintype Y] (H : Matrix Y (Fin N → Fin 2) ℂ)
    (ψ : Matrix (∀ x, p.Cloud x) E ℂ) :
    mass (H * p.uniformDecode hG heavy keep ψ) =
      (Fintype.card (F × F) : ℝ)⁻¹ * ∑ seed, mass (H * p.decode hG heavy keep seed ψ) := by
  rw [← mass_uniform_columns (fun seed ↦ H * p.decode hG heavy keep seed ψ)]
  apply congrArg mass
  ext y ⟨seed, z⟩
  simp only [Matrix.mul_apply, uniformDecode, Matrix.of_apply, Finset.mul_sum, mul_left_comm]

end SpectralSoundness.Physical.Plan

end
