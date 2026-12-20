/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Decode
public import SpectralSoundness.State.Channel

/-!
# The all-success columns of the decoder

On a light wire the right reference tag selects the component projection followed by
readout. This identity holds at every address, including those outside the image of the
readout. It therefore survives an arbitrary logical operation, which can mix the output
qubits but cannot mix the columns. The row comparison will use it for the logical pass
projector, keeping all columns of the complementary failure event orthogonal.

* `decodeWire_inr` identifies the entire right block of one decoder.
* `decode_success_columns` selects the simultaneous success amplitudes on light wires.
* `mass_mul_decode_success_le` retains only those columns after a logical test.
-/

public section

namespace SpectralSoundness.Physical.Plan

open State

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I)
    [Field F] [Fintype F] [DecidableEq F] (hG : 2 ≤ G)
    (heavy : Finset (Fin N)) (keep : Fin N → Finset (Fin N)) (seed : F × F)

open Classical in
/-- The failure block has no amplitude at any right tag. Even a record for which the
successful basis injection has no preimage agrees with the projected readout. -/
theorem decodeWire_inr (x : Fin N) (hx : x ∉ heavy) (b : Fin 2)
    (r : p.SuccessReference keep x) (c : p.Cloud x) :
    p.decodeWire hG heavy keep seed x (b, Sum.inr r) c =
      (basisInclusion (p.successBasis keep x hG seed) * p.componentAccept keep x) (b, r) c := by
  simp only [decodeWire, Matrix.mul_apply, Fintype.sum_sum_type, basisInclusion_apply,
    branchBasis, Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr, Prod.ext_iff,
    Sum.inr_ne_inl, and_false, ite_false, zero_mul, Finset.sum_const_zero, zero_add,
    Sum.inr.injEq, Matrix.fromRows_apply_inr, decoderPass, ite_eq_right hx]

variable {K E : Type} [Fintype K] [DecidableEq K] (wire : K → Fin N)
    (hx : ∀ j, wire j ∉ heavy) (ψ : Matrix (∀ j, p.Cloud (wire j)) E ℂ)

include hx in
open Classical in
/-- Success on the chosen wires is a selection of reference columns, not a projection
on the output qubits. The old reference can include arbitrary unobserved wires. -/
theorem decode_success_columns (b : K → Fin 2) (r : ∀ j, p.SuccessReference keep (wire j))
    (e : E) :
    State.decode (fun j ↦ p.decodeWire hG heavy keep seed (wire j)) ψ b
        (fun j ↦ Sum.inr (r j), e) =
      State.decode (fun j ↦ basisInclusion (p.successBasis keep (wire j) hG seed))
        (wireTensor (fun j ↦ p.componentAccept keep (wire j)) * ψ) b (r, e) := by
  unfold State.decode
  rw [← Matrix.mul_assoc, wireTensor_mul, fiber_apply, fiber_apply,
    Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ ↦ congrArg (· * ψ c e) ?_
  exact Finset.prod_congr rfl fun j _ ↦ p.decodeWire_inr hG heavy keep seed (wire j)
    (hx j) (b j) (r j) (c j)

-- Columns outside the injection contribute nonnegative squared amplitudes, even after
-- applying a test that is not diagonal on the output basis.
private theorem mass_mul_le_of_columns {A D R S : Type} [Fintype A] [Fintype D]
    [Fintype R] [Fintype S] (H : Matrix D A ℂ) (V : Matrix A R ℂ) (U : Matrix A S ℂ)
    (f : R ↪ S) (h : ∀ b r, U b (f r) = V b r) : mass (H * V) ≤ mass (H * U) := by
  refine Finset.sum_le_sum fun d _ ↦ ?_
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.map f)) (fun _ _ _ ↦ sq_nonneg _))
  rw [Finset.sum_map]
  simp only [Matrix.mul_apply, h, le_refl]

include hx in
open Classical in
/-- Any test on the logical outputs receives at least its successful contribution.
The injection adds a right tag at every chosen wire without changing the old reference. -/
theorem mass_mul_decode_success_le [Fintype E] {D : Type} [Fintype D]
    (H : Matrix D (K → Fin 2) ℂ) :
    mass (H * State.decode (fun j ↦ basisInclusion (p.successBasis keep (wire j) hG seed))
        (wireTensor (fun j ↦ p.componentAccept keep (wire j)) * ψ)) ≤
      mass (H * State.decode (fun j ↦ p.decodeWire hG heavy keep seed (wire j)) ψ) := by
  refine mass_mul_le_of_columns H _ _
    ((Function.Embedding.piCongrRight fun _ ↦ Function.Embedding.inr).prodMap
      (Function.Embedding.refl E)) ?_
  rintro b ⟨r, e⟩
  exact p.decode_success_columns hG heavy keep seed wire hx ψ b r e

end SpectralSoundness.Physical.Plan

end
