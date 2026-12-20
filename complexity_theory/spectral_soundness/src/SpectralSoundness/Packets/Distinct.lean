/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Hamiltonian.IsOrthogonalProjector
public import SpectralSoundness.Packets.Placement
public import SpectralSoundness.Packets.Symmetry

/-!
# The symmetric distinct-label block

A packet check accepts the intersection of permutation invariance and support on words
with no duplicate labels. These conditions commute because a permutation preserves label
collisions. Legal words have trivial stabilizer: the label determines the slot match,
and equality of payloads at the matched labels is still required.

* `packetAccept` multiplies the distinctness diagonal by the whole-packet average.
* `isOrthogonalProjector_packetAccept` proves both matrix laws.
* `packetAccept_mul_eq_iff` characterizes the accepted states with arbitrary reference.
* `packetAccept_apply` and `packetEntry_cast` give an exact rational entry rule without
  constructing a dense matrix or enumerating the permutation group.
-/

public section

namespace SpectralSoundness.Packets

variable {I F A R : Type*} [Fintype I] [DecidableEq F] [DecidableEq A]

/-- Symbolic entry evaluation compares complete packets, not just label multisets.
Distinct row labels and equal multisets already force distinct column labels. -/
@[expose] def packetEntry (x y : I → F × A) : ℚ :=
  if Function.Injective (Prod.fst ∘ x) ∧ packetMultiset x = packetMultiset y then
    ((Fintype.card I).factorial : ℚ)⁻¹ else 0

/-- Label collisions are rejected regardless of the accompanying payloads. -/
@[expose] noncomputable def distinctLabels (I F A : Type*) [Fintype I] [DecidableEq F]
    [DecidableEq A] : Matrix (I → F × A) (I → F × A) ℂ :=
  Matrix.diagonal fun x ↦ if Function.Injective (Prod.fst ∘ x) then 1 else 0

variable [DecidableEq I] [Fintype F] [Fintype A]

/-- The diagonal retains precisely the legal rows, including their reference amplitudes. -/
theorem distinctLabels_mul_apply (ψ : Matrix (I → F × A) R ℂ) (x : I → F × A) (r : R) :
    (distinctLabels I F A * ψ) x r = if Function.Injective (Prod.fst ∘ x) then ψ x r else 0 := by
  rw [distinctLabels, Matrix.diagonal_mul, ite_mul, one_mul, zero_mul]

/-- Zero and one on the diagonal are self-adjoint idempotents. -/
theorem isStarProjection_distinctLabels (I F A : Type*) [Fintype I] [DecidableEq I]
    [Fintype F] [DecidableEq F] [Fintype A] [DecidableEq A] :
    IsStarProjection (distinctLabels I F A) := by
  constructor
  · rw [IsIdempotentElem, distinctLabels, Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    split <;> simp only [one_mul, zero_mul]
  · apply Matrix.isHermitian_iff_isSelfAdjoint.mp
    refine Matrix.isHermitian_diagonal_iff.mpr fun x ↦ ?_
    split
    · exact IsSelfAdjoint.one ℂ
    · exact IsSelfAdjoint.zero ℂ

/-- A collision cannot be created or removed by moving whole packets. -/
theorem commute_distinctLabels_slotPermutation (F A : Type*) [Fintype F] [DecidableEq F]
    [Fintype A] [DecidableEq A] (σ : Equiv.Perm I) :
    Commute (distinctLabels I F A) (slotPermutation (F × A) σ) := by
  apply Matrix.ext
  intro x y
  rw [distinctLabels, Matrix.diagonal_mul, Matrix.mul_diagonal, slotPermutation_apply]
  by_cases h : x ∘ σ = y
  · subst y
    rw [ite_eq_left rfl, mul_one, one_mul, ← Function.comp_assoc]
    simp only [σ.injective_comp]
  · rw [ite_eq_right h, mul_zero, zero_mul]

/-- Averaging preserves the legality sectors, so the two tests may run in either order. -/
theorem commute_distinctLabels_symmetrizer (I F A : Type*) [Fintype I] [DecidableEq I]
    [Fintype F] [DecidableEq F] [Fintype A] [DecidableEq A] :
    Commute (distinctLabels I F A) (symmetrizer I (F × A)) :=
  (Commute.sum_right _ _ _ fun σ _ ↦ commute_distinctLabels_slotPermutation F A σ).smul_right _

/-- The accepting projector for one block of slots of a single wire and role. -/
@[expose] noncomputable def packetAccept (I F A : Type*) [Fintype I] [DecidableEq I]
    [Fintype F] [DecidableEq F] [Fintype A] [DecidableEq A] :
    Matrix (I → F × A) (I → F × A) ℂ :=
  distinctLabels I F A * symmetrizer I (F × A)

/-- Commuting projections multiply to the orthogonal projection onto their intersection. -/
theorem isStarProjection_packetAccept (I F A : Type*) [Fintype I] [DecidableEq I]
    [Fintype F] [DecidableEq F] [Fintype A] [DecidableEq A] :
    IsStarProjection (packetAccept I F A) :=
  (isStarProjection_distinctLabels I F A).mul (isStarProjection_symmetrizer I (F × A))
    (commute_distinctLabels_symmetrizer I F A)

/-- The finite packet test satisfies the Hamiltonian library's projector laws. -/
theorem isOrthogonalProjector_packetAccept (I F A : Type) [Fintype I] [DecidableEq I]
    [Fintype F] [DecidableEq F] [Fintype A] [DecidableEq A] :
    IsOrthogonalProjector (packetAccept I F A) := by
  have h := isStarProjection_packetAccept I F A
  exact ⟨h.isSelfAdjoint, h.isIdempotentElem⟩

/-- The projection kills collision rows, and otherwise averages the whole-packet orbit. -/
theorem packetAccept_mul_apply (ψ : Matrix (I → F × A) R ℂ) (x : I → F × A) (r : R) :
    (packetAccept I F A * ψ) x r =
      if Function.Injective (Prod.fst ∘ x) then (symmetrizer I (F × A) * ψ) x r else 0 := by
  rw [packetAccept, Matrix.mul_assoc, distinctLabels_mul_apply]

/-- Acceptance with reference means invariance of joint amplitudes under every
whole-packet permutation and vanishing on every duplicate-label word. -/
theorem packetAccept_mul_eq_iff (ψ : Matrix (I → F × A) R ℂ) :
    packetAccept I F A * ψ = ψ ↔
      (∀ x r (σ : Equiv.Perm I), ψ (x ∘ σ) r = ψ x r) ∧
      (∀ x r, ¬ Function.Injective (Prod.fst ∘ x) → ψ x r = 0) := by
  constructor
  · intro h
    constructor
    · intro x r σ
      rw [← h, packetAccept, (commute_distinctLabels_symmetrizer I F A).eq, Matrix.mul_assoc]
      exact symmetrizer_mul_apply_comp _ _ _ _
    · intro x r hx
      rw [← h, packetAccept_mul_apply, ite_eq_right hx]
  · rintro ⟨hs, hd⟩
    ext x r
    rw [packetAccept_mul_apply, (symmetrizer_mul_eq_iff ψ).mpr hs]
    split
    · rfl
    · exact (hd x r ‹_›).symm

-- There is at most one matching summand. In the zero case, any match would preserve
-- the multiset, contradicting the assumed mismatch.
omit [Fintype F] [Fintype A] in
private theorem sum_matching {x y : I → F × A} (hx : Function.Injective (Prod.fst ∘ x)) :
    (∑ σ : Equiv.Perm I, if x ∘ σ = y then (1 : ℂ) else 0) =
      if packetMultiset x = packetMultiset y then 1 else 0 := by
  split
  next h =>
    obtain ⟨σ, hσ, hu⟩ := (packetMultiset_eq_iff hx).mp h
    rw [Fintype.sum_eq_single σ, ite_eq_left hσ]
    exact fun τ hτ ↦ ite_eq_right fun e ↦ hτ (hu τ e)
  next h =>
    refine Finset.sum_eq_zero fun σ _ ↦ ite_eq_right fun e ↦ h ?_
    rw [← e, packetMultiset_comp]

/-- Exact complex entries. The factorial comes from the full permutation group, and
distinctness makes the numerator either zero or one. -/
theorem packetAccept_apply (x y : I → F × A) :
    packetAccept I F A x y =
      if Function.Injective (Prod.fst ∘ x) ∧ packetMultiset x = packetMultiset y then
        ((Fintype.card I).factorial : ℂ)⁻¹ else 0 := by
  rw [packetAccept, distinctLabels_mul_apply]
  by_cases hx : Function.Injective (Prod.fst ∘ x)
  · rw [ite_eq_left hx, symmetrizer_apply, sum_matching hx, Fintype.card_perm]
    simp only [hx, true_and, mul_ite, mul_one, mul_zero]
  · simp only [hx, false_and, ite_false]

/-- Evaluating a rational entry and then casting implements the actual accepting matrix. -/
theorem packetEntry_cast (x y : I → F × A) :
    (packetEntry x y : ℂ) = packetAccept I F A x y := by
  rw [packetEntry, packetAccept_apply]
  split <;> simp only [Rat.cast_inv, Rat.cast_natCast, Rat.cast_zero]

end SpectralSoundness.Packets

end
