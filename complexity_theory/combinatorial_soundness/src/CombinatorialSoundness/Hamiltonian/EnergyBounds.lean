/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Hamiltonian.GroundEnergy
public import CombinatorialSoundness.Hamiltonian.HasCombinatorialEnergy
public import CombinatorialSoundness.Hamiltonian.EmbedProjector
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith

/-!
# Spectral, kernel, and embedding bounds for local Hamiltonians

This module develops the linear-algebraic and spectral toolkit shared across the swap-sampler
preprocessing, fallback, completeness, and soundness proofs.

## Role in the argument

Every step of the combinatorial gap-amplification proof converts between:

- spectral ground energies (`groundEnergy`),
- simultaneous zero-eigenspace conditions (`A *ᵥ v = 0`) for sums of orthogonal projectors,
- combinatorial energy lower bounds (`HasCombinatorialEnergy`) under rescaling and check refinement,
- and tensor embeddings (`embedOperator` / `embedProjector`) that adjoin idle qudit wires.

This module isolates those general operator-theoretic facts from the swap-sampler reduction itself,
providing the foundation consumed by `SwapSampler.Preprocessing`, `SwapSampler.Fallback`,
`SwapSampler.Host.Completeness`, and `SwapSampler.Host.Soundness`.

## Mathematical objects and key invariants

- **Orthogonal projectors and PSD sums**: an orthogonal projector `P` satisfies `P = Pᴴ * P`, so it
  is positive semidefinite and its expectation `⟨v, P v⟩` equals `‖P v‖²`. Consequently, the kernel
  of any nonnegative real linear combination `∑ i, w i • A i` of PSD matrices depends only on the
  support of `w`, never on how small the positive weights are.
- **Spectral characterization**: `r ≤ groundEnergy H` holds iff `H - r • 1` is positive
  semidefinite. This yields Rayleigh-quotient bounds, mixture bounds, and exact invariance of the
  ground energy under adjoining idle wires (`groundEnergy_embed`).
- **Coordinate pullbacks and wire embeddings**: splitting `κ → Fin q` via `wireBasis p` shows that
  `embedOperator p A` is unitarily permutation-equivalent to a block-diagonal replication of `A`
  across all assignments to the idle wires, preserving positive semidefiniteness, sums, scalar
  shifts, and kernel characterization slice by slice.

## Main declarations

- `projector_posSemidef`, `projector_expectation`, `projector_expectation_eq_zero_iff`: quadratic
  properties of orthogonal projectors.
- `psd_sum_expectation_zero_iff`, `psd_sum_kernel`: support-only kernel characterization for
  nonnegative linear combinations of positive semidefinite matrices.
- `le_groundEnergy_iff`, `groundEnergy_eigenvector`, `groundEnergy_rayleigh`,
  `groundEnergy_le_mixture`: spectral and Rayleigh characterizations of `groundEnergy`.
- `weightedProjectors`, `weightedProjectors_groundEnergy_zero_iff`: unnormalized real weighted
  projector sums and their frustration-free criterion.
- `combinatorialEnergy_mono`, `violatedWeight_scale_le`, `combinatorialEnergy_scale`: monotonicity
  and check-comparison lemmas for `HasCombinatorialEnergy`.
- `pull_kernel`, `blockDiagonal_kernel`, `diagonal_kernel`, `selector_kernel`: kernel lemmas for
  structured matrices and uniform-superposition selectors.
- `wireBasis`, `embedOperator_entry`, `embedOperator_trans`, `embedOperator_eq_block`,
  `embedOperator_kernel`, `embedOperator_posSemidef_iff`, `groundEnergy_embed`,
  `groundEnergy_of_zero`: structural and spectral properties of `embedOperator`.
-/

public section

namespace CombinatorialSoundness.Hamiltonian

open scoped Matrix ComplexOrder Kronecker

section Quadratic

variable {ι : Type} [Fintype ι] {P : Matrix ι ι ℂ}

/-- Every orthogonal projector `P` is positive semidefinite because `P = Pᴴ * P`. -/
theorem projector_posSemidef (hp : IsOrthogonalProjector P) : P.PosSemidef := by
  simpa only [hp.1.eq, hp.2] using Matrix.posSemidef_conjTranspose_mul_self P

/-- The quadratic form `⟨v, P v⟩` of an orthogonal projector equals the squared Euclidean norm
`‖P v‖²` of the projected vector. -/
theorem projector_expectation (hp : IsOrthogonalProjector P) (v : ι → ℂ) :
    star v ⬝ᵥ (P *ᵥ v) = (‖(WithLp.toLp 2 (P *ᵥ v) : EuclideanSpace ℂ ι)‖ ^ 2 : ℝ) := by
  let u : EuclideanSpace ℂ ι := WithLp.toLp 2 (P *ᵥ v)
  calc
    _ = inner ℂ u u := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm u.ofLp]
      change _ = star (P *ᵥ v) ⬝ᵥ (P *ᵥ v)
      rw [Matrix.star_mulVec, hp.1.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hp.2]
    _ = _ := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

/-- The real part of the quadratic expectation of an orthogonal projector is nonnegative. -/
theorem projector_expectation_nonneg (hp : IsOrthogonalProjector P) (v : ι → ℂ) :
    0 ≤ (star v ⬝ᵥ (P *ᵥ v)).re := by
  rw [projector_expectation hp, Complex.ofReal_re]
  positivity

/-- A vector has zero expectation under an orthogonal projector `P` iff it lies in the kernel of
`P`. -/
theorem projector_expectation_eq_zero_iff (hp : IsOrthogonalProjector P) (v : ι → ℂ) :
    star v ⬝ᵥ (P *ᵥ v) = 0 ↔ P *ᵥ v = 0 :=
  (projector_posSemidef hp).dotProduct_mulVec_zero_iff

end Quadratic

section PositiveSum

variable {ι α : Type} [Fintype ι] [Fintype α] (A : α → Matrix ι ι ℂ) (w : α → ℝ)
    (hA : ∀ i, (A i).PosSemidef) (hw : ∀ i, 0 ≤ w i)

include hA hw

/-- A nonnegative real combination of positive semidefinite operators has zero expectation on `v`
iff every term with strictly positive weight annihilates `v`. Only the support of `w` matters,
not the magnitude of its positive entries. -/
theorem psd_sum_expectation_zero_iff (v : ι → ℂ) :
    star v ⬝ᵥ ((∑ i, w i • A i) *ᵥ v) = 0 ↔ ∀ i, 0 < w i → A i *ᵥ v = 0 := by
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    smul_nonneg (hw i) ((hA i).dotProduct_mulVec_nonneg v)]
  simp only [Finset.mem_univ, forall_const, smul_eq_zero, (hA _).dotProduct_mulVec_zero_iff]
  exact forall_congr' fun i ↦ ⟨fun h hp ↦ h.resolve_left hp.ne', fun h ↦
    (hw i).eq_or_lt.imp Eq.symm h⟩

/-- The kernel of a nonnegative real combination of positive semidefinite operators is the
intersection of the kernels of all positively weighted summands. -/
theorem psd_sum_kernel (v : ι → ℂ) :
    (∑ i, w i • A i) *ᵥ v = 0 ↔ ∀ i, 0 < w i → A i *ᵥ v = 0 :=
  (Matrix.posSemidef_sum Finset.univ (fun i _ ↦ (hA i).smul (hw i))).dotProduct_mulVec_zero_iff.symm
    |>.trans (psd_sum_expectation_zero_iff A w hA hw v)

end PositiveSum

section Spectral

variable {q n : ℕ} [NeZero q] (H : {A : QuditOperator q (Fin n) // A.IsHermitian})

/-- Spectral order characterization of `groundEnergy`: `r ≤ groundEnergy H` iff the shifted
Hermitian operator `H - r • 1` is positive semidefinite. -/
theorem le_groundEnergy_iff (r : ℝ) :
    r ≤ groundEnergy H ↔ (H.1 - r • 1).PosSemidef := by
  classical
  have hB := H.2.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all r))
  -- Shifting by `r • 1` translates the real spectrum rigidly by `-r`.
  have shift (s : ℝ) : s + r ∈ spectrum ℝ H.1 ↔ s ∈ spectrum ℝ (H.1 - r • 1) := by
    rw [spectrum.add_mem_iff, Algebra.algebraMap_eq_smul_one, sub_eq_neg_add]
  rw [hB.posSemidef_iff_eigenvalues_nonneg, groundEnergy, Finset.le_inf'_iff]
  constructor
  · intro h i
    have hs := (shift _).mpr (hB.eigenvalues_mem_spectrum_real i)
    rw [H.2.spectrum_real_eq_range_eigenvalues] at hs
    obtain ⟨j, hj⟩ := hs
    change 0 ≤ hB.eigenvalues i
    linarith only [h j (Finset.mem_univ _), hj]
  · intro h j _
    have hs := (shift (H.2.eigenvalues j - r)).mp (by
      rw [sub_add_cancel]; exact H.2.eigenvalues_mem_spectrum_real j)
    rw [hB.spectrum_real_eq_range_eigenvalues] at hs
    obtain ⟨i, hi⟩ := hs
    have hp : 0 ≤ hB.eigenvalues i := h i
    linarith only [hp, hi]

/-- Any positive semidefinite Hermitian qudit operator has nonnegative ground energy. -/
theorem groundEnergy_nonneg_of_posSemidef (hH : H.1.PosSemidef) : 0 ≤ groundEnergy H := by
  simpa using (le_groundEnergy_iff H 0).mpr (by simpa using hH)

/-- Existence of a unit-norm ground eigenvector attaining `groundEnergy H`. -/
theorem groundEnergy_eigenvector : ∃ v : EuclideanSpace ℂ (Fin n → Fin q),
    ‖v‖ = 1 ∧ H.1 *ᵥ ⇑v = groundEnergy H • ⇑v := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty H.2.eigenvalues
  exact ⟨H.2.eigenvectorBasis i, H.2.eigenvectorBasis.orthonormal.1 i,
    by rw [groundEnergy, hi]; exact H.2.mulVec_eigenvectorBasis i⟩

/-- Variational Rayleigh inequality: the real expectation of `H` on any vector `v` is at least
`groundEnergy H * ‖v‖²`. -/
theorem groundEnergy_rayleigh (v : EuclideanSpace ℂ (Fin n → Fin q)) :
    groundEnergy H * ‖v‖ ^ 2 ≤ (star ⇑v ⬝ᵥ (H.1 *ᵥ ⇑v)).re := by
  have h := ((le_groundEnergy_iff H _).mp le_rfl).dotProduct_mulVec_nonneg ⇑v
  have h' := h.1
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_comm (star ⇑v) ⇑v, ← EuclideanSpace.inner_eq_star_dotProduct v v,
    inner_self_eq_norm_sq_to_K, Complex.sub_re, Complex.real_smul, Complex.mul_re] at h'
  simpa [← Complex.ofReal_pow] using sub_nonneg.mp h'

/-- Mixture extension of the Rayleigh bound: for any ensemble of vectors whose squared norms sum
to `1` (representing a mixed state), the expected energy is at least `groundEnergy H`. -/
theorem groundEnergy_le_mixture {α : Type} [Fintype α]
    (v : α → EuclideanSpace ℂ (Fin n → Fin q)) (h : ∑ i, ‖v i‖ ^ 2 = 1) :
    groundEnergy H ≤ ∑ i, (star ⇑(v i) ⬝ᵥ (H.1 *ᵥ ⇑(v i))).re := by
  simpa only [← Finset.mul_sum, h, mul_one] using
    Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ groundEnergy_rayleigh H (v i))

end Spectral

section Weighted

variable {α : Type} [Fintype α] {q n : ℕ} [NeZero q]
    (P : α → {A : QuditOperator q (Fin n) // IsOrthogonalProjector A}) (w : α → ℝ)

/-- Real-weighted Hermitian sum `∑ i, w i • (P i).1` of orthogonal projectors on `n` qudits,
without imposing probability normalization on the weights `w`. -/
@[expose] noncomputable def weightedProjectors : {A : QuditOperator q (Fin n) // A.IsHermitian} :=
  ⟨∑ i, w i • (P i).1, isSelfAdjoint_sum Finset.univ fun i _ ↦
    (P i).2.1.smul (IsSelfAdjoint.all _)⟩

omit [NeZero q] in
/-- A weighted sum of orthogonal projectors with nonnegative real weights is positive
semidefinite. -/
theorem weightedProjectors_posSemidef (hw : ∀ i, 0 ≤ w i) :
    (weightedProjectors P w).1.PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ ↦ (projector_posSemidef (P i).2).smul (hw i)

/-- A weighted sum of orthogonal projectors with nonnegative real weights has nonnegative ground
energy. -/
theorem weightedProjectors_groundEnergy_nonneg (hw : ∀ i, 0 ≤ w i) :
    0 ≤ groundEnergy (weightedProjectors P w) :=
  groundEnergy_nonneg_of_posSemidef _ (weightedProjectors_posSemidef P w hw)

omit [NeZero q] in
/-- The kernel of `weightedProjectors P w` (for nonnegative `w`) consists of vectors annihilated
by every projector carrying strictly positive weight. -/
theorem weightedProjectors_kernel (hw : ∀ i, 0 ≤ w i) (v : (Fin n → Fin q) → ℂ) :
    (weightedProjectors P w).1 *ᵥ v = 0 ↔ ∀ i, 0 < w i → (P i).1 *ᵥ v = 0 :=
  psd_sum_kernel _ _ (fun i ↦ projector_posSemidef (P i).2) hw v

/-- Frustration-free characterization: `weightedProjectors P w` (for nonnegative `w`) has zero
ground energy iff there exists a nonzero state simultaneously annihilated by every positively
weighted projector. -/
theorem weightedProjectors_groundEnergy_zero_iff (hw : ∀ i, 0 ≤ w i) :
    groundEnergy (weightedProjectors P w) = 0 ↔
      ∃ v ≠ (0 : (Fin n → Fin q) → ℂ), ∀ i, 0 < w i → (P i).1 *ᵥ v = 0 := by
  let H := weightedProjectors P w
  constructor
  · intro h
    obtain ⟨v, hv, he⟩ := groundEnergy_eigenvector H
    refine ⟨⇑v, (WithLp.ofLp_eq_zero 2).ne.mpr (norm_ne_zero_iff.mp (by rw [hv]; norm_num)),
      (weightedProjectors_kernel P w hw v).mp ?_⟩
    simpa [H, h] using he
  · rintro ⟨v, hv, he⟩
    have h := groundEnergy_rayleigh H (WithLp.toLp 2 v)
    rw [show H.1 *ᵥ v = 0 from (weightedProjectors_kernel P w hw v).mpr he] at h
    have hp : 0 < ‖WithLp.toLp 2 v‖ ^ 2 := sq_pos_of_pos
      (norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).ne.mpr hv))
    exact le_antisymm (nonpos_of_mul_nonpos_left (by simpa using h) hp)
      (weightedProjectors_groundEnergy_nonneg P w hw)

end Weighted

section Ensembles

variable {n q k g M : ℕ} {H : ProjectorEnsemble n q k g M}

/-- Downward monotonicity of `HasCombinatorialEnergy` in the energy threshold. -/
theorem combinatorialEnergy_mono {a b : ℝ} (hab : a ≤ b) (h : HasCombinatorialEnergy H b) :
    HasCombinatorialEnergy H a := fun ψ hψ ↦ hab.trans (h ψ hψ)

/-- Pointwise comparison of violated check weights between two `M`-term ensembles on the same
register: if each violation in `H` triggers a violation in `K` with weight at least `c` times
the original weight, then `c * violatedWeight H v ≤ violatedWeight K v`. -/
theorem violatedWeight_scale_le {k' g' : ℕ} (K : ProjectorEnsemble n q k' g' M) (c : ℝ)
    (hw : ∀ i, c * H.weight i ≤ K.weight i) (v : EuclideanSpace ℂ (Fin n → Fin q))
    (hk : ∀ i, (embedOperator (H.layout.wires i) (H.term i).1).mulVec v ≠ 0 →
      (embedOperator (K.layout.wires i) (K.term i).1).mulVec v ≠ 0) :
    c * violatedWeight H v ≤ violatedWeight K v := by
  classical
  unfold violatedWeight
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ ↦ hw i).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk i (Finset.mem_filter.mp hi).2⟩)
    fun i _ _ ↦ K.weight_nonneg i)

/-- Transfer a combinatorial energy lower bound `ε` from `H` to `K` with scaling factor `c ≥ 0`
whenever each check violation in `H` implies a violation in `K` at weight at least `c` times
that of `H`. -/
theorem combinatorialEnergy_scale {k' g' : ℕ} (K : ProjectorEnsemble n q k' g' M)
    {c ε : ℝ} (hc : 0 ≤ c) (hw : ∀ i, c * H.weight i ≤ K.weight i)
    (hk : ∀ (v : EuclideanSpace ℂ (Fin n → Fin q)) i,
      (embedOperator (H.layout.wires i) (H.term i).1).mulVec v ≠ 0 →
      (embedOperator (K.layout.wires i) (K.term i).1).mulVec v ≠ 0)
    (h : HasCombinatorialEnergy H ε) : HasCombinatorialEnergy K (c * ε) := fun v hv ↦
  (mul_le_mul_of_nonneg_left (h v hv) hc).trans (violatedWeight_scale_le K c hw v (hk v))

end Ensembles

section Coordinates

variable {ι κ δ : Type} [Fintype ι] [Fintype κ]

/-- Kernel characterization under reindexing a matrix by a bijection `e : ι ≃ κ`. -/
theorem pull_kernel (e : ι ≃ κ) (A : Matrix κ κ ℂ) (v : ι → ℂ) :
    A.submatrix e e *ᵥ v = 0 ↔ A *ᵥ (v ∘ e.symm) = 0 := by
  rw [Matrix.submatrix_mulVec_equiv]
  constructor
  · intro h
    funext j
    simpa using congrFun h (e.symm j)
  · intro h
    rw [h]; rfl

/-- Action of a block-diagonal matrix on a product-indexed vector acts independently on each
block slice `c`. -/
theorem blockDiagonal_action [DecidableEq κ] (A : κ → Matrix ι ι ℂ) (v : ι × κ → ℂ)
    (x : ι) (c : κ) : (Matrix.blockDiagonal A *ᵥ v) (x, c) = (A c *ᵥ fun y ↦ v (y, c)) x := by
  simp [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply, Fintype.sum_prod_type, ite_mul]

/-- A vector lies in the kernel of a block-diagonal matrix iff each slice `fun x ↦ v (x, c)`
lies in the kernel of the corresponding block `A c`. -/
theorem blockDiagonal_kernel [DecidableEq κ] (A : κ → Matrix ι ι ℂ) (v : ι × κ → ℂ) :
    Matrix.blockDiagonal A *ᵥ v = 0 ↔ ∀ c, A c *ᵥ (fun x ↦ v (x, c)) = 0 := by
  simp only [funext_iff, Prod.forall, blockDiagonal_action, Pi.zero_apply]
  exact forall_comm

/-- A vector lies in the kernel of a diagonal matrix iff it vanishes on every coordinate where the
diagonal entry is nonzero. -/
theorem diagonal_kernel [DecidableEq ι] (d : ι → ℂ) (v : ι → ℂ) :
    Matrix.diagonal d *ᵥ v = 0 ↔ ∀ x, d x ≠ 0 → v x = 0 := by
  simp [funext_iff, Matrix.mulVec_diagonal, or_iff_not_imp_left]

/-- Kernel of the `s`-qubit uniform-superposition projector complement `1 - |+⟩⟨+|`: a vector on
`Fin (2 ^ s)` is annihilated iff all its coordinates are equal. -/
theorem selector_kernel (s : ℕ) (v : Fin (2 ^ s) → ℂ) :
    ((1 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ) - Matrix.of (fun _ _ ↦ ((2 : ℂ) ^ s)⁻¹)) *ᵥ v =
      0 ↔
      ∃ z, ∀ i, v i = z := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  constructor
  · intro h
    exact ⟨∑ j, ((2 : ℂ) ^ s)⁻¹ * v j, fun i ↦ congrFun h i⟩
  · rintro ⟨z, hz⟩
    funext i
    simp [Matrix.mulVec, dotProduct, hz, nsmul_eq_mul]

end Coordinates

/-- Basis equivalence splitting a global qudit assignment `κ → Fin q` into its restriction along
the wire embedding `p : ι ↪ κ` and its values on the complementary idle wires. -/
@[expose] noncomputable def wireBasis {q : ℕ} {ι κ : Type} (p : ι ↪ κ) :
    (κ → Fin q) ≃ (ι → Fin q) × ({x // x ∉ Set.range p} → Fin q) := by
  classical
  exact (Equiv.piEquivPiSubtypeProd (· ∈ Set.range p) (fun _ ↦ Fin q)).trans
    ((((Equiv.ofInjective p p.injective).symm.arrowCongr (Equiv.refl _))).prodCongr (Equiv.refl _))

section Embeddings

variable {q : ℕ} {ι κ δ : Type} (p : ι ↪ κ) (A : QuditOperator q ι)

open Classical in
/-- Explicit matrix-entry formula for `embedOperator p A`: it equals `A (x ∘ p) (y ∘ p)` when
`x` and `y` agree on all wires outside `Set.range p`, and `0` otherwise. -/
theorem embedOperator_entry (x y : κ → Fin q) :
    embedOperator p A x y = if (∀ j, j ∉ Set.range p → x j = y j) then A (x ∘ p) (y ∘ p)
      else 0 := by
  classical
  change A (x ∘ p) (y ∘ p) * (1 : Matrix _ _ ℂ) ((wireBasis p x).2) ((wireBasis p y).2) = _
  rw [Matrix.one_apply]
  have he : (wireBasis p x).2 = (wireBasis p y).2 ↔ ∀ j, j ∉ Set.range p → x j = y j := by
    change (fun j : {i // i ∉ Set.range p} ↦ x j) = (fun j : {i // i ∉ Set.range p} ↦ y j) ↔ _
    simp [funext_iff]
  rw [he]; split <;> simp

/-- Functoriality of `embedOperator`: embedding along `p : ι ↪ κ` and then `f : κ ↪ δ` equals
embedding directly along the composite `p.trans f`. -/
theorem embedOperator_trans (f : κ ↪ δ) :
    embedOperator f (embedOperator p A) = embedOperator (p.trans f) A := by
  classical
  ext x y
  simp only [embedOperator_entry]
  -- Agreement outside `range (p.trans f)` splits into agreement outside `range f` and agreement
  -- along `f` outside `range p`.
  have he : (∀ j, j ∉ Set.range (p.trans f) → x j = y j) ↔
      (∀ j, j ∉ Set.range f → x j = y j) ∧
      (∀ j, j ∉ Set.range p → (x ∘ f) j = (y ∘ f) j) := by
    constructor
    · intro h
      refine ⟨fun j hj ↦ h j (fun ⟨i, hi⟩ ↦ hj ⟨p i, hi⟩), fun j hj ↦ h (f j) ?_⟩
      exact fun ⟨i, hi⟩ ↦ hj ⟨i, f.injective hi⟩
    · rintro ⟨h₁, h₂⟩ j hj
      by_cases h : j ∈ Set.range f
      · obtain ⟨i, rfl⟩ := h
        exact h₂ i (fun ⟨l, hl⟩ ↦ hj ⟨l, congrArg f hl⟩)
      · exact h₁ j h
  rw [he]
  by_cases h : ∀ j, j ∉ Set.range f → x j = y j
  · rw [ite_eq_left h, and_iff_right h]; rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h h'.1)]

open Classical in
/-- Block-diagonal presentation of `embedOperator p A`: after permuting the basis via
`wireBasis p`, the operator is a constant block-diagonal copy of `A` indexed by idle-wire
assignments. -/
theorem embedOperator_eq_block :
    embedOperator p A = (Matrix.blockDiagonal fun _ : {x // x ∉ Set.range p} → Fin q ↦ A).submatrix
      (wireBasis p) (wireBasis p) := by
  classical
  ext x y
  change A ((wireBasis p x).1) ((wireBasis p y).1) *
    (1 : Matrix _ _ ℂ) ((wireBasis p x).2) ((wireBasis p y).2) = _
  simp [Matrix.submatrix, Matrix.blockDiagonal_apply, Matrix.one_apply, mul_ite]

/-- Slicewise kernel characterization of `embedOperator p A`: a vector is annihilated iff for
every fixed assignment `c` to the idle wires, the active-wire slice is annihilated by `A`. -/
theorem embedOperator_kernel [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : (κ → Fin q) → ℂ) :
    embedOperator p A *ᵥ v = 0 ↔
      ∀ c, A *ᵥ (fun x ↦ v ((wireBasis p).symm (x, c))) = 0 := by
  classical
  let _ : DecidableEq ({x // x ∉ Set.range p} → Fin q) := fun x y ↦ Classical.propDecidable (x = y)
  rw [embedOperator_eq_block, pull_kernel, blockDiagonal_kernel]; rfl

/-- Slicewise kernel characterization specialized to `embedProjector`. -/
theorem embedProjector_kernel [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : {B : QuditOperator q ι // IsOrthogonalProjector B}) (v : (κ → Fin q) → ℂ) :
    (embedProjector p P).1 *ᵥ v = 0 ↔ ∀ c, P.1 *ᵥ (fun x ↦ v ((wireBasis p).symm (x, c))) = 0 :=
  embedOperator_kernel p P.1 v

/-- Adjoining idle wires preserves and reflects positive semidefiniteness (provided `q ≠ 0` so
at least one idle-wire configuration exists). -/
theorem embedOperator_posSemidef_iff [NeZero q] :
    (embedOperator p A).PosSemidef ↔ A.PosSemidef := by
  classical
  constructor
  · intro h
    -- Restricting to the single all-zero idle-wire slice recovers `A` as a principal submatrix.
    let f := fun x : ι → Fin q ↦ (wireBasis p).symm (x, fun _ ↦ 0)
    have he : (embedOperator p A).submatrix f f = A := by
      ext i j
      rw [embedOperator_eq_block]
      simp [f, Matrix.submatrix, Matrix.blockDiagonal_apply]
    exact he ▸ h.submatrix f
  · intro h
    exact (h.kronecker Matrix.PosSemidef.one).submatrix (wireBasis p)

/-- `embedOperator p` is additive over finite sums of operators. -/
theorem embedOperator_sum {α : Type} [Fintype α] (B : α → QuditOperator q ι) :
    embedOperator p (∑ i, B i) = ∑ i, embedOperator p (B i) := by
  classical
  ext x y
  simp only [embedOperator_entry, Matrix.sum_apply]
  split <;> simp [*]

/-- `embedOperator p` commutes with real scalar shifts `A - r • 1`. -/
theorem embedOperator_shift [Fintype ι] [Fintype κ]
    (r : ℝ) : embedOperator p (A - r • 1) = embedOperator p A - r • 1 := by
  classical
  let _ : DecidableEq ({x // x ∉ Set.range p} → Fin q) := fun x y ↦ Classical.propDecidable (x = y)
  unfold embedOperator
  rw [sub_eq_add_neg, ← neg_smul, Matrix.add_kronecker, Matrix.smul_kronecker,
    Matrix.one_kronecker_one]
  change embedOperator p A + -r • (1 : Matrix _ _ ℂ).submatrix (wireBasis p) (wireBasis p) = _
  rw [Matrix.submatrix_one_equiv, neg_smul, sub_eq_add_neg]; rfl

end Embeddings

/-- Embedding a Hermitian operator into a larger register with idle wires preserves its exact
ground-state energy, not merely its zero-energy kernel. -/
theorem groundEnergy_embed {q n a : ℕ} [NeZero q] (p : Fin a ↪ Fin n)
    (A : {B : QuditOperator q (Fin a) // B.IsHermitian})
    (B : {C : QuditOperator q (Fin n) // C.IsHermitian}) (h : B.1 = embedOperator p A.1) :
    groundEnergy B = groundEnergy A := by
  apply eq_of_forall_le_iff
  intro r
  rw [le_groundEnergy_iff, le_groundEnergy_iff, h, ← embedOperator_shift,
    embedOperator_posSemidef_iff]

/-- The identically zero Hermitian operator has ground-state energy `0`. -/
theorem groundEnergy_of_zero {q n : ℕ} [NeZero q]
    (H : {A : QuditOperator q (Fin n) // A.IsHermitian}) (h : H.1 = 0) : groundEnergy H = 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty H.2.eigenvalues
  rw [groundEnergy, hi, H.2.eigenvalues_eq_zero_iff.mpr h]; rfl

end CombinatorialSoundness.Hamiltonian

end
