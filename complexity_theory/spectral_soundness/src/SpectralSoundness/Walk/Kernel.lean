/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Walk.Augment
public import SpectralSoundness.Walk.Correlation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# The padded packet walk

Divide the integer multiplicities by `d`, chosen at least twice the maximum unpadded
degree. Each co-support edge then has probability at least `1 / d`, as does staying
put. These are the first steps used to compare site distributions on one input row.

* `CoSupport.kernel` is symmetric and stochastic, with denominator dividing `d`.
  The counting identities do not require a power-of-two degree.
* `CoSupport.kernel_centered_contraction` uses the square gap after augmentation and
  the half-laziness supplied by the padding. Its rate depends only on the degree.
* `CoSupport.kernel_pow_correlation_le` gives the centered autocorrelation estimate
  for every time lag used in the split-point variance argument.
-/

public section

namespace SpectralSoundness.Walk

open Finset Matrix

variable {m D d : ℕ}

/-- The uniform rate obtained by dividing the square's unnormalized gap by the
padded degree, independently of the size and co-support geometry. -/
@[expose] noncomputable def kernelRate (d : ℕ) : ℝ := 1 - (1 / 10000) / d

/-- The rate is positive even at degree one. -/
theorem kernelRate_pos (hd : 0 < d) : 0 < kernelRate d := by
  have h : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  refine sub_pos.mpr ((div_lt_iff₀ (lt_of_lt_of_le zero_lt_one h)).mpr ?_)
  rw [one_mul]
  exact lt_of_lt_of_le (by norm_num : (1 : ℝ) / 10000 < 1) h

/-- The gap remains strictly positive after normalization by any positive degree. -/
theorem kernelRate_lt_one (hd : 0 < d) : kernelRate d < 1 :=
  sub_lt_self _ (div_pos (by norm_num) (Nat.cast_pos.mpr hd))

namespace CoSupport

variable (s : CoSupport m D)

/-- Transition matrix of the eight-label walk with co-support edges and loop padding.
The row vertex is the starting point. -/
@[expose] noncomputable def kernel (d : ℕ) : Matrix (Vertex m) (Vertex m) ℝ :=
  Matrix.of fun x y ↦ (s.multiplicity d x y : ℝ) / d

/-- Each transition is a nonnegative multiple of the common step weight. -/
theorem kernel_nonneg (d : ℕ) (x y : Vertex m) : 0 ≤ s.kernel d x y :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The reverse transition has the same probability for every pair of vertices. -/
theorem kernel_symm (d : ℕ) (x y : Vertex m) : s.kernel d x y = s.kernel d y x := by
  simp only [kernel, Matrix.of_apply, s.multiplicity_symm d x y]

/-- Matrix symmetry allows arbitrary powers to be reversed as well. -/
theorem isSymm_kernel (d : ℕ) : (s.kernel d).IsSymm :=
  IsSymm.ext fun x y ↦ s.kernel_symm d y x

-- The degree hypothesis in particular licenses cancellation of the denominator.
private lemma degree_pos (hd : 2 * (8 + D) ≤ d) : 0 < d := by omega

/-- Clearing the denominator recovers the actual natural number of labels, including
all repeated and holding steps. -/
theorem mul_kernel (hd : 2 * (8 + D) ≤ d) (x y : Vertex m) :
    (d : ℝ) * s.kernel d x y = (s.multiplicity d x y : ℝ) :=
  mul_div_cancel₀ _ (Nat.cast_pos.mpr (degree_pos hd)).ne'

/-- Natural integrality in witness form for counting paths in products of kernels. -/
theorem kernel_integral (hd : 2 * (8 + D) ≤ d) (x y : Vertex m) :
    ∃ n : ℕ, (d : ℝ) * s.kernel d x y = n :=
  ⟨_, s.mul_kernel hd x y⟩

/-- Every starting vertex has unit outgoing mass after padding. -/
theorem sum_kernel (hd : 2 * (8 + D) ≤ d) (x : Vertex m) : ∑ y, s.kernel d x y = 1 := by
  simp only [kernel, Matrix.of_apply, ← sum_div, ← Nat.cast_sum, s.sum_multiplicity hd]
  exact div_self (Nat.cast_pos.mpr (degree_pos hd)).ne'

/-- The packet transition belongs to the stochastic matrix submonoid. -/
theorem kernel_mem_rowStochastic (hd : 2 * (8 + D) ≤ d) :
    s.kernel d ∈ rowStochastic ℝ (Vertex m) :=
  mem_rowStochastic_iff_sum.mpr ⟨s.kernel_nonneg d, s.sum_kernel hd⟩

/-- Uniform starting mass is stationary, including on the padded vertices. -/
theorem kernel_mem_colStochastic (hd : 2 * (8 + D) ≤ d) :
    s.kernel d ∈ colStochastic ℝ (Vertex m) :=
  colStochastic_of_isSymm (s.kernel_mem_rowStochastic hd) (s.isSymm_kernel d)

/-- Padding alone guarantees the holding probability needed for positivity. -/
theorem half_le_kernel_self (hd : 2 * (8 + D) ≤ d) (x : Vertex m) :
    1 / 2 ≤ s.kernel d x x := by
  rw [kernel, Matrix.of_apply, div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr (degree_pos hd)),
    one_mul, mul_comm _ (2 : ℝ)]
  exact_mod_cast s.le_twice_multiplicity_self hd x

/-- A common first step is available from every wire of a row to any fixed wire in
that row. The equality case uses a padding loop instead of an edge. -/
theorem one_div_le_kernel (hd : 2 * (8 + D) ≤ d) {x y : Vertex m}
    (h : x = y ∨ y ∈ s.neighbors x) : 1 / (d : ℝ) ≤ s.kernel d x y := by
  have hm : 1 ≤ s.multiplicity d x y := by
    rcases h with rfl | hxy
    · have := s.le_twice_multiplicity_self hd x
      omega
    exact s.one_le_multiplicity_of_mem d hxy
  exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (Nat.cast_nonneg _)

-- Dividing the augmented energy by the common degree loses exactly that factor in the gap.
private lemma kernel_quadratic_le (hd : 2 * (8 + D) ≤ d) (f : Vertex m → ℝ)
    (hf : ∑ x, f x = 0) : f ⬝ᵥ (s.kernel d *ᵥ f) ≤ kernelRate d * ∑ x, f x ^ 2 := by
  have h : (1 / 10000 : ℝ) / d * (∑ x, f x ^ 2) ≤
      (∑ x, ∑ y, s.kernel d x y * (f y - f x) ^ 2) / 2 := by
    simp only [kernel, Matrix.of_apply, div_mul_eq_mul_div _ (d : ℝ), ← sum_div]
    rw [div_right_comm _ (d : ℝ) 2]
    exact div_le_div_of_nonneg_right (s.gap_le_energy d f hf) (Nat.cast_nonneg _)
  rw [energy_eq_sub_dotProduct (s.kernel_mem_rowStochastic hd) (s.isSymm_kernel d)] at h
  unfold kernelRate
  linarith only [h]

/-- Centered contraction in counting norm, with the same constant as in uniform
probability norm since the two norms differ by a fixed scalar. -/
theorem kernel_centered_contraction (hd : 2 * (8 + D) ≤ d) (f : Vertex m → ℝ)
    (hf : ∑ x, f x = 0) :
    √(∑ x, (s.kernel d *ᵥ f) x ^ 2) ≤ kernelRate d * √(∑ x, f x ^ 2) :=
  centered_contraction_of_lazy (s.kernel_mem_rowStochastic hd) (s.isSymm_kernel d)
    (s.half_le_kernel_self hd) (kernelRate_pos (degree_pos hd)) (s.kernel_quadratic_le hd) f hf

/-- Centered correlation decay for the actual augmented square at every lag, including
zero. No spectral assumption on the co-support relation is required. -/
theorem kernel_pow_correlation_le (hd : 2 * (8 + D) ≤ d) :
    ∀ h : Vertex m → ℝ, (∑ x, h x) = 0 → ∀ i : ℕ,
      (∑ x, h x * ((s.kernel d ^ i) *ᵥ h) x) ≤ kernelRate d ^ i * (∑ x, h x ^ 2) :=
  pow_correlation_le_of_contraction (s.kernel_mem_colStochastic hd)
    (kernelRate_pos (degree_pos hd)).le (s.kernel_centered_contraction hd)

end CoSupport

end SpectralSoundness.Walk

end
