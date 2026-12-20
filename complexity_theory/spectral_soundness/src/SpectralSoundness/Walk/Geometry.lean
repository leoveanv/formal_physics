/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Amplification.Parameters
public import SpectralSoundness.Reduction.RowColor
public import SpectralSoundness.Reduction.Scaffold
public import SpectralSoundness.Walk.Kernel
public import SpectralSoundness.Walk.Split
import SpectralSoundness.Amplification.Budget
import SpectralSoundness.Walk.Multiplicity
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# The packet walk on input addresses

The packet checks use a linear order on the sites, whereas the gap proof uses modular
coordinates. Number the entire padded square in the same row-major order as the active
addresses. This keeps the original port order and transfers the gap without a change
of normalization, including at the unused padding sites.

* `squareIndex` and `walkSupport` put checks, row colors and port placements on one register.
* `walkGraph` adds each distinct pair of co-occurring wires once. The scheduled degree
  leaves room for a holding step as well as a direct step between different ports.
* `transition_pow_correlation_le` transports the centered correlation estimate at every lag.
* `walkLaw` averages the positive powers. Clearing the scheduled field size gives natural
  packet counts with equal totals at every source and every destination.
-/

public section

namespace SpectralSoundness.Input

open Finset Matrix Schedule

variable {Γ : LocalLiteralLanguage} {k din n : ℕ} (H : InputHamiltonianSpec Γ k din n)

/-- Row-major numbering of the whole square, with the column varying fastest. -/
@[expose] def squareIndex : SquareVertex H ≃ Fin (activeSide H ^ 2) :=
  let m := activeSide H - 2 + 2
  have h : m * m = activeSide H ^ 2 := by
    rw [show m = activeSide H from Nat.sub_add_cancel (two_le_activeSide H), sq]
  (finProdFinEquiv (m := m) (n := m)).trans (finCongr h)

/-- Row-major addresses have the same formula on retained and unused vertices. -/
theorem squareIndex_val (x : SquareVertex H) :
    (squareIndex H x).val = activeSide H * x.1.val + x.2.val := by
  change x.2.val + (activeSide H - 2 + 2) * x.1.val = _
  rw [Nat.add_comm]
  exact congrArg (fun m ↦ m * x.1.val + x.2.val) (Nat.sub_add_cancel (two_le_activeSide H))

/-- The initial segment of the numbered register is exactly the active wire table. -/
theorem squareIndex_symm_castLE (x : Fin (activeWires H).length) :
    (squareIndex H).symm (x.castLE (activeWires_le_activeSide_sq H)) = squareWire H x := rfl

/-- Numbering a retained wire recovers its dense address without any permutation. -/
theorem squareIndex_squareWire (x : Fin (activeWires H).length) :
    squareIndex H (squareWire H x) = x.castLE (activeWires_le_activeSide_sq H) :=
  (squareIndex H).eq_symm_apply.mp (squareIndex_symm_castLE H x).symm

/-- Ordered placement on the packet register, including the empty embedding for scalars. -/
@[expose] def walkPlace (i : Fin H.M) : Fin (H.arity i).val ↪ Fin (activeSide H ^ 2) :=
  (squarePlace H i).trans (squareIndex H).toEmbedding

/-- The order on the sites changes only the addresses, never the order of the ports. -/
theorem walkPlace_eq (i : Fin H.M) :
    ⇑(walkPlace H i) = squareIndex H ∘ squarePlace H i := rfl

/-- Declared support of one occurrence, in the coordinates of the transition matrix. -/
@[expose] def walkSupport (i : Fin H.M) : Finset (Fin (activeSide H ^ 2)) :=
  (squareSupport H i).map (squareIndex H).toEmbedding

/-- The support is exactly the set of sites named by the ordered embedding. -/
theorem walkSupport_eq_map (i : Fin H.M) :
    walkSupport H i = univ.map (walkPlace H i) := by
  rw [walkSupport, squareSupport_eq_map]
  exact Finset.map_map ..

/-- Pulling a support back to the square recovers the co-support edge witnesses. -/
theorem mem_walkSupport {i : Fin H.M} {x : Fin (activeSide H ^ 2)} :
    x ∈ walkSupport H i ↔ (squareIndex H).symm x ∈ squareSupport H i :=
  mem_map_equiv

/-- Relabeling preserves the declared arity, counting every port exactly once. -/
theorem card_walkSupport (i : Fin H.M) : (walkSupport H i).card = (H.arity i).val := by
  rw [walkSupport, card_map, card_squareSupport]

/-- Scalar rows are precisely those requiring no packet address. -/
theorem walkSupport_eq_empty_iff (i : Fin H.M) :
    walkSupport H i = ∅ ↔ (H.arity i).val = 0 := by
  rw [← card_eq_zero, card_walkSupport]

/-- Occurrence coloring still separates supports in the linear order on sites. -/
theorem disjoint_walkSupport_of_rowColor_eq {i i' : Fin H.M} (hne : i ≠ i')
    (he : rowColor H i = rowColor H i') : Disjoint (walkSupport H i) (walkSupport H i') :=
  (disjoint_map _).mpr (disjoint_squareSupport_of_rowColor_eq H hne he)

/-- Every numbered wire belongs to at most one more occurrence than the overlap bound. -/
theorem walk_incident_count_le (x : Fin (activeSide H ^ 2)) :
    #{i | x ∈ walkSupport H i} ≤ din + 1 := by
  simp only [mem_walkSupport]
  exact square_incident_count_le H _

/-- Actual distinct co-support neighbors on the modular square, before adding the eight
base labels and padding loops. The degree bound includes repeated input occurrences. -/
@[expose] def walkGraph : Walk.CoSupport (activeSide H - 2) ((k - 1) * (din + 1)) where
  neighbors x := univ.filter (CoSupport H x)
  loopless x hx := coSupport_irrefl H x (mem_filter.mp hx).2
  symm x y := by
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨coSupport_symm H, coSupport_symm H⟩
  card_le := coSupport_degree_le H

/-- One step of the padded integer walk, in row-major packet coordinates. -/
@[expose] noncomputable def transition :
    Matrix (Fin (activeSide H ^ 2)) (Fin (activeSide H ^ 2)) ℝ :=
  Matrix.reindex (squareIndex H) (squareIndex H) ((walkGraph H).kernel (degree k din))

/-- Each row gives the probability law of one step, including the padding loops. -/
theorem transition_mem_rowStochastic :
    transition H ∈ rowStochastic ℝ (Fin (activeSide H ^ 2)) :=
  reindex_mem_rowStochastic ((walkGraph H).kernel_mem_rowStochastic (degree_bound k din))

/-- All edge and loop probabilities are nonnegative. -/
theorem transition_nonneg (x y : Fin (activeSide H ^ 2)) : 0 ≤ transition H x y :=
  nonneg_of_mem_rowStochastic (transition_mem_rowStochastic H)

/-- Each starting point distributes one unit of mass over the numbered sites. -/
theorem sum_transition (x : Fin (activeSide H ^ 2)) : ∑ y, transition H x y = 1 :=
  sum_row_of_mem_rowStochastic (transition_mem_rowStochastic H) x

/-- The graph and its reversal agree entrywise in the common site order. -/
theorem transition_symm (x y : Fin (activeSide H ^ 2)) : transition H x y = transition H y x :=
  (walkGraph H).kernel_symm (degree k din) _ _

/-- Reversibility as a matrix identity, for the split-point argument. -/
theorem isSymm_transition : (transition H).IsSymm :=
  IsSymm.ext fun x y ↦ transition_symm H y x

/-- Uniform starting mass is stationary under the padded transition. -/
theorem transition_mem_colStochastic :
    transition H ∈ colStochastic ℝ (Fin (activeSide H ^ 2)) :=
  Walk.colStochastic_of_isSymm (transition_mem_rowStochastic H) (isSymm_transition H)

/-- The scheduled padding alone supplies a holding probability of at least one half. -/
theorem half_le_transition_self (x : Fin (activeSide H ^ 2)) :
    1 / 2 ≤ transition H x x :=
  (walkGraph H).half_le_kernel_self (degree_bound k din) _

/-- The scheduled degree clears the one-step probabilities to natural label counts. -/
theorem transition_integral (x y : Fin (activeSide H ^ 2)) :
    ∃ a : ℕ, (degree k din : ℝ) * transition H x y = a :=
  (walkGraph H).kernel_integral (degree_bound k din) _ _

/-- A direct step between any two ports of a row has probability at least the reciprocal
degree. The padding loop handles the case of two identical ports. -/
theorem one_div_le_transition {i : Fin H.M} {x y : Fin (activeSide H ^ 2)}
    (hx : x ∈ walkSupport H i) (hy : y ∈ walkSupport H i) :
    1 / (degree k din : ℝ) ≤ transition H x y := by
  apply (walkGraph H).one_div_le_kernel (degree_bound k din)
  exact (eq_or_coSupport H ((mem_walkSupport H).mp hx) ((mem_walkSupport H).mp hy)).imp_right
    fun h ↦ mem_filter.mpr ⟨mem_univ _, h⟩

/-- The direct step bound in the original ordered port coordinates. -/
theorem one_div_le_transition_of_ports (i : Fin H.M) (p q : Fin (H.arity i).val) :
    1 / (degree k din : ℝ) ≤ transition H (walkPlace H i p) (walkPlace H i q) := by
  apply one_div_le_transition H (i := i) <;> rw [walkSupport_eq_map] <;>
    exact mem_map_of_mem _ (mem_univ _)

/-- The centered correlation bound in packet coordinates, including lag zero. -/
theorem transition_pow_correlation_le (h : Fin (activeSide H ^ 2) → ℝ)
    (hh : ∑ x, h x = 0) (i : ℕ) :
    ∑ x, h x * ((transition H ^ i) *ᵥ h) x ≤
      Walk.kernelRate (degree k din) ^ i * ∑ x, h x ^ 2 := by
  -- Pull both the power and the test function back through the same permutation.
  have hp : transition H ^ i = ((walkGraph H).kernel (degree k din) ^ i).submatrix
      (squareIndex H).symm (squareIndex H).symm :=
    (map_pow (reindexRingEquiv ℝ (squareIndex H)) ((walkGraph H).kernel (degree k din)) i).symm
  rw [hp, submatrix_mulVec_equiv, ← (squareIndex H).sum_comp,
    ← (squareIndex H).sum_comp (fun x ↦ h x ^ 2)]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.symm_symm]
  exact (walkGraph H).kernel_pow_correlation_le (degree_bound k din)
    (h ∘ squareIndex H) (((squareIndex H).sum_comp h).trans hh) i

variable (j : ℕ)

/-- Endpoint law for a uniformly chosen positive walk length up to the dyadic gain. -/
@[expose] noncomputable def walkLaw :
    Matrix (Fin (activeSide H ^ 2)) (Fin (activeSide H ^ 2)) ℝ :=
  Walk.cesaro (transition H) (2 ^ j)

/-- Averaging over positive lengths preserves the stochastic row laws. -/
theorem walkLaw_mem_rowStochastic :
    walkLaw H j ∈ rowStochastic ℝ (Fin (activeSide H ^ 2)) := by
  have hp (i : ℕ) : transition H ^ i ∈ rowStochastic ℝ (Fin (activeSide H ^ 2)) :=
    pow_mem (transition_mem_rowStochastic H) i
  have hg : (↑(2 ^ j : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.two_pow_pos j)).ne'
  apply mem_rowStochastic_iff_sum.mpr
  simp only [walkLaw, Walk.cesaro_apply]
  constructor
  · exact fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (sum_nonneg fun i _ ↦ nonneg_of_mem_rowStochastic (hp (i + 1)))
  · intro x
    rw [← mul_sum, sum_comm]
    simp only [sum_row_of_mem_rowStochastic (hp _), sum_const, card_range, nsmul_eq_mul,
      mul_one, inv_mul_cancel₀ hg]

/-- The packet probabilities are nonnegative on the entire padded register. -/
theorem walkLaw_nonneg (x y : Fin (activeSide H ^ 2)) : 0 ≤ walkLaw H j x y :=
  nonneg_of_mem_rowStochastic (walkLaw_mem_rowStochastic H j)

/-- The endpoint law of every origin is normalized, even on a padding site. -/
theorem sum_walkLaw (x : Fin (activeSide H ^ 2)) : ∑ y, walkLaw H j x y = 1 :=
  sum_row_of_mem_rowStochastic (walkLaw_mem_rowStochastic H j) x

/-- Every length in the average has the same reversal symmetry. -/
theorem isSymm_walkLaw : (walkLaw H j).IsSymm :=
  Walk.cesaro_isSymm (isSymm_transition H) (2 ^ j)

/-- Reversing any ordered pair of sites preserves its packet multiplicity. -/
theorem walkLaw_symm (x y : Fin (activeSide H ^ 2)) : walkLaw H j x y = walkLaw H j y x :=
  (isSymm_walkLaw H j).apply y x

/-- Averaging the length also preserves uniform stationary mass. -/
theorem walkLaw_mem_colStochastic :
    walkLaw H j ∈ colStochastic ℝ (Fin (activeSide H ^ 2)) :=
  Walk.colStochastic_of_isSymm (walkLaw_mem_rowStochastic H j) (isSymm_walkLaw H j)

/-- Each site receives one unit in total across all origins. -/
theorem sum_walkLaw_column (y : Fin (activeSide H ^ 2)) : ∑ x, walkLaw H j x y = 1 :=
  sum_col_of_mem_colStochastic (walkLaw_mem_colStochastic H j) y

/-- The field size clears the positive-power average, in the integer form used by prices. -/
theorem walkLaw_int (x y : Fin (activeSide H ^ 2)) :
    ∃ a : ℤ, (fieldSize k din j : ℝ) * walkLaw H j x y = a := by
  rw [fieldSize_eq]
  refine Walk.average_powers_integral (P := transition H) (Nat.two_pow_pos j) ?_ x y
  intro u v
  obtain ⟨a, ha⟩ := transition_integral H u v
  exact ⟨a, by rw [Int.cast_natCast, ha]⟩

/-- Clearing the field size gives natural packet multiplicities, not signed counts. -/
theorem walkLaw_integral (x y : Fin (activeSide H ^ 2)) :
    ∃ a : ℕ, (fieldSize k din j : ℝ) * walkLaw H j x y = a := by
  obtain ⟨a, ha⟩ := walkLaw_int H j x y
  have hn : 0 ≤ a := Int.cast_nonneg_iff.mp
    ((mul_nonneg (Nat.cast_nonneg _) (walkLaw_nonneg H j x y)).trans_eq ha)
  exact ⟨a.toNat, by rw [ha, ← Int.cast_natCast, Int.toNat_of_nonneg hn]⟩

/-- Each origin has exactly a field's worth of slots for each role. -/
theorem sum_fieldSize_mul_walkLaw (x : Fin (activeSide H ^ 2)) :
    ∑ y, (fieldSize k din j : ℝ) * walkLaw H j x y = fieldSize k din j := by
  rw [← mul_sum, sum_walkLaw, mul_one]

/-- Every destination has room for the same number of packets per role. -/
theorem sum_fieldSize_mul_walkLaw_column (y : Fin (activeSide H ^ 2)) :
    ∑ x, (fieldSize k din j : ℝ) * walkLaw H j x y = fieldSize k din j := by
  rw [← mul_sum, sum_walkLaw_column, mul_one]

end SpectralSoundness.Input

end
