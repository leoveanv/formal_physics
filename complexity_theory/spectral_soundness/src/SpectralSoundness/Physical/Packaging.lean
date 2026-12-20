/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Input
public import SpectralSoundness.Walk.Ensemble
public import SpectralSoundness.Reduction.Output
public import SpectralSoundness.Repetition.Regroup

/-!
# Site size and row accounting for a packet list

The sites store one label and a table of payloads for each slot. All roles use the
same slot counts. Storing the repeated copies at their corresponding sites increases
the local dimension, not the number of sites or the number of sampling outcomes.

* `package` assigns the walk prices and ordered sites to local orthogonal projectors.
* `amplify` repeats the same occurrence with its original price.
* `amplify_dimension` counts all data registers. It does not count classical work
  space for evaluating a matrix entry as part of the quantum witness.
-/

public section

namespace SpectralSoundness.Input

open Schedule Walk

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n) (j : ℕ)

/-- Original sampling outcomes: one symmetry and one check per color at each vertex,
and one symmetry check per supported unordered pair, with loops retained. -/
abbrev Check := PacketRow (walkLaw H j) (Δ + 2)

/-- The site alphabet is nontrivial, even for the smallest allowed bounds. -/
theorem plan_dimension_ge_two : 2 ≤ (plan H j).dimension := by
  let B := fieldSize k Δ j
  have hB : 2 ≤ B := fieldSize_ge_two k Δ j
  have hpos : 0 < B := by omega
  have hroles : 0 < roles j := by
    unfold roles
    have := Nat.two_pow_pos j
    omega
  have hmul : B ≤ B * B ^ B := Nat.le_mul_of_pos_right _ (pow_pos hpos _)
  exact (hB.trans hmul).trans (Nat.le_self_pow (mul_pos hroles hpos).ne' _)

/-- A list of local checks on precisely the sites named by each sampling outcome.
The overlap bound is obtained from the concrete walk columns, independently of
whether an individual reject matrix happens to be zero. -/
@[expose] noncomputable def package
    (P : ∀ r : Check H j, RowProjector (plan H j).dimension r) :
    ProjectorEnsemble (activeSide H ^ 2) (plan H j).dimension 2 (overlap k Δ j)
      (Fintype.card (Check H j)) := by
  letI : NeZero (activeSide H ^ 2) := ⟨(walkSites_pos H).ne'⟩
  exact packetEnsemble (plan_dimension_ge_two H j) (Nat.succ_pos _)
    (show 0 < fieldSize k Δ j from Nat.two_pow_pos _) (walkLaw_nonneg H j)
    (walkLaw_symm H j) (sum_walkLaw H j) (walkLaw_int H j) P

/-- Package repeated rows at the original sites. Keeping this change of coordinates
independent of the schedule avoids expanding the binary alphabet in later proofs. -/
@[expose] noncomputable def repeatedOutput {N q g M t : ℕ}
    (A : ProjectorEnsemble N q 2 g M) (ht : 0 < t) : Output :=
  ⟨N, q ^ t, g, M, Repetition.repeatedEnsemble A ht⟩

/-- Repetition of the packaged occurrences. No probe or reserve position is part of
the sampling index: a single row tests all copies. -/
@[expose] noncomputable def amplify
    (P : ∀ r : Check H j, RowProjector (plan H j).dimension r) : Output :=
  repeatedOutput (package H j P) (copies_pos k Δ j)

variable (P : ∀ r : Check H j, RowProjector (plan H j).dimension r)

/-- Active compression prevents the square size from scaling with a binary count
of idle wires. This is the only branch that needs an active occurrence. -/
theorem amplify_sites (ha : 0 < (nonemptyIndices H).length) :
    (amplify H j P).sites ≤ 4 * min n (k * H.M) :=
  activeSide_sq_le H (activeWires_pos H ha)

/-- Each of the t copies stores R times B packets per site, each containing B plus
one binary field symbols. No quotient or rounding is needed in this count. -/
theorem amplify_dimension :
    (amplify H j P).dim = 2 ^ dataWidth k Δ j :=
  Packets.repeated_site_dimension_eq_pow_two (roles j) (copies k Δ j)
    (show fieldSize k Δ j = 2 ^ fieldBits k Δ j from rfl)

-- Keep the output projection separate from the concrete binary dimensions. Its
-- reduction to the underlying row index should not evaluate those dimensions.
private theorem repeated_positive {N q g M t : ℕ} (H : ProjectorEnsemble N q 2 g M)
    (ht : 0 < t) (h : ∀ i, 0 < H.weight i) :
    let o : Output := ⟨N, q ^ t, g, M, Repetition.repeatedEnsemble H ht⟩
    ∀ i, 0 < o.checks.weight i := by
  intro _ i
  exact h i

/-- All the listed checks have strictly positive prices, including loops.
The repetition changes no price. -/
theorem amplify_weight_pos : ∀ i, 0 < (amplify H j P).checks.weight i := by
  refine repeated_positive (package H j P) (copies_pos k Δ j) ?_
  let _ : NeZero (activeSide H ^ 2) := ⟨(walkSites_pos H).ne'⟩
  intro i
  unfold package
  rw [packetEnsemble_weight]
  exact rowPrice_pos (Nat.succ_pos _) _

end SpectralSoundness.Input

end
