/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Reduction.Incidence
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Extra edges from declared supports

Each row spans a clique on the padded square. The walk needs just one extra edge per distinct
pair, even if several occurrences witness the same pair. Loops are supplied separately.

* `CoSupport` tests whether two different vertices belong to a common row.
* `eq_or_coSupport` supplies the two cases for a walk step between ports of one row.
* `coSupport_degree_le` covers the neighbors by at most `din + 1` incident rows, each
  contributing at most `k - 1` vertices after erasing the starting point.
-/

public section

namespace SpectralSoundness.Input

variable {Γ : LocalLiteralLanguage} {k din n : ℕ} (H : InputHamiltonianSpec Γ k din n)

/-- The extra undirected edge contributed by one or more occurrences, excluding loops. -/
@[expose] def CoSupport (x y : SquareVertex H) : Prop :=
  x ≠ y ∧ ∃ i, x ∈ squareSupport H i ∧ y ∈ squareSupport H i

/-- Search only the supplied rows and their embedded supports for an edge witness. -/
instance decidableCoSupport : DecidableRel (CoSupport H) := by
  intro x y
  unfold CoSupport
  infer_instance

/-- The same row witnesses the reverse edge. -/
theorem coSupport_symm {x y : SquareVertex H} : CoSupport H x y → CoSupport H y x := by
  rintro ⟨hne, i, hx, hy⟩
  exact ⟨hne.symm, i, hy, hx⟩

/-- No diagonal entry is spent on the support edges. -/
theorem coSupport_irrefl (x : SquareVertex H) : ¬ CoSupport H x x := fun h ↦ h.1 rfl

/-- Two vertices of a row either coincide or are connected by a support edge. -/
theorem eq_or_coSupport {i : Fin H.M} {x y : SquareVertex H}
    (hx : x ∈ squareSupport H i) (hy : y ∈ squareSupport H i) : x = y ∨ CoSupport H x y :=
  (eq_or_ne x y).imp_right fun h ↦ ⟨h, i, hx, hy⟩

/-- In particular, the walk can use the loop or an edge for any two ordered input ports. -/
theorem squarePlace_eq_or_coSupport (i : Fin H.M) (p q : Fin (H.arity i).val) :
    squarePlace H i p = squarePlace H i q ∨
      CoSupport H (squarePlace H i p) (squarePlace H i q) := by
  apply eq_or_coSupport H (i := i) <;>
    rw [squareSupport_eq_map] <;> exact Finset.mem_map_of_mem _ (Finset.mem_univ _)

/-- Distinct extra neighbors fit the degree budget for the walk, even with repeated rows. -/
theorem coSupport_degree_le (x : SquareVertex H) :
    (Finset.univ.filter (CoSupport H x)).card ≤ (k - 1) * (din + 1) := by
  let rows := Finset.univ.filter fun i ↦ x ∈ squareSupport H i
  let others := fun i ↦ (squareSupport H i).erase x
  -- A union forgets repeated witnesses for a single edge.
  have cover : Finset.univ.filter (CoSupport H x) ⊆ rows.biUnion others := by
    intro y hy
    obtain ⟨hne, i, hx, hy⟩ := (Finset.mem_filter.mp hy).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
      Finset.mem_erase.mpr ⟨hne.symm, hy⟩⟩
  have bound (i) (hi : i ∈ rows) : (others i).card ≤ k - 1 := by
    dsimp only [others]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hi).2, card_squareSupport]
    exact Nat.sub_le_sub_right (Nat.le_of_lt_succ (H.arity i).isLt) 1
  refine (Finset.card_le_card cover).trans
    ((Finset.card_biUnion_le_card_mul rows others _ bound).trans ?_)
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (square_incident_count_le H x)

end SpectralSoundness.Input

end
