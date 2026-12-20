/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Interpret
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Resource bounds for the interpreted output

The scalar exits use one qubit and one check, even when a rejecting scalar precedes
a nonempty packet branch. Otherwise the canonical input has the same number of active
occurrences, so active compression applies before the registers are repeated.

* `generated_resources` bounds sites, overlap and local dimension and proves positivity
  for the checks in the output itself.
* `generated_count_le` covers the packet rows by site incidence sets. Every row has a
  port, and repetition changes the projector but not the number of occurrences.
-/

public section

namespace SpectralSoundness.Generator

open Input Schedule Walk Finset

variable {Γ : LocalLiteralLanguage} {k Δ n j : ℕ} (H : InputHamiltonianSpec Γ k Δ n) (hj : 0 < j)

-- The full schedule can always accommodate the single qubit used by a scalar exit.
private theorem scalar_resources (reject : Bool) (k Δ j : ℕ) (hn : 3 ≤ n) :
    let o := Output.scalar reject
    o.sites ≤ 4 * n ∧ o.degree ≤ overlap k Δ j ∧ o.dim ≤ 2 ^ dataWidth k Δ j ∧
      ∀ i, 0 < o.checks.weight i := by
  have hr : 0 < roles j := by
    unfold roles
    have := Nat.two_pow_pos j
    omega
  have hw : 0 < dataWidth k Δ j :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (copies_pos k Δ j) hr)
      (Nat.two_pow_pos _)) (Nat.succ_pos _)) (fieldBits_pos k Δ j)
  exact ⟨show 1 ≤ 4 * n by omega, Nat.zero_le _, Nat.le_self_pow hw.ne' 2,
    fun _ ↦ zero_lt_one⟩

/-- The compiler's chosen branch fits the same schedule in every case. The weight
bound includes every occurrence, even if its projector is zero. -/
theorem generated_resources (hn : 3 ≤ n) :
    let o := generated H hj
    o.sites ≤ 4 * n ∧ o.degree ≤ overlap k Δ j ∧ o.dim ≤ 2 ^ dataWidth k Δ j ∧
      ∀ i, 0 < o.checks.weight i := by
  unfold generated
  split
  · exact scalar_resources true k Δ j hn
  split
  · exact scalar_resources false k Δ j hn
  next ha =>
    -- Moving scalar rows to the end preserves every positive-arity occurrence.
    have hactive : 0 < (nonemptyIndices (canonicalInput H)).length := by
      rw [nonemptyIndices_canonicalInput_length]
      exact Nat.pos_of_ne_zero ha
    let P := packetCheck (canonicalInput H) hj
    exact ⟨(amplify_sites _ j P hactive).trans (Nat.mul_le_mul_left 4 (min_le_left _ _)),
      le_rfl, (amplify_dimension _ j P).le, amplify_weight_pos _ j P⟩

-- Cover by all incident sets rather than charging a pair twice in an exact count.
private theorem card_packetRow_le {N J B : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (h : ∀ v, #{r : PacketRow Q J | v ∈ rowSites r} ≤ B) :
    Fintype.card (PacketRow Q J) ≤ N * B := by
  let incident := fun v ↦ univ.filter fun r : PacketRow Q J ↦ v ∈ rowSites r
  have cover : univ ⊆ univ.biUnion incident := by
    intro r _
    apply mem_biUnion.mpr
    cases r with
    | inl v => exact ⟨v.1, mem_univ _, mem_filter.mpr ⟨mem_univ _, mem_singleton_self _⟩⟩
    | inr p => exact ⟨p.1.1, mem_univ _, mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _⟩⟩
  rw [← card_univ]
  refine (card_le_card cover).trans ?_
  have bound := card_biUnion_le_card_mul univ incident B fun v _ ↦ h v
  rwa [card_univ, Fintype.card_fin] at bound

-- Eliminate both size projections before substituting the scheduled dimensions.
private theorem repeated_count_le {N q g M t B : ℕ} (A : ProjectorEnsemble N q 2 g M)
    (ht : 0 < t) (h : M ≤ N * B) :
    (repeatedOutput A ht).count ≤ (repeatedOutput A ht).sites * B := h

private theorem packet_count_le :
    (packetOutput H hj).count ≤ (packetOutput H hj).sites * (Δ + 2 + fieldSize k Δ j ^ 2) :=
  repeated_count_le (package H j (packetCheck H hj)) (copies_pos k Δ j)
    (card_packetRow_le (card_incident_le (Δ + 2)
      (show 0 < fieldSize k Δ j from Nat.two_pow_pos _)
      (walkLaw_nonneg H j) (walkLaw_symm H j) (sum_walkLaw H j) (walkLaw_int H j)))

/-- Linear check count at fixed parameters. The quadratic pair scan need not emit
the full square: each site meets at most the squared field size in pair rows. -/
theorem generated_count_le (hn : 3 ≤ n) :
    (generated H hj).count ≤ 4 * n * (Δ + 2 + fieldSize k Δ j ^ 2) := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (generated_resources H hj hn).1)
  have scalar : 1 ≤ 1 * (Δ + 2 + fieldSize k Δ j ^ 2) :=
    Nat.mul_pos Nat.one_pos (Nat.add_pos_left (Nat.succ_pos _) _)
  unfold generated
  split
  · exact scalar
  split
  · exact scalar
  · exact packet_count_le (canonicalInput H) hj

end SpectralSoundness.Generator

end
