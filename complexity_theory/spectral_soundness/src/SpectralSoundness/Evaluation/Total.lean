/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Access
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Paying for every check on the original input scale

The ambient qubit bound can be much larger than the tape. Cover the actual check
indices by their incident sites and bound the padded square by the number of input
bits. This gives a linear bound with no assumption that all qubits occur.

* `packet_count_le_length` keeps separate occurrences on equal supports.
* `totalStackBudget` reserves the interpreter cost once, then pays for the scan
  and both numerical programs at each index.
-/

public section

namespace SpectralSoundness.Generator

open Input Schedule Walk Polynomial Finset

-- Each pair has at least one endpoint, also in the case of a self-loop.
private theorem count_by_ports {N J B : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (h : ∀ w, #{r : PacketRow Q J | w ∈ rowSites r} ≤ B) :
    Fintype.card (PacketRow Q J) ≤ N * B := by
  let atSite := fun w ↦ univ.filter fun r : PacketRow Q J ↦ w ∈ rowSites r
  have cover : univ ⊆ univ.biUnion atSite := by
    intro r _
    apply mem_biUnion.mpr
    cases r with
    | inl v => exact ⟨v.1, mem_univ _, mem_filter.mpr ⟨mem_univ _, mem_singleton_self _⟩⟩
    | inr e => exact ⟨e.1.1, mem_univ _, mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _⟩⟩
  have bound := (card_le_card cover).trans
    (card_biUnion_le_card_mul univ atSite B fun w _ ↦ h w)
  simpa only [card_univ, Fintype.card_fin] using bound

-- Project out the cardinality before substituting the scheduled alphabet.
private theorem repeated_count {N q g M t : ℕ} (A : ProjectorEnsemble N q 2 g M)
    (ht : 0 < t) : (repeatedOutput A ht).count = M := rfl

/-- Linear count in the length of the input before canonicalization, without
an ambient wire count or a comparison between input and output lengths. -/
theorem packet_count_le_length {Γ : LocalLiteralLanguage} {k Δ n j : ℕ}
    (H : InputHamiltonianSpec Γ k Δ n) (hj : 0 < j) :
    (packetOutput (canonicalInput H) hj).count ≤
      4 * (encodeInput H).length * (Δ + 2 + fieldSize k Δ j ^ 2) := by
  let K := canonicalInput H
  have sites : activeSide K ^ 2 ≤ 4 * (encodeInput H).length := by
    rw [← encodeInput_canonicalInput_length H]
    exact siteCount_le_four_length K
  have count := count_by_ports (card_incident_le (Δ + 2)
    (show 0 < fieldSize k Δ j from Nat.two_pow_pos _) (walkLaw_nonneg K j)
    (walkLaw_symm K j) (sum_walkLaw K j) (walkLaw_int K j))
  exact (repeated_count (package K j (packetCheck K hj)) (copies_pos k Δ j)).trans_le
    (count.trans (Nat.mul_le_mul_right _ sites))

/-- Polynomial bound on the reconstruction, symbolic construction, and all
guarded numeric evaluations, including the two stack traffic allowances. -/
@[expose] noncomputable def totalStackBudget (k Δ j : ℕ) (reader : PolyTime) : ℕ[X] :=
  let clock := Reduction.LiteralQuery.clockPolynomial reader k
  let test := packetEvaluationPolynomial k Δ j clock clock
  let refl := packetReflectionPolynomial k Δ j clock clock
  interpreterPolynomial k Δ j +
    (4 * X * C (Δ + 2 + fieldSize k Δ j ^ 2)) *
      (symbolicPolynomial k Δ j + (3 * test + 3 * refl))

-- All coefficients are natural, so increasing the length bound never reduces a charge.
private theorem monotone_eval (P : ℕ[X]) {x y : ℕ} (h : x ≤ y) : P.eval x ≤ P.eval y := by
  rw [eval_eq_sum, eval_eq_sum]
  exact Finset.sum_le_sum fun d _ ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h d)

/-- Aggregate actual per-occurrence charges before substituting the polynomial
bounds. Repeated queries to the same reader are charged separately. -/
theorem stack_total_le {Γ : LocalLiteralLanguage} {k Δ n j : ℕ}
    (H : InputHamiltonianSpec Γ k Δ n) (hj : 0 < j) (reader : PolyTime) (p : ℕ)
    (cost : Fin (packetOutput (canonicalInput H) hj).count → ℕ)
    (bound : ∀ i,
      let L := (encodeInput H).length + p
      let budget := Reduction.LiteralQuery.clockPolynomial reader k
      cost i ≤ 3 * (packetEvaluationPolynomial k Δ j budget budget).eval L +
        3 * (packetReflectionPolynomial k Δ j budget budget).eval L) :
    interpreterWork H j + (∑ i, (symbolicWork (canonicalInput H) hj i + cost i)) ≤
      (totalStackBudget k Δ j reader).eval ((encodeInput H).length + p) := by
  let L := (encodeInput H).length
  let budget := Reduction.LiteralQuery.clockPolynomial reader k
  let test := packetEvaluationPolynomial k Δ j budget budget
  let refl := packetReflectionPolynomial k Δ j budget budget
  have inc : L ≤ L + p := Nat.le_add_right ..
  simp only [totalStackBudget, eval_add, eval_mul, eval_C, eval_X, eval_ofNat]
  refine Nat.add_le_add ((interpreterWork_le H j).trans (monotone_eval _ inc)) ?_
  let unit := (symbolicPolynomial k Δ j).eval (L + p) +
    (3 * test.eval (L + p) + 3 * refl.eval (L + p))
  refine le_trans (b := ∑ _i : Fin (packetOutput (canonicalInput H) hj).count, unit) ?_ ?_
  · exact sum_le_sum fun i _ ↦ Nat.add_le_add
      ((canonical_symbolicWork_le H hj i).trans (monotone_eval _ inc)) (bound i)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((packet_count_le_length H hj).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ inc)))

end SpectralSoundness.Generator

end
