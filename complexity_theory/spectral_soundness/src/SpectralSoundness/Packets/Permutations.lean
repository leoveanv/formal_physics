/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Packets.Transpositions
import Mathlib.GroupTheory.Perm.Support

/-!
# Short words in checked exchanges

Fix a moved slot by exchanging it with its image. This strictly decreases the number
of moved slots, and undoing the exchange recovers the original permutation. Routing each
exchange through the connected slot graph therefore incurs a quadratic total length.
The empty word already handles the identity, including the only permutation of one slot.

* `exists_permutation_word` supplies the word and length bound for the mass estimate.
-/

public section

namespace SpectralSoundness.Packets

open Equiv

variable {I : Type*} [Fintype I] [DecidableEq I] {G : SimpleGraph I}

-- Charge each routed transposition to a distinct slot removed from the support.
private theorem exists_permutation_word_of_support (hG : G.Connected) (σ : Perm I) :
    ∃ w : List G.Dart, w.length ≤ 2 * Fintype.card I * σ.support.card ∧
      (w.map edgeSwap).prod = σ := by
  induction h : σ.support.card using Nat.strong_induction_on generalizing σ with
  | ind n ih =>
    by_cases hσ : σ = 1
    · exact ⟨[], Nat.zero_le _, hσ.symm⟩
    obtain ⟨i, hi⟩ := Finset.card_pos.mp
      (Nat.zero_lt_of_lt (Perm.one_lt_card_support_of_ne_one hσ))
    have hlt := (Perm.card_support_swap_mul (Perm.mem_support.mp hi)).trans_eq h
    obtain ⟨u, hu, eu⟩ := exists_swap_word hG i (σ i)
    obtain ⟨v, hv, ev⟩ := ih _ hlt _ rfl
    -- Prepend the same involution to the shorter permutation's word.
    refine ⟨u ++ v, ?_, ?_⟩
    · rw [List.length_append, Nat.add_comm]
      refine (Nat.add_le_add hv hu).trans ?_
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hlt
    · rw [List.map_append, List.prod_append, eu, ev, swap_mul_self_mul]

/-- Every permutation of a connected finite slot graph is a product of at most twice
the squared slot count in transpositions, each along a checked edge. -/
theorem exists_permutation_word (hG : G.Connected) (σ : Perm I) :
    ∃ w : List G.Dart, w.length ≤ 2 * Fintype.card I ^ 2 ∧ (w.map edgeSwap).prod = σ := by
  obtain ⟨w, hw, he⟩ := exists_permutation_word_of_support hG σ
  refine ⟨w, hw.trans ?_, he⟩
  rw [sq, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ σ.support.card_le_univ

end SpectralSoundness.Packets

end
