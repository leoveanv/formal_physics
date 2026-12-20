/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Routing an exchange through checked links

The vertices of a connected graph are the slots of one packet role. A dart records both
the endpoints and evidence that their exchange is checked. To swap the ends of a path,
conjugate the exchange on its tail by its first edge. The final edge needs only one use.
This gives the linear cost per transposition used in the permutation bound.

* `edgeSwap` exchanges the ends of a checked edge.
* `exists_swap_word` routes one transposition with at most twice the slot count in swaps.
* `exists_perm_adj` moves a specified distinct pair into a checked pair.
-/

public section

namespace SpectralSoundness.Packets

open Equiv

variable {I : Type*} [DecidableEq I] {G : SimpleGraph I}

/-- The transposition on a checked pair. A list of darts certifies adjacency at every step
independently of the order in which the corresponding permutations act. -/
@[expose] def edgeSwap (d : G.Dart) : Perm I := swap d.fst d.snd

-- A walk suffices for routing; simplicity will be used only for the length bound.
private theorem exists_swap_word_of_walk {i j : I} (p : G.Walk i j) :
    ∃ w : List G.Dart, w.length ≤ 2 * p.length ∧ (w.map edgeSwap).prod = swap i j := by
  induction p with
  | nil => exact ⟨[], Nat.zero_le _, (swap_eq_one_iff.mpr rfl).symm⟩
  | @cons i k j hik p ih =>
    -- A return to the start needs no exchange; a direct edge needs just one.
    rcases eq_or_ne i j with hij | hij
    · exact ⟨[], Nat.zero_le _, (swap_eq_one_iff.mpr hij).symm⟩
    rcases eq_or_ne k j with hkj | hkj
    · subst j
      refine ⟨[⟨(i, k), hik⟩], ?_, ?_⟩
      · rw [List.length_singleton, SimpleGraph.Walk.length_cons]
        omega
      · exact mul_one (swap i k)
    -- Undo the first step after routing the tail, restoring all intermediate slots.
    obtain ⟨w, hw, hprod⟩ := ih
    let d : G.Dart := ⟨(k, i), hik.symm⟩
    refine ⟨d :: (w ++ [d]), ?_, ?_⟩
    · rw [List.length_cons, List.length_append, List.length_singleton,
        SimpleGraph.Walk.length_cons]
      omega
    · rw [List.map_cons, List.map_append, List.prod_cons, List.prod_append, hprod,
        List.map_singleton, List.prod_singleton, ← mul_assoc, swap_comm k j]
      exact swap_mul_swap_mul_swap hkj.symm hij.symm

/-- A simple path visits at most the slot count, so even a round trip costs at most twice
that count. Equal endpoints, in particular on a singleton graph, use the empty word. -/
theorem exists_swap_word [Fintype I] (hG : G.Connected) (i j : I) :
    ∃ w : List G.Dart, w.length ≤ 2 * Fintype.card I ∧ (w.map edgeSwap).prod = swap i j := by
  obtain ⟨p, hp⟩ := hG.exists_isPath i j
  obtain ⟨w, hw, he⟩ := exists_swap_word_of_walk p
  exact ⟨w, hw.trans (Nat.mul_le_mul_left _ hp.length_lt.le), he⟩

omit [DecidableEq I] in
/-- A distinct pair can be tested after a permutation: keep the first slot and move the
second to the first step of a walk joining them. No neighbor is required on a singleton. -/
theorem exists_perm_adj (hG : G.Connected) {i j : I} (hij : i ≠ j) :
    ∃ σ : Perm I, G.Adj (σ i) (σ j) := by
  classical
  obtain ⟨p⟩ := hG i j
  have h := p.adj_snd (p.not_nil_of_ne hij)
  refine ⟨swap j p.snd, ?_⟩
  rwa [swap_apply_of_ne_of_ne hij h.ne, swap_apply_left]

end SpectralSoundness.Packets

end
