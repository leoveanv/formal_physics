/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Families

/-!
# Recovering ordered ports from a selected price key

The symmetry reader needs site names in the same order as the local matrix axes.
The key contains two counters, but only a non-loop pair can have a second port.
The port ordinal is fixed; both counters are read from the actual request.

* `pair_site` identifies the extrema of the sorted support, allowing equal endpoints.
* `key_port_fields` relates the framed counters of any row to its ordered site.
* `port_order` recovers that site's unary name from the served tape.
-/

public section

namespace SpectralSoundness.Access

open Compute Input Schedule Physical Generator Reduction Packets Walk

variable {k Δ j : ℕ}

-- The pair representative is already sorted. Even on the diagonal its first site is least.
private lemma pair_site {N d : ℕ} {u v : Fin N} (huv : u ≤ v)
    (h : ({u, v} : Finset (Fin N)).card = d) (b : Fin d) :
    (({u, v} : Finset (Fin N)).orderIsoOfFin h b).val = if b.val = 0 then u else v := by
  let e := ({u, v} : Finset (Fin N)).orderIsoOfFin h
  have mem := (e b).property
  simp only [Finset.mem_insert, Finset.mem_singleton] at mem
  split
  next hb =>
    obtain ⟨i, hi⟩ := e.surjective ⟨u, Finset.mem_insert_self ..⟩
    have le := e.monotone (show b ≤ i by omega)
    rw [hi] at le
    exact le_antisymm le (mem.elim Eq.ge fun hv ↦ huv.trans_eq hv.symm)
  next hb =>
    have hd : d ≤ 2 := h ▸ Finset.card_le_two
    obtain ⟨i, hi⟩ := e.surjective ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
    have le := e.monotone (show i ≤ b by omega)
    rw [hi] at le
    exact le_antisymm (mem.elim (fun hu ↦ hu.trans_le huv) Eq.le) le

-- A vertex key's second counter is a local check index, never a site.
private lemma key_port_fields {N J d : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (r : PacketRow Q J) (h : (rowSites r).card = d) (b : Fin d) :
    ∃ a c : Bits, (keyBits (rowKey Q J r)).tail = pack a c ∧
      (if b.val = 0 then a else c) = tally ((rowSites r).orderIsoOfFin h b).val.val := by
  cases r with
  | inl v =>
    refine ⟨tally v.1.val, tally v.2.val, rfl, ?_⟩
    have hd : d = 1 := h.symm.trans (card_rowSites_inl Q v)
    have mem := ((rowSites (Q := Q) (.inl v)).orderIsoOfFin h b).property
    rw [ite_eq_left (show b.val = 0 by omega), Finset.mem_singleton.mp mem]
  | inr p =>
    refine ⟨tally p.1.1.val, tally p.1.2.val, rfl, ?_⟩
    refine Eq.trans ?_ (congrArg (fun z : Fin N ↦ tally z.val) (pair_site p.property.1 h b).symm)
    split <;> rfl

/-- Recover the requested site in increasing port order from the selected occurrence key. -/
theorem port_order {I : Type} {x : I → Bits} {s : I → Served k Δ j}
    {d : ℕ} (h : ∀ i, (sitesOn (s i)).card = d)
    (tape : Feasible x (fun i ↦ (s i).tape)) (b : Fin d) :
    Feasible x (fun i ↦ tally (names (s i) (h i) b).val.val) := by
  have request := tape.trans ((served_fields k Δ j).reindex s)
  have bits := request.trans ((selected_bits k Δ j).reindex fun i ↦ (s i).selection)
  choose a c fields site using fun i ↦ key_port_fields (selected (s i).selection) (h i) b
  have data : Feasible x (fun i ↦ pack (a i) (c i)) := bits.tail.congr fields
  have port : Feasible x (fun i ↦ if b.val = 0 then a i else c i) := by
    by_cases hb : b.val = 0
    · simpa only [ite_eq_left hb] using data.fst
    · simpa only [ite_eq_right hb] using data.snd
  exact port.congr site

end SpectralSoundness.Access

end
