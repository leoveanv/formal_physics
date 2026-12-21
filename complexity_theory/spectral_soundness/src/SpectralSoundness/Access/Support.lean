/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Active
import SpectralSoundness.Compute.FinSum

/-!
# Co-support edges and padding from the compact tape

The walk counts all eight square labels, but adds a single edge for each distinct
off-diagonal neighbor sharing a row. A witness has a port, so the scan needs only
the retained lists. Summing its indicators over the numbered square gives the
neighbor count used to pad the diagonal, without traversing the ambient register.

* `support_cells` supplies the exact binary entries for the subsequent matrix powers.
-/

public section

namespace SpectralSoundness.Access

open Compute Generator Input Reduction

variable {k Δ : ℕ}

-- The list is ordered, but only membership matters for edges.
private theorem mem_ports (a : Active k Δ) (i : Fin a.canonical.M)
    (u : Fin (activeSide a.canonical ^ 2)) :
    u.val ∈ List.ofFn (fun j ↦ (walkPlace a.canonical i j).val) ↔
      u ∈ walkSupport a.canonical i := by
  rw [walkSupport_eq_map]
  simp only [List.mem_ofFn, Finset.mem_map, Finset.mem_univ, true_and, Fin.ext_iff]

private def joint (u v : ℕ) (row : List ℕ) : Bool :=
  decide (u ∈ row) && decide (v ∈ row)

-- A witnessing row has a port and therefore survives scalar deletion.
private theorem shared_row (a : Active k Δ) (u v : Fin (activeSide a.canonical ^ 2)) :
    a.ports.any (joint u.val v.val) = true ↔
      ∃ i, (squareIndex a.canonical).symm u ∈ squareSupport a.canonical i ∧
        (squareIndex a.canonical).symm v ∈ squareSupport a.canonical i := by
  simp only [List.any_eq_true, joint, Bool.and_eq_true, decide_eq_true_eq,
    Active.ports, List.mem_map, ← mem_walkSupport]
  constructor
  · rintro ⟨_, ⟨i, _, rfl⟩, hu, hv⟩
    exact ⟨i, (mem_ports a i u).mp hu, (mem_ports a i v).mp hv⟩
  · rintro ⟨i, hu, hv⟩
    have pos := Finset.card_pos.mpr (show (walkSupport a.canonical i).Nonempty from ⟨u, hu⟩)
    rw [card_walkSupport] at pos
    exact ⟨_, ⟨i, (mem_nonemptyIndices a.canonical i).mpr pos, rfl⟩,
      (mem_ports a i u).mpr hu, (mem_ports a i v).mpr hv⟩

private def edge (rows : List (List ℕ)) (u v : ℕ) : ℕ :=
  if u = v then 0 else if rows.any (joint u v) then 1 else 0

-- Repeated witnesses give only one edge, and no diagonal edge.
private theorem edge_eq (a : Active k Δ) (u v : Fin (activeSide a.canonical ^ 2)) :
    edge a.ports u.val v.val =
      if (squareIndex a.canonical).symm v ∈
          (walkGraph a.canonical).neighbors ((squareIndex a.canonical).symm u)
        then 1 else 0 := by
  simp only [edge, shared_row, walkGraph, Finset.mem_filter, Finset.mem_univ, true_and,
    CoSupport, ne_eq, (squareIndex a.canonical).symm.injective.eq_iff, Fin.ext_iff]
  by_cases h : u.val = v.val <;> simp only [h, not_true_eq_false, not_false_eq_true,
    false_and, true_and, ite_true, ite_false]

-- The counter ranges over physical sites, not the numerical ambient bound.
private theorem sum_edge (a : Active k Δ) (u : Fin (activeSide a.canonical ^ 2)) :
    (∑ v : Fin (activeSide a.canonical ^ 2), edge a.ports u.val v.val) =
      ((walkGraph a.canonical).neighbors ((squareIndex a.canonical).symm u)).card := by
  rw [Finset.card_eq_sum_ite (Finset.subset_univ _)]
  exact Fintype.sum_equiv (squareIndex a.canonical).symm _ _ (edge_eq a u)

-- Search only the encoded rows. Both addresses are compared as binary data.
private theorem edge_bits {I : Type} {x : I → Bits} {rows : I → List (List ℕ)} {u v : I → ℕ}
    (h : Feasible x (fun i ↦ series (series Nat.bits) (rows i)))
    (hu : Feasible x (fun i ↦ tally (u i))) (hv : Feasible x (fun i ↦ tally (v i))) :
    Feasible x (fun i ↦ (edge (rows i) (u i) (v i)).bits) := by
  let src := fun z : (i : I) × {row // row ∈ rows i} ↦ z.1
  have req := Feasible.id (fun z : (i : I) × {row // row ∈ rows i} ↦
    pack (x z.1) (series Nat.bits z.2.val))
  have left := req.snd.present (req.fst.trans (hu.binary.reindex src))
  have right := req.snd.present (req.fst.trans (hv.binary.reindex src))
  have both := left.ite right (Feasible.const _ [false])
  have found := h.any_list (f := fun i ↦ joint (u i) (v i)) (both.congr fun z ↦ by
    unfold joint
    cases decide (u z.1 ∈ z.2.val) <;> rfl)
  have zero := Feasible.const x (0 : ℕ).bits
  have hit := found.ite (Feasible.const x (1 : ℕ).bits) zero
  exact ((hu.tally_eq hv).select zero hit).congr fun i ↦ by simp only [edge, apply_ite Nat.bits]

-- Reuse the same test for each candidate target when counting the neighbors of the source.
private theorem count_bits {I : Type} {x : I → Bits} {a : I → Active k Δ}
    {u : (i : I) → Fin (a i).sites}
    (h : Feasible x (fun i ↦ series (series Nat.bits) (a i).ports))
    (hs : Feasible x (fun i ↦ tally (activeSide (a i).canonical)))
    (hu : Feasible x (fun i ↦ tally (u i).val)) :
    Feasible x (fun i ↦ ((walkGraph (a i).canonical).neighbors
      ((squareIndex (a i).canonical).symm (u i))).card.bits) := by
  have len : Feasible x (fun i ↦ tally (a i).sites) := hs.tally_pow 2
  let src := fun z : (i : I) × Fin (a i).sites ↦ z.1
  have req := Feasible.id (fun z : (i : I) × Fin (a i).sites ↦ pack (x z.1) (tally z.2.val))
  have step := edge_bits (req.fst.trans (h.reindex src)) (req.fst.trans (hu.reindex src)) req.snd
  have total := len.sum_bits (f := fun i v ↦ edge (a i).ports (u i).val v.val) step
  exact total.congr fun i ↦ congrArg Nat.bits (sum_edge (a i) (u i))

/-- Compute the labeled walk entry from the base labels and retained port lists. Each
distinct shared target contributes once, and only the diagonal gets padding loops. -/
theorem support_cells
    (hp : Feasible (Active.tape (k := k) (Δ := Δ)) (fun a ↦ series (series Nat.bits) a.ports))
    (hs : Feasible (Active.tape (k := k) (Δ := Δ)) (fun a ↦ tally (activeSide a.canonical)))
    (base : Feasible (cellInput (size := Active.sites) (Active.tape (k := k) (Δ := Δ)))
      (cellOutput (size := Active.sites) (fun a ↦ Matrix.of fun u v ↦
        Walk.squareMultiplicity ((squareIndex a.canonical).symm u)
          ((squareIndex a.canonical).symm v)))) :
    Feasible (cellInput (size := Active.sites) (Active.tape (k := k) (Δ := Δ)))
      (cellOutput (size := Active.sites) (fun a ↦ walkAdjacency a.canonical)) := by
  let x := cellInput (size := Active.sites) (Active.tape (k := k) (Δ := Δ))
  let src := fun z : Cell (Active.sites (k := k) (Δ := Δ)) ↦ z.1
  have req := Feasible.id x
  have rows := req.fst.trans (hp.reindex src)
  have size := req.fst.trans (hs.reindex src)
  have extra := edge_bits rows req.snd.fst req.snd.snd
  have count := count_bits (a := src) (u := fun z ↦ z.2.1) rows size req.snd.fst
  have used := (Feasible.const x (8 : ℕ).bits).add count
  have rest := (Feasible.const x (Schedule.degree k Δ).bits).sub used
  have loops := (req.snd.fst.tally_eq req.snd.snd).select rest (Feasible.const x (0 : ℕ).bits)
  have pad : Feasible x (fun z ↦ (if z.2.1.val = z.2.2.val then Schedule.degree k Δ -
      (8 + ((walkGraph z.1.canonical).neighbors
        ((squareIndex z.1.canonical).symm z.2.1)).card) else 0).bits) :=
    loops.congr fun _ ↦ (apply_ite Nat.bits ..).symm
  unfold cellOutput at base
  refine ((base.add extra).add pad).congr fun z ↦ ?_
  simp only [cellOutput, walkAdjacency, Matrix.of_apply, Walk.CoSupport.multiplicity,
    (squareIndex z.1.canonical).symm.injective.eq_iff, Fin.ext_iff]
  rw [edge_eq (src z) z.2.1 z.2.2]
  rfl

end SpectralSoundness.Access

end
