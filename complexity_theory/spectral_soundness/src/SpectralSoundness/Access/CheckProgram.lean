/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.SiteOrder

/-!
# Selecting a single-copy matrix entry from its price key

The pair tag always asks for the simultaneous orbit test, even when both
endpoints agree. For a vertex, the second counter is zero for symmetry
and one plus the color otherwise. Its first unary bit therefore decides
the branch, and its tail is exactly the color counter.

* `color_fields` reads this branch bit without interpreting any literal.
* `orbit_entry` and `color_entry` identify the actual template entry after the
  ordered port pullback. The latter uses that a vertex has one port.
* `block_process` combines the two uniform families on the selected branch.
-/

public section

namespace SpectralSoundness.Access

open Compute Input Schedule Physical Generator Reduction Walk

variable {N G B g m d : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    {F : Type} [Field F] [Fintype F] [DecidableEq F]

-- In a pair key the second counter must not be interpreted as a color.
private def isColor : PacketRow Q (g + 1) → Bool
  | .inl v => Fin.cases false (fun _ ↦ true) v.2
  | .inr _ => false

private theorem color_fields (r : PacketRow Q (g + 1)) :
    ∃ a b : Bits, (keyBits (rowKey Q (g + 1) r)).tail = pack a b ∧
      (if (keyBits (rowKey Q (g + 1) r)).headD false then [false]
        else [b.headD false]) = [isColor r] := by
  rcases r with ⟨w, c⟩ | p
  · refine ⟨tally w.val, tally c.val, rfl, ?_⟩
    cases c using Fin.cases with
    | zero => rfl
    | succ i =>
      change [(tally (i.val + 1)).headD false] = [true]
      rw [tally, List.replicate_succ]
      rfl
  · exact ⟨tally p.val.1.val, tally p.val.2.val, rfl, rfl⟩

private theorem color_row {r : PacketRow Q (g + 1)} (hc : isColor r = true) :
    ∃ (w : Fin N) (c : Fin g), r = .inl (w, c.succ) := by
  rcases r with ⟨w, c⟩ | p
  · cases c using Fin.cases with
    | zero => contradiction
    | succ i => exact ⟨w, i, rfl⟩
  · contradiction

private theorem orbit_entry (p : Plan N G B g F (Fin m)) (hG : 2 ≤ G)
    (r : PacketRow Q (g + 1)) (h : (rowSites r).card = d) (hc : isColor r = false)
    (z : RowAddress (fun i ↦ (p.row i).arity) → RatPair) (u v : Fin d → Fin (dim G B)) :
    let e := ((rowSites r).orderIsoOfFin h).toEquiv
    let T := (portTemplate p hG r).pullback ((finCongr h.symm).arrowCongr (Equiv.refl _))
    (RatPair.mk (p.symmetryRejectEntry (rowSites r) (u ∘ e.symm) (v ∘ e.symm)) 0).word =
      atCell T z u v := by
  subst d
  rcases r with ⟨w, c⟩ | a
  · cases c using Fin.cases with
    | zero => rfl
    | succ => contradiction
  · rfl

-- The two outer digit vectors are constant because there is exactly one site.
private theorem color_entry (p : Plan N G B g F (Fin m)) (hG : 2 ≤ G)
    (r : PacketRow Q (g + 1)) (h : (rowSites r).card = d)
    (w : Fin N) (c : Fin g) (hc : r = .inl (w, c.succ))
    (z : RowAddress (fun i ↦ (p.row i).arity) → RatPair) (u v : Fin d → Fin (dim G B))
    (i : Fin d) :
    let T := (portTemplate p hG r).pullback ((finCongr h.symm).arrowCongr (Equiv.refl _))
    atCell (p.colorRun w c hG).value z (fun _ ↦ u i) (fun _ ↦ v i) = atCell T z u v := by
  subst r
  have hd := h.symm.trans (card_rowSites_inl Q (w, c.succ))
  have : Subsingleton (Fin d) := by rw [hd]; infer_instance
  have hu : u = fun _ ↦ u i := funext fun a ↦ congrArg u (Subsingleton.elim a i)
  have hv : v = fun _ ↦ v i := funext fun a ↦ congrArg v (Subsingleton.elim a i)
  rw [hu, hv]
  rfl

variable {k Δ j : ℕ} {I : Type} {x : I → Bits} {s : I → Served k Δ j}

private theorem selected_color (tape : Feasible x (fun i ↦ (s i).tape)) :
    Feasible x (fun i ↦ [isColor (selected (s i).selection)]) := by
  have req := tape.trans ((served_fields k Δ j).reindex s)
  have bits := req.trans ((selected_bits k Δ j).reindex fun i ↦ (s i).selection)
  choose a b key flag using fun i ↦ color_fields (selected (s i).selection)
  have data : Feasible x (fun i ↦ pack (a i) (b i)) := bits.tail.congr key
  exact (bits.head.ite (.const x [false]) data.snd.head).congr flag

private theorem vertex_case {hj : 0 < j} (colors : ColorProcess k Δ j hj)
    (h : ∀ i, (sitesOn (s i)).card = d) (refl : Bool)
    (tape : Feasible x (fun i ↦ (s i).tape))
    (hc : ∀ i, isColor (selected (s i).selection) = true)
    (u v : Fin d → Site k Δ j) :
    Feasible x (fun i ↦ atCell (blockAt (s i) hj d (h i)) (datum (s i) refl) u v) := by
  choose w c row using fun i ↦ color_row (hc i)
  have req := tape.trans ((served_fields k Δ j).reindex s)
  have bits := req.trans ((selected_bits k Δ j).reindex fun i ↦ (s i).selection)
  have data : Feasible x (fun i ↦ pack (tally (w i).val) (tally ((c i).val + 1))) := by
    refine bits.tail.congr fun i ↦ ?_
    unfold key
    rw [row i]
    rfl
  have color : Feasible x (fun i ↦ tally (c i).val) := by
    refine data.snd.tail.congr fun i ↦ ?_
    rw [tally, List.replicate_succ]
    rfl
  by_cases ne : Nonempty I
  · obtain ⟨a⟩ := ne
    have one : d = 1 := by
      rw [← h a, sitesOn, row a, card_rowSites_inl]
    let b : Fin d := ⟨0, by omega⟩
    refine (colors (s := s) (w := w) (c := c) refl tape data.fst color (u b) (v b)).congr ?_
    intro i
    classical
    exact color_entry (sitePlan (s i)) (gain_ge_two hj) _ (h i) _ _ (row i)
      (datum (s i) refl) u v b
  · exact (Feasible.const x []).congr fun i ↦ (ne ⟨i⟩).elim

/-- Dispatch on the actual price key and use the same increasing port order as
the selected syntax. Neither the instance nor the key is fixed by the program. -/
theorem block_process {hj : 0 < j} (orbits : OrbitProcess k Δ j)
    (colors : ColorProcess k Δ j hj) : BlockProcess k Δ j hj := by
  intro I x s d h refl tape u v
  refine (selected_color tape).branch ?_ ?_
  · let J := {i // isColor (selected (s i).selection) = true}
    let t := fun i : J ↦ s i.val
    exact vertex_case (s := t) (d := d) colors (fun i ↦ h i.val) refl
      (tape.reindex (fun i : J ↦ i.val)) (fun i ↦ i.property) u v
  · let J := {i // isColor (selected (s i).selection) = false}
    let t := fun i : J ↦ s i.val
    have a := tape.reindex (fun i : J ↦ i.val)
    have b := fun i : J ↦ h i.val
    refine (orbits (s := t) (d := d) b a (port_order (s := t) (d := d) b a) u v).congr ?_
    intro i
    classical
    exact orbit_entry (sitePlan (t i)) (gain_ge_two hj) (selected (t i).selection)
      (b i) i.property (datum (t i) refl) u v

end SpectralSoundness.Access

end
