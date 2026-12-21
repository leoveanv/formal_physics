/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Families

/-!
# Computing a factor on a legal label sector

The compressed occurrence number and field seed vary throughout the product.
The finite lookup key consists of the ordered port masks and the seed, never
the unbounded source names or the literal itself. The occurrence counter is
kept separately for addressing the supplied responses.

* `mask_from_ports` compares each operand with every slot owner in column order.
* `mask_seed_table` bounds the lookup by locality and the fixed alphabet.
* `factor_process` evaluates the routed action at the actual payload coordinates.
-/

public section

namespace SpectralSoundness.Access

open Compute Input Schedule Physical Generator Reduction Packets Walk

variable {k Δ j : ℕ} {I : Type} {x : I → Bits}

-- Each step receives one binary port name. Even an absent port emits a full row of zeros.
private theorem mask_from_ports {N d : I → ℕ} {B : ℕ}
    (src : (i : I) → Fin B → Fin (N i)) (port : (i : I) → Fin (d i) → Fin (N i))
    (owners : ∀ b, Feasible x (fun i ↦ (src i b).val.bits))
    (ports : Feasible x (fun i ↦ series Nat.bits (List.ofFn fun u ↦ (port i u).val))) :
    Feasible x (fun i ↦ maskBits (fun u b ↦ decide (src i b = port i u))) := by
  let names := fun i ↦ List.ofFn fun u ↦ (port i u).val
  let row := fun i n ↦ List.ofFn fun b ↦ decide ((src i b).val = n)
  have scan : Feasible x (fun i ↦ words ((names i).map (row i))) := by
    refine ports.map_list (out := id) (f := row) ?_
    let J := (i : I) × {n // n ∈ names i}
    have arg := Feasible.id (fun v : J ↦ pack (x v.1) v.2.val.bits)
    let hit := fun (v : J) b ↦ decide ((src v.1 b).val = v.2.val)
    refine (Feasible.unroll (List.finRange B) (fun v b ↦ [hit v b]) ?_).congr ?_
    · intro b _
      exact (arg.fst.trans ((owners b).reindex Sigma.fst)).bits_eq arg.snd
    · intro v
      exact (List.flatMap_pure_eq_map (hit v) _).trans List.ofFn_eq_map.symm
  refine scan.congr fun i ↦ ?_
  simp only [names, List.map_ofFn, Function.comp_def, row, Fin.val_inj, maskBits]

-- The counter can be unbounded, but it does not enter the finite decision key.
private theorem mask_seed_table {B : ℕ} {d : I → ℕ} {F : Type} [Finite F]
    {y : I → Bits} (m : (i : I) → Mask (d i) B) (seed : I → F) {e : F → Bits}
    (masks : Feasible x (fun i ↦ maskBits (m i))) (seeds : Feasible x (fun i ↦ e (seed i)))
    (inj : Function.Injective e) (k : ℕ) (bound : ∀ i, d i ≤ k)
    (agree : ∀ i t, maskBits (m i) = maskBits (m t) → seed i = seed t → y i = y t) :
    Feasible x y := by
  let key := fun i ↦ (maskBits (m i), e (seed i))
  refine Feasible.of_finite_image (key := key) (masks.pair seeds) pack_injective ?_ ?_
  · let encode := fun z : (a : Fin (k + 1)) × Mask a.val B ↦ maskBits z.2
    refine ((Set.finite_range encode).prod (Set.finite_range e)).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨⟨⟨d i, Nat.lt_succ_of_le (bound i)⟩, m i⟩, rfl⟩, Set.mem_range_self _⟩
  · intro i t h
    exact agree i t (congrArg Prod.fst h) (inj (congrArg Prod.snd h))

-- Both seed digits retain their order, including when their values coincide.
private theorem seed_injective (k Δ j : ℕ) : Function.Injective (seedBits k Δ j) := by
  have digit := tally_injective.comp (Fin.val_injective.comp (Schedule.index k Δ j).injective)
  exact pack_injective.comp (digit.prodMap digit)

-- The route used by the syntax generator is the one inspected by the decision table.
private theorem choice_entry {N G B g m : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (p : Plan N G B g F (Fin m)) (hG : 2 ≤ G) (w : Fin N) (c : Fin g)
    (l : Labels G B F) (q : p.ColorRow w c × F × F)
    (f : RowAddress (fun r ↦ (p.row r).arity) → RatPair) (u v : Fin (innerSize G B)) :
    (choice p hG w c q.1 q.2 l (payloadBasis p.index u) (payloadBasis p.index v)).atRow q.1.val ∧
    ((choice p hG w c q.1 q.2 l (payloadBasis p.index u) (payloadBasis p.index v)).value f).word =
      atCell (p.actionRun w c hG (labelsAt p w l) q).value.template f
        (p.colorPayloadBasis w u) (p.colorPayloadBasis w v) := by
  refine ⟨choice_at p hG w c q.1 q.2 l _ _, ?_⟩
  dsimp only [choice, atCell, Plan.actionRun]
  rw [Plan.scanAction_eq, payload_coordinates, payload_coordinates, inspect_value]

-- Only the payload words and label array are fixed. The position and seed come from the tape.
open Classical in
private theorem decision_bits (hj : 0 < j) {s : I → Served k Δ j}
    {w : (i : I) → Vertex (s i)} {c : I → Fin (Δ + 1)}
    (l : Sector k Δ j) (q : (i : I) → Factor (s i) (w i) (c i))
    (tape : Feasible x (fun i ↦ (s i).tape)) (site : Feasible x (fun i ↦ tally (w i).val))
    (input : Feasible x (fun i ↦ factorBits (q i)))
    (legal : ∀ i, admissible (s i) (w i) l = true)
    (u v : Payload (2 ^ j) (fieldSize k Δ j) (Symbol k Δ j)) :
    Feasible x (fun i ↦ (choice (sitePlan (s i)) (gain_ge_two hj) (w i) (c i)
      (q i).1 (q i).2 l u v).bits) := by
  let a := fun i ↦ (s i).selection.active
  let r := fun i ↦ (q i).1.val
  have active := (request_fields (s := s) tape).1
  unfold factorBits at input
  have ports := port_bits j (a := a) (r := r) active input.fst
  have masks := mask_from_ports (fun i ↦ owner (sitePlan (s i)) (w i))
    (fun i ↦ ((sitePlan (s i)).row (r i)).ports)
    (owner_bits j (a := a) (w := w) active site) ports
  have bound (i : I) : ((sitePlan (s i)).row (r i)).arity ≤ k :=
    Nat.le_of_lt_succ ((a i).canonical.arity ((a i).rows.get (r i))).isLt
  unfold admissible at legal
  have good (i : I) : (sitePlan (s i)).Legal (w i) (labelsAt (sitePlan (s i)) (w i) l) :=
    of_decide_eq_true (legal i)
  refine mask_seed_table (fun i ↦ rowMask (sitePlan (s i)) (w i) (r i))
    (fun i ↦ (q i).2) masks input.snd (seed_injective k Δ j) k bound ?_
  intro i t hm hs
  rw [hs]
  exact choice_congr (sitePlan (s i)) (sitePlan (s t)) (gain_ge_two hj)
    (w i) (w t) (c i) (c t) (q i).1 (q t).1 (q t).2 l u v (good i) (good t) rfl rfl hm

-- Keep the physical address invariant together with the value through the response lookup.
private theorem read_decision {s : I → Served k Δ j} (refl : Bool)
    (r : (i : I) → Index (s i)) (d : (i : I) → Decision (Location (s i).selection.active))
    (tape : Feasible x (fun i ↦ (s i).tape)) (pos : Feasible x (fun i ↦ tally (r i).val))
    (code : Feasible x (fun i ↦ (d i).bits)) {y : I → Bits}
    (spec : ∀ i, (d i).atRow (r i) ∧ ((d i).value (datum (s i) refl)).word = y i) :
    Feasible x y := by
  have read := decide_word_of_fetch (s := s) refl
    (fun {_ _ t} ↦ datum_word (s := t) refl) r d tape pos code (fun i ↦ (spec i).1)
  exact read.congr fun i ↦ (spec i).2

/-- Compute one factor at either guard. A read uses the retained occurrence counter and
the two selected basis words to retrieve its actual answer from the supplied batch. -/
theorem factor_process (k Δ : ℕ) {j : ℕ} (hj : 0 < j) : FactorProcess k Δ j hj := by
  classical
  intro I x s w c refl l q tape site input legal u v
  let axis := payloadBasis (G := 2 ^ j) (Schedule.index k Δ j)
  let d (i : I) : Decision (Location (s i).selection.active) :=
    choice (sitePlan (s i)) (gain_ge_two hj) (w i) (c i)
      (q i).1 (q i).2 l (axis u) (axis v)
  have code : Feasible x (fun i ↦ (d i).bits) :=
    decision_bits hj (s := s) (w := w) (c := c) l q tape site input legal (axis u) (axis v)
  have spec (i : I) := choice_entry (sitePlan (s i)) (gain_ge_two hj)
    (w i) (c i) l (q i) (datum (s i) refl) u v
  unfold factorBits at input
  exact read_decision (s := s) refl (fun i ↦ (q i).1.val) d tape input.fst code spec

end SpectralSoundness.Access

end
