/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Routing

/-!
# Length and incidence of fresh routing

The history construction needs the length of the physical gate list and a bound on how
many of its positions touch any given work wire. We count positions by filtering the
actual list, so even identical physical gates contribute separately.

* `exists_routed` allocates exactly the targets charged to the original operand occurrences.
* `route_length` counts one physical step per event, including operations on no ports.
* `route_uses` works backwards along the trace. A live location has at most two uses left:
  an original operation and its outgoing swap. Between those two, it has only one left.
  A reserved target can also receive an incoming swap, but a retired location has no uses.
  The permutation identifies these locations even in the middle of a sequence of moves.
-/

public section

namespace SpectralSoundness.Verifier.Routing

open History Matrix Compute
open scoped Matrix

variable {d n : ℕ}

/-- Only moves spend targets, so the exact capacity is the original operand count. -/
theorem cost_events (gs : List (Step d)) :
    ((gs.flatMap events).map Event.cost).sum = operands gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
    simp only [events, List.map_cons, Event.cost, List.sum_cons, Nat.zero_add, List.map_ofFn,
      Function.comp_def, List.ofFn_const, List.sum_replicate_nat, Nat.mul_one, operands]

/-- Every original gate contributes one operation and one move per port. -/
theorem length_events (gs : List (Step d)) :
    (gs.flatMap events).length = gs.length + operands gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp only [events, List.length_cons, List.length_ofFn, operands, List.map_cons, List.sum_cons]
    omega

variable {r q t : Routing d n} {es fs : List (Event d)} {gs hs : List (Step (d + n))}

/-- Concatenation preserves the intermediate routing configuration at the cut. -/
theorem Trace.append (h : Trace r es gs q) (k : Trace q fs hs t) :
    Trace r (es ++ fs) (gs ++ hs) t := by
  induction h with
  | nil => exact k
  | cons a _ ih => exact .cons a (ih k)

/-- A routing move is a single emission, not a gate expanded into more moves. -/
theorem Trace.length_eq (h : Trace r es gs t) : gs.length = es.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

/-- The used counter increases by exactly the total cost of the event list. -/
theorem Trace.used_eq (h : Trace r es gs t) :
    t.used = r.used + (es.map Event.cost).sum := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    rw [ih, List.map_cons, List.sum_cons, ← Nat.add_assoc]
    cases a <;> rfl

/-- Any event list fitting the remaining target queue has an actual trace. -/
theorem exists_trace (r : Routing d n) (es : List (Event d))
    (fits : r.used + (es.map Event.cost).sum ≤ n) :
    ∃ gs t, Trace r es gs t := by
  induction es generalizing r with
  | nil => exact ⟨[], r, .nil r⟩
  | cons e es ih =>
    rw [List.map_cons, List.sum_cons, ← Nat.add_assoc] at fits
    cases e with
    | apply g =>
      obtain ⟨gs, t, h⟩ := ih r fits
      exact ⟨_, t, .cons (.apply r g) h⟩
    | move w =>
      change r.used + 1 + _ ≤ n at fits
      let i : Fin n := ⟨r.used, by omega⟩
      obtain ⟨gs, t, h⟩ := ih (r.advance w i) fits
      exact ⟨_, t, .cons (.move r w i rfl) h⟩

-- The two coordinate blocks are disjoint before any permutation.
private theorem separate (w : Fin d) (i : Fin n) : Fin.castAdd n w ≠ Fin.natAdd d i := by
  simp only [Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  omega

/-- The original zero tests and all initial target tests name distinct locations. -/
theorem routed_zeros_nodup (P : Plan d) (n : ℕ) :
    (P.zeros.map (Fin.castAdd n) ++ (List.finRange n).map (Fin.natAdd d)).Nodup := by
  refine List.nodup_append'.mpr ⟨P.distinct.map (Fin.castAdd_injective _ _),
    (List.nodup_finRange n).map (Fin.natAdd_injective _ _), ?_⟩
  intro x hx hy
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hy
  exact separate w i hi.symm

/-- Route all original operations, initialize the reserved targets and follow the output. -/
theorem exists_routed (P : Plan d) : ∃ Q, Routed P Q := by
  let n := operands P.steps
  obtain ⟨gs, t, h⟩ := exists_trace (start d n) (P.steps.flatMap events)
    (by rw [cost_events]; exact (Nat.zero_add n).le)
  exact ⟨⟨gs, _, routed_zeros_nodup P n, t.live P.output⟩, t, h, rfl, rfl⟩

/-- The routed clock pays for the source program and exactly its operand count in swaps. -/
theorem route_length {P : Plan d} {Q : Plan (d + operands P.steps)} (h : Routed P Q) :
    Q.steps.length = P.steps.length + operands P.steps := by
  obtain ⟨_, trace, _, _⟩ := h
  exact trace.length_eq.trans (length_events P.steps)

-- Count positions in a trace fragment without requiring a plan for the fragment.
private def incidence (gs : List (Step d)) (x : Fin d) : ℕ :=
  (gs.filter fun g ↦ x.val ∈ Timeline.workPorts g).length

private theorem incidence_cons (g : Step d) (gs : List (Step d)) (x : Fin d) :
    incidence (g :: gs) x ≤ incidence gs x + 1 := by
  unfold incidence
  rw [List.filter_cons]
  split
  · exact le_rfl
  · exact Nat.le_succ _

private theorem incidence_skip {g : Step d} (gs : List (Step d)) (x : Fin d)
    (miss : ∀ j, g.ports j ≠ x) : incidence (g :: gs) x = incidence gs x := by
  have hx : x.val ∉ Timeline.workPorts g := by
    intro h
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp h
    exact miss j (Fin.ext hj)
  simp only [incidence, List.filter_cons, decide_eq_true_eq, ite_eq_right hx]

-- Remaining uses are measured in the current virtual coordinates. Pending wires have
-- already been acted upon and their next use is the move that retires their location.
private structure Remaining (r : Routing d n) (pending : List (Fin d))
    (gs : List (Step (d + n))) : Prop where
  live : ∀ w, incidence gs (r.live w) ≤ if w ∈ pending then 1 else 2
  spare : ∀ i : Fin n, incidence gs (r.perm (Fin.natAdd d i)) ≤
    if r.used ≤ i.val then 3 else 0

-- Prepending the original operation spends one use precisely on its live ports.
private theorem Remaining.apply (g : Step d) (h : Remaining r (List.ofFn g.ports) gs) :
    Remaining r [] (g.place r.live :: gs) := by
  constructor
  · intro w
    have hw := h.live w
    rw [ite_eq_right (List.not_mem_nil (a := w))]
    by_cases hw' : w ∈ List.ofFn g.ports
    · rw [ite_eq_left hw'] at hw
      exact (incidence_cons _ _ _).trans (Nat.succ_le_succ hw)
    · rw [ite_eq_right hw'] at hw
      rw [incidence_skip]
      · exact hw
      · exact fun j he ↦ hw' (List.mem_ofFn.mpr ⟨j, r.live.injective he⟩)
  · intro i
    rw [incidence_skip]
    · exact h.spare i
    · exact fun j he ↦ separate (g.ports j) i (r.perm.injective he)

-- Locations outside the two swapped coordinates keep both their address and their count.
private theorem exchange_skip (r : Routing d n) (w : Fin d) (i : Fin n)
    (gs : List (Step (d + n))) (x : Fin (d + n))
    (hw : x ≠ Fin.castAdd n w) (hi : x ≠ Fin.natAdd d i) :
    incidence (r.exchange w i :: gs) (r.perm x) =
      incidence gs ((r.advance w i).perm x) := by
  rw [advance, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hw hi, incidence_skip]
  intro j hj
  change Fin 2 at j
  have he : (if j = 0 then Fin.castAdd n w else Fin.natAdd d i) = x := r.perm.injective hj
  split at he
  · exact hw he.symm
  · exact hi he.symm

-- At a move the old live location becomes a retired spare; the target becomes live.
private theorem Remaining.move {w : Fin d} {i : Fin n} {ws : List (Fin d)}
    (hi : i.val = r.used) (h : Remaining (r.advance w i) ws gs) :
    Remaining r (w :: ws) (r.exchange w i :: gs) := by
  constructor
  · intro v
    by_cases hv : v = w
    · subst v
      have retired := h.spare i
      simp only [advance, Equiv.trans_apply, Equiv.swap_apply_right, hi,
        Nat.not_succ_le_self, ↓reduceIte] at retired
      rw [ite_eq_left List.mem_cons_self]
      exact (incidence_cons _ _ _).trans (Nat.succ_le_succ retired)
    · rw [show r.live v = r.perm (Fin.castAdd n v) from rfl,
        exchange_skip _ _ _ _ _ (mt Fin.castAdd_inj.mp hv) (separate v i)]
      simp only [List.mem_cons, hv, false_or]
      exact h.live v
  · intro j
    by_cases hj : j = i
    · subst j
      have incoming := h.live w
      change incidence gs ((r.advance w i).perm (Fin.castAdd n w)) ≤ _ at incoming
      rw [advance, Equiv.trans_apply, Equiv.swap_apply_left] at incoming
      rw [ite_eq_left hi.ge]
      apply (incidence_cons _ _ _).trans
      split at incoming <;> omega
    · rw [exchange_skip _ _ _ _ _ (separate w j).symm (mt (Fin.natAdd_inj d).mp hj)]
      have hj' : r.used ≤ j.val ↔ (r.advance w i).used ≤ j.val := by
        change r.used ≤ j.val ↔ r.used + 1 ≤ j.val
        omega
      simpa only [hj'] using h.spare j

-- Each original operation starts a block; the move induction tracks its shrinking port list.
private theorem remaining_events (program : List (Step d))
    (h : Trace r (program.flatMap events) gs t) : Remaining r [] gs := by
  induction program generalizing r gs with
  | nil =>
    cases h
    constructor
    · exact fun _ ↦ Nat.zero_le _
    · exact fun _ ↦ Nat.zero_le _
  | cons g program ih =>
    rw [List.flatMap_cons, events, List.cons_append] at h
    cases h with
    | cons a rest =>
      cases a
      apply Remaining.apply
      rw [← show (List.ofFn g.ports).map Event.move =
          List.ofFn (fun j ↦ Event.move (g.ports j)) from List.map_ofFn] at rest
      generalize List.ofFn g.ports = ws at rest ⊢
      rename_i out
      induction ws generalizing r out with
      | nil => exact ih rest
      | cons w ws ih' =>
        rw [List.map_cons, List.cons_append] at rest
        cases rest with
        | cons m tail =>
          cases m with
          | move _ _ hi => exact Remaining.move hi (ih' tail)

/-- Every physical location can participate in at most one incoming move, one original
operation and one outgoing move. This counts occurrences in the emitted list. -/
theorem route_uses {P : Plan d} {Q : Plan (d + operands P.steps)} (h : Routed P Q)
    (i : Fin (d + operands P.steps)) : Q.uses i ≤ 3 := by
  obtain ⟨_, trace, _, _⟩ := h
  have bound := remaining_events P.steps trace
  induction i using Fin.addCases with
  | left w =>
    have hw := bound.live w
    rw [ite_eq_right (List.not_mem_nil (a := w))] at hw
    exact hw.trans (by decide)
  | right j =>
    have hj := bound.spare j
    simp only [start, Nat.zero_le, ↓reduceIte] at hj
    exact hj

end SpectralSoundness.Verifier.Routing

end
