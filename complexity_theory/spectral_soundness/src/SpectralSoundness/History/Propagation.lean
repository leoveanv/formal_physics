/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.History.Sum
public import SpectralSoundness.History.PropagationClock
public import SpectralSoundness.History.PropagationResidual

/-!
# Exact propagation cost on the physical register

The printed placement uses the ordered gate ports followed by the real clock window.
Consequently the spectator blocks of the embedded projector have precisely the two
work slices paired by the guarded edge. The equality holds on an arbitrary vector,
retaining coherence within each pair and including all illegal clock words.

* `edge_cost` identifies the expectation of one actual propagation occurrence with
  the corresponding contribution to the raw history form, including its factor one half.
-/

public section

namespace SpectralSoundness.History.Timeline

open Matrix Propagation

variable {D T L : ℕ} (C : Timeline D T L) (v : Work (D + T) → ℂ)

-- Splitting a physical address list preserves the order on each of its two parts.
private theorem append_list {a b : ℕ} (f : Fin a → ℕ) (g : Fin b → ℕ) :
    List.ofFn (Fin.append f g) = List.ofFn f ++ List.ofFn g := by
  have split : List.ofFn (Fin.append f g) =
      (List.ofFn fun j ↦ Fin.append f g (Fin.castAdd b j)) ++
        (List.ofFn fun j ↦ Fin.append f g (Fin.natAdd a j)) := List.ofFn_add
  simpa only [Fin.append_left, Fin.append_right] using split

-- Recover both pointwise placement equations from the entire ordered printout.
private theorem edge_placement (i : Fin T) :
    (fun j : Fin ((C.gates i).gate.arity + span (hasLeft i) (hasRight i)) ↦
      (C.placement (.inr (.inl i)) j).val) =
        Fin.append (fun j ↦ ((C.gates i).ports j).val) (fun j ↦ D + (sites i j).val) := by
  apply List.ofFn_injective
  refine (C.placement_list (.inr (.inl i))).trans ?_
  rw [ports, append_list, sites_list]
  rfl

/-- The placed propagation projector charges each enabled pair once, from its zero endpoint.
Neither unary support nor a product of work and clock amplitudes is assumed. -/
theorem edge_cost (i : Fin T) :
    C.expectation v (.inr (.inl i)) =
      (∑ z, edge C.dynamics (slices (D := D) (T := T) v) i z) / 2 := by
  rw [edge_blocks]
  refine embedded_form (C.gates i).ports (C.gates i).gate.matrix
    (hasLeft i) (hasRight i) (sites i) v (C.placement (.inr (.inl i))) ?_ ?_
  · intro j
    apply Fin.ext
    exact (congrFun (C.edge_placement i) (Fin.castAdd _ j)).trans (Fin.append_left ..)
  · intro j
    apply Fin.ext
    exact (congrFun (C.edge_placement i) (Fin.natAdd _ j)).trans (Fin.append_right ..)

end SpectralSoundness.History.Timeline

end
