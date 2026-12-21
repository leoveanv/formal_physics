/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Routing
import SpectralSoundness.Hamiltonian.EnergyBounds

/-!
# Exact amplitudes under fresh routing

Track the permutation of the whole enlarged register, including retired and reserved wires.
No factorization or initialization of the input is needed for the routed verifier to agree
with the logical verifier up to its final permutation.

* `place_apply` reindexes the entire input sum, preserving the ordered gate ports.
* `exchange_apply` identifies the unique input word for each output row of a routing SWAP.
* `trace_apply` erases moves from an event trace while retaining all original gates.
-/

public section

namespace SpectralSoundness.Verifier.Routing

open History Matrix Compute
open scoped Matrix

variable {d n : ℕ}

-- Reindexing by the whole permutation preserves agreement on complementary wires
-- and reads the active tuple in exactly the original port order.
private theorem permuted_entry (p : Equiv.Perm (Fin d)) (g : Step d) (x v : Work d) :
    (g.place p.toEmbedding).matrix x v = g.matrix (x ∘ p) (v ∘ p) := by
  have h : (∀ j, j ∉ Set.range g.ports → (x ∘ p) j = (v ∘ p) j) ↔
      (∀ j, j ∉ Set.range (g.ports.trans p.toEmbedding) → x j = v j) := by
    apply p.forall_congr
    intro j
    simp only [Set.mem_range, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      p.apply_eq_iff_eq, Function.comp_apply]
  simp only [Step.place, Step.matrix, Hamiltonian.embedOperator_entry, h]
  split_ifs <;> rfl

private theorem permuted_apply (p : Equiv.Perm (Fin d)) (g : Step d) (y : Work d → ℂ) :
    (g.place p.toEmbedding).matrix *ᵥ relocate p y = relocate p (g.matrix *ᵥ y) := by
  funext x
  simp only [relocate, mulVec, dotProduct]
  -- Physical words are sent back to logical order by precomposition with p.
  refine Fintype.sum_equiv (p.symm.arrowCongr (Equiv.refl (Fin 2))) _ _ fun v ↦ ?_
  rw [permuted_entry]
  rfl

/-- Acting at the live locations has the same effect as acting before relocation.
In the logical coordinates this leaves the entire spare register untouched. -/
theorem place_apply (r : Routing d n) (g : Step d) (y : Work (d + n) → ℂ) :
    (g.place r.live).matrix *ᵥ relocate r.perm y =
      relocate r.perm ((g.place (Fin.castAddEmb n)).matrix *ᵥ y) :=
  permuted_apply r.perm (g.place (Fin.castAddEmb n)) y

-- Away from the two ordered ports the word must agree with the output.
-- On those ports the local SWAP fixes its two input values in reverse order.
private theorem swap_match (f : Fin 2 ↪ Fin d) (x v : Work d) :
    ((∀ j, j ∉ Set.range f → x j = v j) ∧ x ∘ f = Gate.swapAction (v ∘ f)) ↔
      v = x ∘ Equiv.swap (f 0) (f 1) := by
  have off (j : Fin d) (hj : j ∉ Set.range f) : Equiv.swap (f 0) (f 1) j = j :=
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hj ⟨0, h.symm⟩) (fun h ↦ hj ⟨1, h.symm⟩)
  rw [funext_iff, Fin.forall_fin_two]
  change ((∀ j, j ∉ Set.range f → x j = v j) ∧ x (f 0) = v (f 1) ∧ x (f 1) = v (f 0)) ↔ _
  constructor
  · rintro ⟨h, h₀, h₁⟩
    funext j
    by_cases hj : j ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hj
      revert k
      rw [Fin.forall_fin_two]
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact ⟨h₁.symm, h₀.symm⟩
    · rw [Function.comp_apply, off j hj, h j hj]
  · rintro rfl
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rw [Function.comp_apply, off j hj]
    · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, and_self]

private theorem swap_entry (f : Fin 2 ↪ Fin d) (x v : Work d) :
    embedOperator f (Gate.classicalGate Gate.swapAction) x v =
      if v = x ∘ Equiv.swap (f 0) (f 1) then 1 else 0 := by
  simp only [Hamiltonian.embedOperator_entry, Gate.classicalGate, Matrix.of_apply, ← ite_and,
    swap_match]

private theorem swap_apply (f : Fin 2 ↪ Fin d) (y : Work d → ℂ) :
    embedOperator f (Gate.classicalGate Gate.swapAction) *ᵥ y =
      relocate (Equiv.swap (f 0) (f 1)) y := by
  funext x
  simp only [mulVec, dotProduct, swap_entry, ite_mul, one_mul, zero_mul,
    Fintype.sum_ite_eq', relocate]

/-- A routing SWAP changes the layout alone, even for an entangled target. -/
theorem exchange_apply (r : Routing d n) (w : Fin d) (i : Fin n)
    (y : Work (d + n) → ℂ) :
    (r.exchange w i).matrix *ᵥ relocate r.perm y = relocate (r.advance w i).perm y := by
  let g : Step (d + n) := ⟨.swap, swapPorts w i⟩
  refine (permuted_apply r.perm g y).trans ?_
  exact congrArg (relocate r.perm) (swap_apply (swapPorts w i) y)

-- Only the added moves disappear. In particular an original SWAP is still a gate.
private def logicalStep : Event d → Option (Step d)
  | .apply g => some g
  | .move _ => none

private theorem logical_events (g : Step d) : (events g).filterMap logicalStep = [g] := by
  rw [events, List.filterMap_cons_some (rfl : logicalStep (.apply g) = some g)]
  congr 1
  apply List.filterMap_eq_nil_iff.mpr
  intro e he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
  rfl

private theorem logical_program (gs : List (Step d)) :
    (gs.flatMap events).filterMap logicalStep = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons, List.filterMap_append, logical_events, ih]
    rfl

-- The induction hypothesis covers arbitrary event suffixes, even inside a block of moves.
private theorem trace_events {r t : Routing d n} {ev : List (Event d)} {es : List (Step (d + n))}
    (h : Trace r ev es t) (y : Work (d + n) → ℂ) :
    execute es (relocate r.perm y) =
      relocate t.perm
        (execute ((ev.filterMap logicalStep).map (Step.place (Fin.castAddEmb n))) y) := by
  induction h generalizing y with
  | nil => rfl
  | cons head _ ih =>
    cases head with
    | apply =>
      rw [execute, List.foldl_cons, place_apply]
      exact ih _
    | move =>
      rw [execute, List.foldl_cons, exchange_apply]
      exact ih y

/-- Executing the routed gate list changes the logical result only by the final layout. -/
theorem trace_apply {r t : Routing d n} {gs : List (Step d)} {es : List (Step (d + n))}
    (h : Trace r (gs.flatMap events) es t) (y : Work (d + n) → ℂ) :
    execute es (relocate r.perm y) =
      relocate t.perm (execute (gs.map (Step.place (Fin.castAddEmb n))) y) := by
  rw [trace_events h, logical_program]

end SpectralSoundness.Verifier.Routing

end
