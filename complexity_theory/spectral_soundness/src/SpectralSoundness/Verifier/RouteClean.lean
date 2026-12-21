/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Routing
import SpectralSoundness.Verifier.Embedding
import SpectralSoundness.Verifier.Permutation
import SpectralSoundness.Hamiltonian.EnergyBounds

/-!
# Initialized inputs and output probabilities under fresh routing

The physical work space starts with a register of logical wires followed by one fresh
target per operand occurrence. Its initialization tests force every amplitude outside
the all-zero target slice to vanish. An arbitrary joint input on the logical wires
therefore extends uniquely to that slice, with no change of squared norm.

* The placed gate product preserves the slice and acts there by the logical product.
* The routing trace moves this result and the output wire by the same permutation.
* `clean_equiv` transports both outcome masses for a chosen input in either direction,
  so the completeness witness and the universal soundness estimate both survive routing.
-/

public section

namespace SpectralSoundness.Verifier.Routing

open History Matrix
open scoped Matrix

variable {d n : ℕ}

-- Only the original coordinates carry free amplitudes, even when there are no moves.
private def extend (n : ℕ) (y : Work d → ℂ) (u : Work (d + n)) : ℂ :=
  if u ∘ Fin.natAdd d = 0 then y (u ∘ Fin.castAdd n) else 0

private theorem extend_append (y : Work d → ℂ) (x : Work d) (s : Work n) :
    extend n y (Fin.append x s) = if s = 0 then y x else 0 := by
  simp only [extend, Function.comp_def, Fin.append_right, Fin.append_left]

-- Both a matrix row and a measured mass have zero contribution from absent amplitudes.
private theorem sum_extend {M : Type} [AddCommMonoid M] (n : ℕ) (y : Work d → ℂ)
    (f : Work (d + n) → ℂ → M) (hf : ∀ u, f u 0 = 0) :
    (∑ u, f u (extend n y u)) = ∑ x, f (Fin.append x 0) (y x) := by
  rw [← (Fin.appendEquiv d n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change (∑ s : Work n, f (Fin.append x s) (extend n y (Fin.append x s))) = _
  rw [Fintype.sum_eq_single 0]
  · rw [extend_append, ite_eq_left rfl]
  · intro s hs
    rw [extend_append, ite_eq_right hs, hf]

private theorem weight_extend (n : ℕ) (y : Work d → ℂ) :
    weight (extend n y) = weight y :=
  sum_extend n y (fun _ a ↦ ‖a‖ ^ 2) (by simp)

-- The complement of the prefix embedding is exactly the fresh suffix.
private theorem entry_zero (A : QuditOperator 2 (Fin d)) (u : Work (d + n)) (x : Work d) :
    embedOperator (Fin.castAddEmb n) A u (Fin.append x 0) =
      if u ∘ Fin.natAdd d = 0 then A (u ∘ Fin.castAdd n) x else 0 := by
  have off : (∀ j, j ∉ Set.range (Fin.castAddEmb n (n := d)) →
      u j = Fin.append x (0 : Work n) j) ↔ u ∘ Fin.natAdd d = 0 := by
    constructor
    · intro h
      funext i
      have hi : Fin.natAdd d i ∉ Set.range (Fin.castAddEmb n (n := d)) := by
        rintro ⟨j, hj⟩
        simp only [Fin.castAddEmb_apply, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at hj
        omega
      simpa only [Function.comp_apply, Fin.append_right] using h _ hi
    · intro h j hj
      cases j using Fin.addCases with
      | left i => exact (hj ⟨i, rfl⟩).elim
      | right i =>
        rw [Fin.append_right]
        exact congrFun h i
  simp only [Hamiltonian.embedOperator_entry, off, Function.comp_def, Fin.castAddEmb_apply,
    Fin.append_left]

-- The enlarged chronological product acts independently on each target word.
private theorem execute_extend (n : ℕ) (gs : List (Step d)) (y : Work d → ℂ) :
    execute (gs.map (Step.place (Fin.castAddEmb n))) (extend n y) =
      extend n (execute gs y) := by
  rw [execute_eq_product, product_place, execute_eq_product]
  funext u
  rw [mulVec, dotProduct, sum_extend n y
    (fun v a ↦ embedOperator (Fin.castAddEmb n) (product gs) u v * a) (fun _ ↦ mul_zero _)]
  simp only [entry_zero, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rfl

-- Reading the zero slice gives an inverse on every clean input, not just product inputs.
private theorem clean_range {P : Plan d} {Q : Plan (d + n)}
    (zeros : Q.zeros = P.zeros.map (Fin.castAdd n) ++ (List.finRange n).map (Fin.natAdd d))
    (z : Work (d + n) → ℂ) :
    Q.clean z ↔ ∃ y, P.clean y ∧ extend n y = z := by
  constructor
  · intro hz
    refine ⟨fun x ↦ z (Fin.append x 0), ?_, ?_⟩
    · rintro x ⟨i, hi, hx⟩
      apply hz
      refine ⟨Fin.castAdd n i, ?_, ?_⟩
      · rw [zeros]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
      · rw [Fin.append_left, hx]
    · funext u
      rw [extend]
      split
      · rename_i h
        rw [← h]
        exact congrArg z (Fin.append_castAdd_natAdd (m := d) (n := n) (f := u))
      · rename_i h
        obtain ⟨i, hi⟩ := Function.ne_iff.mp h
        symm
        apply hz
        refine ⟨Fin.natAdd d i, ?_, Fin.eq_one_of_ne_zero _ hi⟩
        rw [zeros]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  · rintro ⟨y, hy, rfl⟩ u ⟨j, hj, hu⟩
    rw [extend]
    split
    · rename_i h
      rw [zeros, List.mem_append, List.mem_map, List.mem_map] at hj
      rcases hj with ⟨i, hi, rfl⟩ | ⟨i, _, rfl⟩
      · exact hy _ ⟨i, hi, hu⟩
      · exact (zero_ne_one ((congrFun h i).symm.trans hu)).elim
    · rfl

-- The final permutation is used twice: to read the amplitudes and to locate the output.
private theorem outcome_extend {P : Plan d} {Q : Plan (d + n)} {r : Routing d n}
    (tr : Trace (start d n) (P.steps.flatMap events) Q.steps r)
    (out : Q.output = r.live P.output) (y : Work d → ℂ) (b : Fin 2) :
    Q.outcome b (extend n y) = P.outcome b y := by
  have run : execute Q.steps (extend n y) = relocate r.perm (extend n (execute P.steps y)) :=
    (trace_apply tr (extend n y)).trans (congrArg (relocate r.perm) (execute_extend n _ _))
  rw [Plan.outcome, out, run]
  calc
    _ = ∑ u, if u (Fin.castAdd n P.output) = b then ‖extend n (execute P.steps y) u‖ ^ 2
        else 0 :=
      Fintype.sum_equiv (r.perm.symm.arrowCongr (Equiv.refl (Fin 2))) _ _ fun _ ↦ rfl
    _ = P.outcome b y := by
      rw [sum_extend n (execute P.steps y)
        (fun u a ↦ if u (Fin.castAdd n P.output) = b then ‖a‖ ^ 2 else 0) (by simp)]
      simp only [Fin.append_left, Plan.outcome]

variable {P : Plan d} {Q : Plan (d + operands P.steps)}

/-- Fresh routing preserves the full pair of outcome masses and the input weight, both
when lifting a clean logical input and when restricting any clean physical input. -/
theorem clean_equiv (h : Routed P Q) :
    (∀ y, P.clean y → ∃ z, Q.clean z ∧ weight z = weight y ∧
      ∀ b, Q.outcome b z = P.outcome b y) ∧
    (∀ z, Q.clean z → ∃ y, P.clean y ∧ weight z = weight y ∧
      ∀ b, Q.outcome b z = P.outcome b y) := by
  obtain ⟨r, tr, zeros, out⟩ := h
  constructor
  · intro y hy
    exact ⟨extend _ y, (clean_range zeros _).mpr ⟨y, hy, rfl⟩,
      weight_extend _ y, outcome_extend tr out y⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := (clean_range zeros z).mp hz
    exact ⟨y, hy, weight_extend _ y, outcome_extend tr out y⟩

end SpectralSoundness.Verifier.Routing

end
