/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Interpret
public import SpectralSoundness.Generator.PriceTable
import Mathlib.Data.List.OfFn
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Computing the weights of the interpreted checks

The scalar latch takes priority over the active scan. Both scalar exits have price one.
In the remaining case we run the integer price table on the same canonical occurrence
list as the interpreter. Repeating each check preserves its position and price.

* `generatedWeights` computes a list of rationals without evaluating any projector.
* `generatedWeights_cast` identifies that list in order with the actual output prices.
* `generated_weight` reads the exact rational at a specified output index.
-/

public section

namespace SpectralSoundness.Generator

open Input

variable {Γ : LocalLiteralLanguage} {k Δ n j : ℕ} (H : InputHamiltonianSpec Γ k Δ n) (hj : 0 < j)

/-- Compute prices from the scalar flags or divide each stored numerator by the
common denominator of the canonical packet table. No real comparison is needed. -/
@[expose] def generatedWeights (j : ℕ) : List ℚ :=
  if hasScalarOne H then [1]
  else if (nonemptyIndices H).length = 0 then [1]
  else
    let T := priceTable (canonicalInput H) j
    T.rows.map fun r ↦ (r.numerator : ℚ) / T.denominator

-- Project the weights before instantiating the large register sizes.
private theorem repeated_weights {N q g M t : ℕ} (A : ProjectorEnsemble N q 2 g M)
    (ht : 0 < t) :
    List.ofFn (repeatedOutput A ht).checks.weight = List.ofFn A.weight := rfl

-- The ensemble uses the sorted row index, not an arbitrary enumeration of rows.
private theorem package_weights (P : ∀ r : Check H j, Walk.RowProjector (plan H j).dimension r) :
    List.ofFn (package H j P).weight =
      List.ofFn fun i ↦ Walk.rowPrice (walkLaw H j) (Δ + 2)
        (Walk.rowIndex (walkLaw H j) (Δ + 2) i) := by
  let _ : NeZero (activeSide H ^ 2) := ⟨(walkSites_pos H).ne'⟩
  apply congrArg List.ofFn
  funext i
  unfold package
  rw [Walk.packetEnsemble_weight]

-- Project away the addresses only after matching the two enumerations in order.
private theorem packet_weights :
    ((priceTable H j).rows.map fun r ↦ (r.numerator : ℚ) / (priceTable H j).denominator).map
      (fun q : ℚ ↦ (q : ℝ)) = List.ofFn (packetOutput H hj).checks.weight := by
  rw [packetOutput, amplify, repeated_weights, package_weights]
  have h := congrArg (List.map Prod.snd) (priceTable_agrees H j)
  simp only [List.map_map, List.map_ofFn, Function.comp_def] at h
  simp only [List.map_map, Function.comp_def, Rat.cast_div, Rat.cast_natCast]
  exact h

/-- Rational computation gives the complete price list in check order, including
the scalar cases and every occurrence of a repeated local matrix. -/
theorem generatedWeights_cast :
    (generatedWeights H j).map (fun q : ℚ ↦ (q : ℝ)) =
      List.ofFn (generated H hj).checks.weight := by
  unfold generatedWeights generated
  by_cases hs : hasScalarOne H = true
  · rw [ite_eq_left hs, ite_eq_left hs, List.map_cons, Rat.cast_one]
    rfl
  rw [ite_eq_right hs, ite_eq_right hs]
  by_cases ha : (nonemptyIndices H).length = 0
  · rw [ite_eq_left ha, ite_eq_left ha, List.map_cons, Rat.cast_one]
    rfl
  rw [ite_eq_right ha, ite_eq_right ha]
  exact packet_weights (canonicalInput H) hj

/-- Every check has a price record, with no trailing padding records. -/
theorem generatedWeights_length :
    (generatedWeights H j).length = (generated H hj).count := by
  simpa only [List.length_map, List.length_ofFn] using
    congrArg List.length (generatedWeights_cast H hj)

/-- At each valid index the generated rational equals the weight of the very same
check, not just some member of an unordered price multiset. -/
theorem generated_weight (i : Fin (generated H hj).count) :
    (generated H hj).checks.weight i =
      ((generatedWeights H j)[i.val]'(by rw [generatedWeights_length H hj]; exact i.isLt) : ℝ) := by
  have hi : i.val < (generatedWeights H j).length := by
    rw [generatedWeights_length H hj]
    exact i.isLt
  have h := congrArg (fun l : List ℝ ↦ l[i.val]?) (generatedWeights_cast H hj)
  rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn] at h
  exact (Option.some.inj h).symm

end SpectralSoundness.Generator

end
