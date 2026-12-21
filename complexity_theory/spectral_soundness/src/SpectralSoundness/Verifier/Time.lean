/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.History.Sum

/-!
# Work coordinates at the ends of the padded timeline

The history bounds use an indexed gate schedule, while the verifier uses a list.
At each clock word the forward operator is the product of the preceding list prefix.
This comparison transfers the plan's promises to the history bounds without any
restriction on the work amplitudes.

* `final_eq` removes the idle prefix from the terminal product.
* `clean_iff` identifies the indexed initialization tests with list membership.
* `output_eq` identifies the terminal reject projection with the plan's zero outcome.
-/

public section

namespace SpectralSoundness.Verifier.Plan

open History Matrix
open scoped Matrix

variable {d : ℕ} (P : Plan d) (K : ℕ)

-- A successor appends one step to the prefix, so its matrix multiplies on the left.
private theorem forward_prefix {T L : ℕ} (C : Timeline d T L) (j : Fin (T + 1)) :
    (forward C.dynamics j).val = product ((List.ofFn C.gates).take j.val) := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have h : i.val < (List.ofFn C.gates).length := by
      simpa only [List.length_ofFn] using i.isLt
    rw [forward_succ, Fin.val_succ, List.take_succ_eq_append_getElem h, product_append,
      List.getElem_ofFn, product, product, Matrix.one_mul]
    exact congrArg ((C.gates i).matrix * ·) ih

-- The cutoff may add any number of zero-operand steps.
private theorem product_idles (n : ℕ) : product (List.replicate n (idle d)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, product, ih, Gate.idle_step (idle d) rfl, Matrix.one_mul]

/-- At the last clock word, padding leaves precisely the original chronological product. -/
theorem final_eq :
    (forward (P.timeline K).dynamics (Fin.last (P.time K))).val = product P.steps := by
  rw [forward_prefix]
  change product ((List.ofFn (P.padded K).get).take (P.padded K).length) = _
  rw [List.ofFn_get, List.take_length, padded, product_append, product_idles, Matrix.mul_one]

/-- The timeline checks exactly the wires required to be zero by the plan. -/
theorem clean_iff (y : Work d → ℂ) :
    P.clean y ↔ ∀ z, (∃ i, z ((P.timeline K).init i) = 1) → y z = 0 := by
  constructor
  · rintro h z ⟨i, hi⟩
    exact h z ⟨P.zeros.get i, List.get_mem _ _, hi⟩
  · rintro h z ⟨q, hq, hz⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
    exact h z ⟨i, hz⟩

/-- Terminal rejection is the unnormalized mass of outcome zero, even off clean inputs. -/
theorem output_eq (y : Work d → ℂ) :
    weight ((P.timeline K).reject *ᵥ (forward (P.timeline K).dynamics
      (Fin.last (P.time K))).val *ᵥ y) = P.outcome 0 y := by
  rw [final_eq, Timeline.reject, weight_measure, outcome, execute_eq_product]
  rfl

end SpectralSoundness.Verifier.Plan

end
