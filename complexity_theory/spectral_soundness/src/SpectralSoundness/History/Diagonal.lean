/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.History.Sum

/-!
# Diagonal checks on the full clock basis

A local rejection pattern remains diagonal after placement: the identity on the other
wires forces the two assignments to agree there too. Splitting each full assignment
into a work word and a clock word then gives the diagonal parts of the history form.
No restriction to unary words is made, so a word can trigger multiple tests.

* `format_sum` charges the entire slice once per adjacent zero-one pair.
* `init_cost` charges the wrong work bit at its designated cut, omitting the left
  clock port at time zero.
* `output_cost` charges output zero at the last cut, whose right bit is virtual.
-/

public section

namespace SpectralSoundness.History.Timeline

open Clock Matrix Hamiltonian Finset

variable {D T L : ℕ} (C : Timeline D T L) (v : Work (D + T) → ℂ)

-- Agreement on the ports and their complement leaves no off-diagonal entries.
private theorem embedded_reject {n a : ℕ} (p : Fin a ↪ Fin n) (u : Work a) :
    embedOperator p (rejectWord u) =
      diagonal (fun x : Work n ↦ if x ∘ p = u then 1 else 0) := by
  ext x y
  rw [embedOperator_entry, rejectWord, diagonal_apply, diagonal_apply]
  by_cases h : x = y
  · subst y
    simp
  rw [ite_eq_right h]
  split
  · rename_i outside
    refine ite_eq_right fun inside ↦ h ?_
    funext j
    by_cases hj : j ∈ Set.range p
    · obtain ⟨k, rfl⟩ := hj
      exact congrFun inside k
    · exact outside j hj
  · rfl

-- Compare the ordered ports with the physical placement before splitting the basis.
private theorem placed_cost (i : Occurrence T L) (a : Label) (ha : C.label i = a)
    (u : Work a.arity) (h : a.matrix = rejectWord u)
    (p : Fin a.arity → Fin (D + T)) (hp : C.ports i = List.ofFn fun k ↦ (p k).val) :
    C.expectation v i =
      ∑ z : Work T, ∑ w : Work D,
        if Fin.append w z ∘ p = u then ‖slices (D := D) (T := T) v z w‖ ^ 2 else 0 := by
  subst a
  have eq : ⇑(C.placement i) = p := by
    funext k
    apply Fin.ext
    rw [placement_at]
    simp only [hp, List.getElem_ofFn]
  rw [expectation, term, h, embedded_reject, eq, dotProduct, Complex.re_sum,
    ← (Fin.appendEquiv D T).sum_comp, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun z _ ↦ sum_congr rfl fun w _ ↦ ?_
  rw [Pi.star_apply, mulVec_diagonal]
  change (star (v (Fin.append w z)) *
    ((if Fin.append w z ∘ p = u then 1 else 0) * v (Fin.append w z))).re = _
  split
  · rw [one_mul, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rfl
  · rw [zero_mul, mul_zero, Complex.zero_re]

private theorem pair_iff {n : ℕ} (x : Work n) (i j : Fin n) (b c : Fin 2) :
    x ∘ ![i, j] = ![b, c] ↔ x i = b ∧ x j = c := by
  rw [funext_iff, Fin.forall_fin_two]
  rfl

private theorem triple_iff {n : ℕ} (x : Work n) (i j k : Fin n) (b c d : Fin 2) :
    x ∘ ![i, j, k] = ![b, c, d] ↔ x i = b ∧ x j = c ∧ x k = d := by
  rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  rfl

-- The format pattern does not constrain any work bit.
private theorem format_cost (j : Fin (T - 1)) :
    C.expectation v (.inl j) =
      ∑ z : Work T, if z ⟨j.val, by omega⟩ = 0 ∧ Clock.read z (j.val + 1) = 1 then
        weight (slices (D := D) (T := T) v z) else 0 := by
  rw [placed_cost C v (.inl j) .format rfl ![0, 1] rfl
    ![Fin.natAdd D ⟨j.val, by omega⟩, Fin.natAdd D ⟨j.val + 1, by omega⟩] rfl]
  refine sum_congr rfl fun z _ ↦ ?_
  simp only [Label.arity, pair_iff, Fin.append_right, Clock.read,
    dite_eq_left (show j.val + 1 < T by omega), sum_ite_irrel, sum_const_zero, weight]

-- The final pair counted by the padded definition ends in zero, even for one clock bit.
private theorem format_count (z : Work T) (x : ℝ) :
    (∑ j : Fin (T - 1), if z ⟨j.val, by omega⟩ = 0 ∧ Clock.read z (j.val + 1) = 1 then
      x else 0) = (cost z : ℝ) * x := by
  cases T with
  | zero => simp [cost]
  | succ t =>
    rw [cost, ← sum_boole, sum_mul, Fin.sum_univ_castSucc]
    have last : Clock.read z (t + 1) = 0 := dite_eq_right (lt_irrefl _)
    simp only [Fin.val_last, last, zero_ne_one, and_false, ite_false, zero_mul,
      add_zero, ite_mul, one_mul]
    rfl

/-- The printed format rows count every violation with the full mass of its clock slice. -/
theorem format_sum :
    (∑ j : Fin (T - 1), C.expectation v (.inl j)) =
      ∑ z, (cost z : ℝ) * weight (slices (D := D) (T := T) v z) := by
  simp_rw [format_cost]
  rw [sum_comm]
  exact sum_congr rfl fun z _ ↦ format_count z _

-- The clock condition is constant throughout the work sum at a fixed clock word.
private theorem boundary_bit (x : Slices T D) (j : Fin (T + 1)) (q : Fin D)
    (b : Fin 2) (z : Work T) (P : Prop) [Decidable P] (h : cut z j ↔ P) :
    (∑ w, if w q = b ∧ P then ‖x z w‖ ^ 2 else 0) =
      boundary x j (fun y ↦ ∑ w, if w q = b then ‖y w‖ ^ 2 else 0) z := by
  by_cases hp : P
  · simp only [boundary, h, hp, and_true, ite_true]
  · simp only [boundary, h, hp, and_false, ite_false, sum_const_zero]

/-- Each initialization row tests a one on its own work wire at the assigned boundary. -/
theorem init_cost (i : Fin L) :
    C.expectation v (.inr (.inr (.inl i))) =
      ∑ z, boundary (slices (D := D) (T := T) v) (times T L C.fits i)
        (wrongBit (C.init i)) z := by
  have ht := lt_of_lt_of_le i.isLt C.fits
  by_cases hi : 0 < i.val
  · have hl : i.val - 1 < T := by omega
    rw [placed_cost C v (.inr (.inr (.inl i))) (.initializeAt true)
      (by simp only [label, decide_eq_true hi]) ![1, 1, 0] rfl
      ![Fin.castAdd T (C.init i), Fin.natAdd D ⟨i.val - 1, hl⟩, Fin.natAdd D ⟨i.val, ht⟩]
      (by simp only [ports, inputPorts, ite_eq_left hi]; rfl)]
    refine sum_congr rfl fun z _ ↦ ?_
    simp only [Label.arity, triple_iff, Fin.append_left, Fin.append_right]
    apply boundary_bit
    simp only [cut, times, Fin.castLEEmb_apply, Fin.val_castLE, hi.ne', false_or,
      Clock.read, dite_eq_left hl, dite_eq_left ht]
  -- At time zero the virtual one leaves just the work bit and clock bit zero.
  · rw [placed_cost C v (.inr (.inr (.inl i))) (.initializeAt false)
      (by simp only [label, decide_eq_false hi]) ![1, 0] rfl
      ![Fin.castAdd T (C.init i), Fin.natAdd D ⟨i.val, ht⟩]
      (by simp only [ports, inputPorts, ite_eq_right hi]; rfl)]
    refine sum_congr rfl fun z _ ↦ ?_
    simp only [Label.arity, pair_iff, Fin.append_left, Fin.append_right]
    apply boundary_bit
    have hz := Nat.eq_zero_of_not_pos hi
    simp only [cut, times, Fin.castLEEmb_apply, Fin.val_castLE, hz, true_or,
      true_and, Clock.read, dite_eq_left C.positive]

/-- The terminal row measures rejection wherever the last physical clock bit is one. -/
theorem output_cost :
    C.expectation v (.inr (.inr (.inr ()))) =
      ∑ z, boundary (slices (D := D) (T := T) v) (Fin.last T)
        (fun x ↦ weight (C.reject *ᵥ x)) z := by
  have ht : T - 1 < T := Nat.sub_lt C.positive Nat.one_pos
  rw [placed_cost C v (.inr (.inr (.inr ()))) .terminal rfl ![0, 1] rfl
    ![Fin.castAdd T C.output, Fin.natAdd D ⟨T - 1, ht⟩] rfl]
  refine sum_congr rfl fun z _ ↦ ?_
  simp only [Label.arity, pair_iff, Fin.append_left, Fin.append_right, reject,
    Verifier.weight_measure]
  apply boundary_bit
  simp only [cut, Fin.val_last, C.positive.ne', false_or, Clock.read, dite_eq_left ht,
    dite_eq_right (lt_irrefl T), and_true]

end SpectralSoundness.History.Timeline

end
