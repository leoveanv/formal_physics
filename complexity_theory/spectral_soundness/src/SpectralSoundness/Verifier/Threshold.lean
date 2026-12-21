/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Boolean

/-!
# Strict majority from chronological threshold updates

The repeated verifier needs a basis test on its actual output wire. After the first
column of NOTs, row zero already tests every threshold on the empty prefix. Each
completed row tests the number of ones in one more copy prefix. Within a row,
the two preceding thresholds remain readable and the next target is still zero.

* The board invariant tracks filled cells, untouched cells, copy bits and the fresh output.
* Prefix induction follows each of the three folds in `resultWord`. If both old thresholds
  hold, the two controlled products cancel in the field of two elements.
* `result_majority` reads the last row at one above half the number of copies. It requires
  clean scratch but imposes no parity condition or restriction on the copy words.
-/

public section

namespace SpectralSoundness.Verifier.Vote

open History

variable {m d : ℕ}

-- The prefix consists of the copy outputs in their physical order.
private def ones (b : Fin m → Bool) (k : ℕ) : ℕ :=
  ((List.ofFn fun i ↦ (b i).toNat).take k).sum

private theorem ones_succ (b : Fin m → Bool) (i : Fin m) :
    ones b (i.val + 1) = ones b i.val + (b i).toNat := by
  have bound : i.val < (List.ofFn fun j ↦ (b j).toNat).length := by
    rw [List.length_ofFn]
    exact i.isLt
  rw [ones, List.take_succ_eq_append_getElem bound, List.sum_append, List.sum_singleton,
    List.getElem_ofFn]
  rfl

private theorem ones_all (b : Fin m → Bool) :
    ones b m = ∑ i, (b i).toNat := by
  have full : (List.ofFn fun i ↦ (b i).toNat).length ≤ m := List.length_ofFn.le
  rw [ones, List.take_of_length_le full, List.sum_ofFn]

private def test (n t : ℕ) : Fin 2 := if t ≤ n then 1 else 0

-- If the stricter threshold holds, the weaker one holds too, so both products cancel.
private theorem test_next (n t : ℕ) (u : Fin 2) :
    test n (t + 1) + test n t * u + test n (t + 1) * u =
      test (n + (decide (u = 1)).toNat) (t + 1) := by
  rcases show u = 0 ∨ u = 1 from by omega with rfl | rfl
  · simp
  · simp only [decide_true, Bool.toNat_true, test, mul_one, Nat.add_le_add_iff_right]
    by_cases h : t + 1 ≤ n
    · have ht : t ≤ n := Nat.le_of_succ_le h
      simp only [h, ht, ↓reduceIte]
      decide
    · simp [h]

-- Distinct addresses separate both controls from the target across all three toggles.
private theorem update_target (q : Fin d) (i j : Fin m) (w : Work (size m d)) :
    updateWord q i j w (cell d i.succ j.succ) =
      w (cell d i.succ j.succ) + w (cell d i.castSucc j.succ) +
        w (cell d i.castSucc j.castSucc) * w (copy d i q) +
        w (cell d i.castSucc j.succ) * w (copy d i q) := by
  have diff : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  simp [updateWord, productWord, addWord, toggle, cell, copy, diff]

private theorem tuple_copy_bit (q : Fin d) (z : Fin m → Work d) (i : Fin m) :
    tuple z 0 (copy d i q) = z i q := by
  unfold tuple
  rw [show copy d i q = Fin.castAdd (scratch m) (finProdFinEquiv (i, q)) from rfl,
    Fin.append_left, Equiv.symm_apply_apply]

private theorem tuple_scratch (z : Fin m → Work d) (a : (Fin (m + 1) × Fin (m + 1)) ⊕ Unit) :
    tuple z 0 (address m d (.inr a)) = 0 := by
  let p : Fin (scratch m) :=
    finSumFinEquiv ((Equiv.sumCongr finProdFinEquiv finOneEquiv.symm) a)
  unfold tuple
  rw [show address m d (.inr a) = Fin.natAdd (m * d) p from rfl, Fin.append_right]
  rfl

-- The next element of a prefix of finRange is the prefix length, without a permutation.
private theorem scan {α : Type} {n : ℕ} (f : α → Fin n → α) (w : α) (P : ℕ → α → Prop)
    (start : P 0 w) (step : ∀ i : Fin n, ∀ u, P i.val u → P (i.val + 1) (f u i)) :
    P n ((List.finRange n).foldl f w) := by
  have inv (k : ℕ) (hk : k ≤ n) : P k (((List.finRange n).take k).foldl f w) := by
    induction k with
    | zero => exact start
    | succ k ih =>
      have bound : k < (List.finRange n).length := by
        rw [List.length_finRange]
        exact hk
      rw [List.take_succ_eq_append_getElem bound, List.foldl_append, List.foldl_cons,
        List.foldl_nil, List.getElem_finRange]
      exact step ⟨k, hk⟩ _ (ih (Nat.le_of_succ_le hk))
  simpa only [List.take_of_length_le (List.length_finRange (n := n)).le] using inv n le_rfl

-- The frontier partitions the entire grid. Even cells not yet visited have a fixed value.
private structure Board (q : Fin d) (z : Fin m → Work d)
    (ready : Fin (m + 1) → Fin (m + 1) → Prop) (w : Work (size m d)) : Prop where
  copied : ∀ i, w (copy d i q) = z i q
  spare : w (output m d) = 0
  filled : ∀ r t, ready r t → w (cell d r t) = test (ones (flags q z) r.val) t.val
  clear : ∀ r t, ¬ready r t → w (cell d r t) = 0

variable {q : Fin d} {z : Fin m → Work d} {w : Work (size m d)}
  {ready next : Fin (m + 1) → Fin (m + 1) → Prop}

-- Only the addressed cell changes. The other cells retain their old certificates.
private theorem Board.advance (h : Board q z ready w) {v : Work (size m d)}
    (i j : Fin (m + 1)) (grow : ∀ r t, next r t ↔ ready r t ∨ r = i ∧ t = j)
    (write : v (cell d i j) = test (ones (flags q z) i.val) j.val)
    (keep : ∀ p, p ≠ cell d i j → v p = w p) : Board q z next v := by
  refine ⟨fun a ↦ ?_, ?_, ?_, ?_⟩
  · rw [keep _ (by simp [cell, copy]), h.copied]
  · rw [keep _ (by simp [cell, output]), h.spare]
  · intro r t hr
    by_cases same : r = i ∧ t = j
    · obtain ⟨rfl, rfl⟩ := same
      exact write
    · rw [keep _ (by simpa [cell] using same)]
      exact h.filled r t (((grow r t).mp hr).resolve_right same)
  · intro r t hr
    have old : ¬ready r t := fun ht ↦ hr ((grow r t).mpr (.inl ht))
    have diff : ¬(r = i ∧ t = j) := fun ht ↦ hr ((grow r t).mpr (.inr ht))
    rw [keep _ (by simpa [cell] using diff), h.clear r t old]

private theorem Board.congr (h : Board q z ready w)
    (same : ∀ r t, ready r t ↔ next r t) : Board q z next w := by
  rw [← show ready = next from funext fun r ↦ funext fun t ↦ propext (same r t)]
  exact h

-- Positive thresholds on the empty prefix are already correct before the first NOT.
private def column (k : ℕ) (r t : Fin (m + 1)) : Prop :=
  r.val = 0 ∧ 0 < t.val ∨ t.val = 0 ∧ r.val < k

private def rows (k : ℕ) (r t : Fin (m + 1)) : Prop :=
  r.val ≤ k ∨ t.val = 0

private theorem initial_board (q : Fin d) (z : Fin m → Work d) :
    Board q z (column 0) (tuple z 0) := by
  refine ⟨tuple_copy_bit q z, tuple_scratch z (.inr ()), ?_, ?_⟩
  · intro r t hr
    obtain ⟨hr, ht⟩ := hr.resolve_right (fun h ↦ Nat.not_lt_zero _ h.2)
    rw [cell, tuple_scratch]
    simp [hr, ones, test, Nat.not_le.mpr ht]
  · intro r t _
    exact tuple_scratch z (.inl (r, t))

private theorem first_column (q : Fin d) (z : Fin m → Work d) :
    Board q z (rows 0)
      ((List.finRange (m + 1)).foldl (fun u i ↦ flipWord (cell d i 0) u) (tuple z 0)) := by
  have filled := scan (fun u i ↦ flipWord (cell d i 0) u) (tuple z 0)
    (fun k ↦ Board q z (column k)) (initial_board q z) (by
      intro i u h
      refine h.advance i 0 ?_ ?_ ?_
      · intro r t
        simp only [column, Fin.ext_iff, Fin.val_zero]
        omega
      · have fresh : ¬column i.val i 0 := by simp [column]
        simp [flipWord, toggle, h.clear _ _ fresh, test]
      · intro p hp
        exact Function.update_of_ne hp _ _)
  apply filled.congr
  intro r t
  unfold column rows
  omega

-- During a row the previous row stays available in full, including its zeroth entry.
private def across (i : Fin m) (k : ℕ) (r t : Fin (m + 1)) : Prop :=
  rows i.val r t ∨ r = i.succ ∧ t.val ≤ k

private theorem next_cell (i j : Fin m) (h : Board q z (across i j.val) w) :
    Board q z (across i (j.val + 1)) (updateWord q i j w) := by
  refine h.advance i.succ j.succ ?_ ?_ ?_
  · intro r t
    simp only [across, rows, Fin.ext_iff, Fin.val_succ]
    omega
  · have fresh : ¬across i j.val i.succ j.succ := by simp [across, rows]
    have old (t : Fin (m + 1)) : across i j.val i.castSucc t := .inl (.inl le_rfl)
    rw [update_target, h.clear _ _ fresh, zero_add, h.filled _ _ (old j.succ),
      h.filled _ _ (old j.castSucc), h.copied, Fin.val_succ, Fin.val_castSucc,
      Fin.val_succ, Fin.val_castSucc, ones_succ]
    exact test_next _ _ _
  · intro p hp
    simp only [updateWord, productWord, addWord, toggle, Function.update_of_ne hp]

private theorem next_row (i : Fin m) (h : Board q z (rows i.val) w) :
    Board q z (rows (i.val + 1))
      ((List.finRange m).foldl (fun u j ↦ updateWord q i j u) w) := by
  have start : Board q z (across i 0) w := by
    apply h.congr
    intro r t
    unfold across rows
    omega
  have done := scan (fun u j ↦ updateWord q i j u) w
    (fun k ↦ Board q z (across i k)) start (fun j _ hj ↦ next_cell i j hj)
  apply done.congr
  intro r t
  simp only [across, rows, Fin.ext_iff, Fin.val_succ]
  omega

-- Copying into the untouched output reads the final row without disturbing the grid.
private theorem final_copy (hm : 0 < m) (h : Board q z (rows m) w) :
    addWord (cell d (Fin.last m) (threshold m hm)) (output m d) w (output m d) =
      if wins (flags q z) then 1 else 0 := by
  have done : rows m (Fin.last m) (threshold m hm) := .inl le_rfl
  rw [addWord, toggle, Function.update_self, h.spare, zero_add, h.filled _ _ done,
    Fin.val_last, ones_all]
  have half (s : ℕ) : m / 2 + 1 ≤ s ↔ m < 2 * s := by omega
  simp only [threshold, test, wins, decide_eq_true_eq, half]

/-- On clean scratch the chronological gate updates return strict majority, ties excluded. -/
theorem result_majority {m d : ℕ} (hm : 0 < m) (q : Fin d) (z : Fin m → Work d) :
    resultWord m hm q (tuple z 0) (output m d) =
      if wins (flags q z) then 1 else 0 := by
  apply final_copy hm
  exact scan (fun u i ↦ (List.finRange m).foldl (fun v j ↦ updateWord q i j v) u) _
    (fun k ↦ Board q z (rows k)) (first_column q z) (fun i _ h ↦ next_row i h)

end SpectralSoundness.Verifier.Vote

end
