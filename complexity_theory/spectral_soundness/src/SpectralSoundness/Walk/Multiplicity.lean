/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Walk.Prices
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Discrete costs and incidence of packet checks

Clearing denominators converts transition probabilities to integer path counts.
For the average of the first `G` positive powers, shorter paths need a factor
`d` for each unused step; the average contributes another factor `G`.
A positive entry then consumes at least one unit of the row or column count.

* `average_powers_integral` obtains the field-size denominator from the base walk.
* `rowPrice_integral` and `one_div_le_rowPrice` give a common price grid and its
  smallest possible positive unit.
* `card_positive_column_le` counts origins whose packets can reach one site.
* `card_incident_le` counts rows charging a site, with its loop counted only once.
-/

public section

namespace SpectralSoundness.Walk

open Finset

variable {V : Type} [Fintype V] {P Q : Matrix V V ℝ} {d F G J : ℕ}

-- Only indices in the summation range need witnesses, notably for the shorter powers.
private lemma sum_integral {ι : Type} {s : Finset ι} {f : ι → ℝ}
    (h : ∀ i ∈ s, ∃ n : ℤ, f i = n) : ∃ n : ℤ, ∑ i ∈ s, f i = n := by
  refine ⟨∑ i ∈ s.attach, (h i.val i.property).choose, ?_⟩
  rw [Int.cast_sum, ← sum_attach s f]
  exact sum_congr rfl fun i _ ↦ (h i.val i.property).choose_spec

-- Each intermediate site contributes the product of two integer multiplicities.
private lemma mul_integral {a b : ℝ}
    (ha : ∀ x y, ∃ n : ℤ, a * P x y = n) (hb : ∀ x y, ∃ n : ℤ, b * Q x y = n)
    (x y : V) : ∃ n : ℤ, a * b * (P * Q) x y = n := by
  rw [Matrix.mul_apply, mul_sum]
  refine sum_integral fun z _ ↦ ?_
  obtain ⟨m, hm⟩ := ha x z
  obtain ⟨n, hn⟩ := hb z y
  exact ⟨m * n, by rw [mul_mul_mul_comm, hm, hn, Int.cast_mul]⟩

/-- The squared one-step denominator suffices for two steps. -/
theorem square_integral (hi : ∀ x y, ∃ n : ℤ, (F : ℝ) * Q x y = n) (x y : V) :
    ∃ n : ℤ, ((F ^ 2 : ℕ) : ℝ) * (Q * Q) x y = n := by
  rw [Nat.cast_pow, sq]
  exact mul_integral hi hi x y

-- Multiplying by the degree once per step counts paths with their multiplicities.
private lemma pow_integral [DecidableEq V]
    (hi : ∀ x y, ∃ n : ℤ, (d : ℝ) * P x y = n) (k : ℕ) (x y : V) :
    ∃ n : ℤ, (d : ℝ) ^ k * (P ^ k) x y = n := by
  induction k generalizing x y with
  | zero =>
    refine ⟨if x = y then 1 else 0, ?_⟩
    simp only [pow_zero, one_mul, Matrix.one_apply, apply_ite Int.cast, Int.cast_one,
      Int.cast_zero]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact mul_integral ih hi x y

/-- Averaging the first `G` positive powers has denominator dividing `G * d ^ G`.
The input assumption only concerns the entries of the base walk. -/
theorem average_powers_integral [DecidableEq V] (hG : 0 < G)
    (hi : ∀ x y, ∃ n : ℤ, (d : ℝ) * P x y = n) (x y : V) :
    ∃ n : ℤ, ((G * d ^ G : ℕ) : ℝ) *
      ((G : ℝ)⁻¹ • ∑ i ∈ range G, P ^ (i + 1)) x y = n := by
  have hG' : (G : ℝ) ≠ 0 := (Nat.cast_pos.mpr hG).ne'
  rw [Nat.cast_mul, Nat.cast_pow, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    mul_mul_mul_comm, mul_inv_cancel₀ hG', one_mul, mul_sum]
  refine sum_integral fun i hi' ↦ ?_
  have hle : i + 1 ≤ G := mem_range.mp hi'
  obtain ⟨n, hn⟩ := pow_integral hi (i + 1) x y
  refine ⟨(d : ℤ) ^ (G - (i + 1)) * n, ?_⟩
  -- Spare factors bring each summand to the same path length denominator.
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← hn, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hle]

-- A positive integer in real coordinates costs at least one unit.
private lemma one_le_of_integral {a : ℝ} (hi : ∃ n : ℤ, a = n) (ha : 0 < a) : 1 ≤ a := by
  obtain ⟨n, rfl⟩ := hi
  have h : 1 ≤ n := Int.cast_pos.mp ha
  exact_mod_cast h

/-- A row of total mass one can charge at most `F` distinct destinations. -/
theorem card_positive_row_le (hF : 0 < F) (hn : ∀ x y, 0 ≤ Q x y)
    (hr : ∀ x, ∑ y, Q x y = 1) (hi : ∀ x y, ∃ n : ℤ, (F : ℝ) * Q x y = n) (x : V) :
    #{y | 0 < Q x y} ≤ F := by
  let s := univ.filter fun y ↦ 0 < Q x y
  have h : (s.card : ℝ) ≤ F := calc
    _ = ∑ _y ∈ s, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ y ∈ s, (F : ℝ) * Q x y := sum_le_sum fun y hy ↦
      one_le_of_integral (hi x y) (mul_pos (Nat.cast_pos.mpr hF) (mem_filter.mp hy).2)
    _ ≤ ∑ y, (F : ℝ) * Q x y :=
      sum_le_univ_sum_of_nonneg fun y ↦ mul_nonneg (Nat.cast_nonneg F) (hn x y)
    _ = F := by rw [← mul_sum, hr, mul_one]
  exact Nat.cast_le.mp h

/-- By symmetry the same bound counts wire origins meeting a given site. -/
theorem card_positive_column_le (hF : 0 < F) (hn : ∀ x y, 0 ≤ Q x y)
    (hs : ∀ x y, Q x y = Q y x) (hr : ∀ x, ∑ y, Q x y = 1)
    (hi : ∀ x y, ∃ n : ℤ, (F : ℝ) * Q x y = n) (y : V) :
    #{x | 0 < Q x y} ≤ F := by
  simp_rw [fun x ↦ hs x y]
  exact card_positive_row_le hF hn hr hi y

variable [LinearOrder V]

/-- Sites used by a check, as a set so that a loop uses its endpoint only once. -/
@[expose] def rowSites : PacketRow Q J → Finset V
  | .inl v => {v.1}
  | .inr p => {p.1.1, p.1.2}

-- Looking away from the fixed endpoint recovers a positive neighbor and uniquely
-- determines the sorted pair, including when that neighbor is the endpoint itself.
private lemma other_endpoint (hs : ∀ x y, Q x y = Q y x) (y : V) (p : SupportedPair Q)
    (h : y ∈ ({p.1.1, p.1.2} : Finset V)) :
    let z := if y = p.1.1 then p.1.2 else p.1.1
    0 < (Q * Q) y z ∧ p.1 = (min y z, max y z) := by
  obtain ⟨⟨a, b⟩, hab, hp⟩ := p
  simp only [mem_insert, mem_singleton] at h
  dsimp only
  by_cases ha : y = a
  · subst y
    simp only [ite_true, hp, min_eq_left hab, max_eq_right hab, and_self]
  · have hb := h.resolve_left ha
    rw [ite_eq_right ha, hb, square_apply_symm hs, min_eq_right hab, max_eq_left hab]
    exact ⟨hp, rfl⟩

/-- At one site there are at most `J` local rows and `F²` unordered pair rows.
The latter inject into the positive two-step neighbors. -/
theorem card_incident_le (J : ℕ) (hF : 0 < F) (hn : ∀ x y, 0 ≤ Q x y)
    (hs : ∀ x y, Q x y = Q y x) (hr : ∀ x, ∑ y, Q x y = 1)
    (hi : ∀ x y, ∃ n : ℤ, (F : ℝ) * Q x y = n) (y : V) :
    #{r : PacketRow Q J | y ∈ rowSites r} ≤ J + F ^ 2 := by
  let neighbors := univ.filter fun z ↦ 0 < (Q * Q) y z
  let code : PacketRow Q J → Fin J ⊕ V
    | .inl v => .inl v.2
    | .inr p => .inr (if y = p.1.1 then p.1.2 else p.1.1)
  calc
    _ ≤ #((univ : Finset (Fin J)).disjSum neighbors) := by
      apply card_le_card_of_injOn code
      · intro r hr'
        cases r with
        | inl v => exact inl_mem_disjSum.mpr (mem_univ _)
        | inr p =>
          exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,
            (other_endpoint hs y p (mem_filter.mp hr').2).1⟩)
      · intro r hr' s hs' he
        have hr'' := (mem_filter.mp hr').2
        have hs'' := (mem_filter.mp hs').2
        cases r <;> cases s <;> simp only [code, Sum.inl.injEq, Sum.inr.injEq] at he ⊢
        · simp only [rowSites, mem_singleton] at hr'' hs''
          exact Prod.ext (hr''.symm.trans hs'') he
        · contradiction
        · contradiction
        · apply Subtype.ext
          rw [(other_endpoint hs y _ hr'').2, (other_endpoint hs y _ hs'').2, he]
    _ ≤ J + F ^ 2 := by
      rw [card_disjSum, card_univ, Fintype.card_fin]
      exact Nat.add_le_add_left (card_positive_row_le (pow_pos hF 2) (square_apply_nonneg hn)
        (sum_square_apply hr) (square_integral hi) y) J

variable [Nonempty V]

/-- Both families lie on the same integer price grid. A vertex row takes `F²` units;
a pair takes `J` units per ordered path multiplicity. -/
theorem rowPrice_integral (hJ : 0 < J) (hi : ∀ x y, ∃ n : ℤ, (F : ℝ) * Q x y = n)
    (r : PacketRow Q J) :
    ∃ n : ℤ, 2 * Fintype.card V * J * (F : ℝ) ^ 2 * rowPrice Q J r = n := by
  have hV := Fintype.card_ne_zero (α := V)
  cases r with
  | inl v =>
    refine ⟨(F : ℤ) ^ 2, ?_⟩
    rw [rowPrice, Int.cast_pow, Int.cast_natCast]
    field_simp
  | inr p =>
    obtain ⟨n, hn⟩ := square_integral hi p.1.1 p.1.2
    rw [Nat.cast_pow] at hn
    refine ⟨(if p.1.1 = p.1.2 then 1 else 2) * (J : ℤ) * n, ?_⟩
    rw [rowPrice, Int.cast_mul, Int.cast_mul, Int.cast_natCast, ← hn]
    split <;> push_cast <;> field_simp

/-- Every check costs at least one unit of the common grid, without rounding. -/
theorem one_div_le_rowPrice (hF : 0 < F) (hJ : 0 < J)
    (hi : ∀ x y, ∃ n : ℤ, (F : ℝ) * Q x y = n) (r : PacketRow Q J) :
    1 / (2 * Fintype.card V * J * (F : ℝ) ^ 2) ≤ rowPrice Q J r := by
  have hV := Fintype.card_pos (α := V)
  have hd : 0 < 2 * Fintype.card V * J * (F : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hd, mul_comm]
  exact one_le_of_integral (rowPrice_integral hJ hi r) (mul_pos hd (rowPrice_pos hJ r))

end SpectralSoundness.Walk

end
