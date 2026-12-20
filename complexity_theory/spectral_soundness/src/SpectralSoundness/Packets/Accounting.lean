/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Packets.Charging
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing local packet costs at the original normalization

The active rows index the decoded costs, but the divisor M still counts the original
rows. The padded site count N enters twice: through the damage budget and through the
price floor. In both terms the inequality N ≤ 4kM removes any dependence on the number
of sites after normalization.

* `packet_accounting` separates the cost of marked pairs from the cost of surviving
  checks. The first uses the heavy count and the total damage. The second uses only
  local vertex and symmetry charges, not the success of a joint projection.

This is a finite-sum implication. It does not construct the decoder or establish the
local rejection estimates for a physical state.
-/

public section

namespace SpectralSoundness.Packets

-- Combine the two wire budgets before using the single bound on the marked-pair mass.
private theorem wire_allowance_le {heavy damage k g G L N M Cv η q δ : ℝ}
    (hg : 0 ≤ g) (hG : 0 < G) (hN : 0 < N) (hCv : 0 ≤ Cv) (hη : 0 < η)
    (hpad : N ≤ 4 * k * M) (hq : q ≤ (2 + 4 * L) * δ)
    (hdamage : damage ≤ N * q) (hnonneg : 0 ≤ damage)
    (hheavy : heavy ≤ 4 * Cv * q * N / (η ^ 2 * G)) :
    g * (heavy + 8 / G * damage) ≤
      4 * k * g * (2 + 4 * L) * (4 * Cv / η ^ 2 + 8) * δ / G * M := by
  have hq0 := nonneg_of_mul_nonneg_right (hnonneg.trans hdamage) hN
  calc
    _ ≤ g * (4 * Cv * q * N / (η ^ 2 * G) + 8 / G * (N * q)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hheavy (mul_le_mul_of_nonneg_left hdamage (by positivity))) hg
    _ = g * ((4 * Cv / η ^ 2 + 8) / G) * (N * q) := by field_simp
    _ ≤ g * ((4 * Cv / η ^ 2 + 8) / G) * (4 * k * M * ((2 + 4 * L) * δ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hpad hq hq0 (hN.le.trans hpad)) (by positivity)
    _ = _ := by ring

-- The vertex coefficient fits inside two more copies of the symmetry scale.
private theorem local_coefficient_le {P k R B : ℝ} (hP : 1 ≤ P) (hk : 1 ≤ k)
    (hR : 1 ≤ R) (hB : 1 ≤ B) :
    2 * P + (1 + 2 * P) * 100 * k * R * B ^ 6 ≤ 302 * k * R * P * B ^ 6 := by
  let X := k * R * B ^ 6
  have hX : 1 ≤ X :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk hR) (one_le_pow₀ hB)
  have hthree : 1 + 2 * P ≤ 3 * P := calc
    _ ≤ P + 2 * P := add_le_add_left hP _
    _ = _ := by ring
  calc
    _ = 2 * P + (1 + 2 * P) * (100 * X) := by unfold X; ring
    _ ≤ 2 * P * X + 3 * P * (100 * X) :=
      add_le_add (le_mul_of_one_le_right (by positivity) hX)
        (mul_le_mul_of_nonneg_right hthree (by positivity))
    _ = _ := by unfold X; ring

-- Reuse contributes one power of B, price conversion two and symmetry six. The
-- resulting exponent a + 9 and coefficient 4832 fit the uniform advertised bound.
private theorem check_allowance_le {k R B g L N M ε : ℝ} {a : ℕ}
    (hk : 1 ≤ k) (hR : 1 ≤ R) (hB : 1 ≤ B) (hg : 0 ≤ g) (hL : 0 ≤ L)
    (hN : 0 ≤ N) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hpad : N ≤ 4 * k * M) :
    (2 * B ^ a + (1 + 2 * B ^ a) * 100 * k * R * B ^ 6) *
        (2 * B * g * (2 * N * L * B ^ 2 * ε)) ≤
      10 ^ 6 * k ^ 2 * R * g * L * B ^ (a + 10) * ε * M := by
  calc
    _ ≤ 302 * k * R * B ^ a * B ^ 6 * (2 * B * g * (2 * N * L * B ^ 2 * ε)) :=
      mul_le_mul_of_nonneg_right (local_coefficient_le (one_le_pow₀ hB) hk hR hB)
        (by positivity)
    _ = N * (1208 * k * R * g * L * B ^ (a + 9) * ε) := by rw [pow_add]; ring
    _ ≤ 4 * k * M * (1208 * k * R * g * L * B ^ (a + 9) * ε) :=
      mul_le_mul_of_nonneg_right hpad (by positivity)
    _ = 4832 * B ^ (a + 9) * (k ^ 2 * R * g * L * ε * M) := by ring
    _ ≤ 10 ^ 6 * B ^ (a + 10) * (k ^ 2 * R * g * L * ε * M) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hB (Nat.le_succ _))
        (by positivity) (by positivity)
    _ = _ := by ring

/-- Aggregate the local decoded costs over arbitrary active rows and wires. The two
check assignments are needed only on light rows and must use surviving tests. Their
reuse bounds are independent; the total ε uses each surviving price exactly once.
There is no lower bound needed on decoded costs, only the two row-wise upper bounds. -/
theorem packet_accounting {U I J : Type*} [Fintype U] [Fintype I] [DecidableEq U]
    [DecidableEq J] {k g G R B L N M : ℕ} {Cv η q δ : ℝ}
    (hk : 2 ≤ k) (hg : 1 ≤ g) (hG : 2 ≤ G) (hR : R = 2 * G - 1)
    (hB : 1 ≤ B) (hL : L = g + 1) (hN : 0 < N) (hM : 0 < M) (hpad : N ≤ 4 * k * M)
    (hCv : 0 ≤ Cv) (hη : 0 < η) (hq : q ≤ (2 + 4 * (L : ℝ)) * δ)
    (wires : I → Finset U) (heavy : Finset U) (f : U → ℝ) (decoded : I → ℝ)
    (surviving : Finset J) (weight cost : J → ℝ)
    (vertex : {i // Disjoint (wires i) heavy} → J)
    (symmetry : {i // Disjoint (wires i) heavy} → Finset J)
    (hdegree : ∀ x, (Finset.univ.filter fun i ↦ x ∈ wires i).card ≤ g)
    (hf : ∀ x, 0 ≤ f x) (hdamage : (∑ x, f x) ≤ N * q)
    (hcount : (heavy.card : ℝ) ≤ 4 * Cv * q * N / (η ^ 2 * G))
    (hcost : ∀ j ∈ surviving, 0 ≤ cost j)
    (hprice : ∀ j ∈ surviving, 1 / (2 * (N : ℝ) * L * (B : ℝ) ^ 2) ≤ weight j)
    (hvertex : ∀ i, vertex i ∈ surviving) (hsymmetry : ∀ i, symmetry i ⊆ surviving)
    (hvuse : ∀ j ∈ surviving, (Finset.univ.filter fun i ↦ vertex i = j).card ≤ 2 * B * g)
    (hsuse : ∀ j ∈ surviving, (Finset.univ.filter fun i ↦ j ∈ symmetry i).card ≤ 2 * B * g)
    (hheavy : ∀ i, ¬Disjoint (wires i) heavy → decoded i ≤ 1)
    (hlight : ∀ i : {i // Disjoint (wires i) heavy},
      decoded i ≤ 8 / (G : ℝ) * (∑ x ∈ wires i, f x) +
        2 * (B : ℝ) ^ (k * G) * cost (vertex i) +
        (1 + 2 * (B : ℝ) ^ (k * G)) * 100 * k * R * (B : ℝ) ^ 6 *
          ∑ j ∈ symmetry i, cost j) :
    let ε := ∑ j ∈ surviving, weight j * cost j
    (∑ i, decoded i) / M ≤
      4 * (k : ℝ) * g * (2 + 4 * (L : ℝ)) * (4 * Cv / η ^ 2 + 8) * δ / G +
      10 ^ 6 * (k : ℝ) ^ 2 * R * g * L * (B : ℝ) ^ (k * G + 10) * ε := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hG' : 0 < (G : ℝ) := by exact_mod_cast (show 0 < G by omega)
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hpad' : (N : ℝ) ≤ 4 * (k : ℝ) * M := by exact_mod_cast hpad
  have hD : 0 < 2 * (N : ℝ) * L * (B : ℝ) ^ 2 := by positivity
  have hε : 0 ≤ ∑ j ∈ surviving, weight j * cost j :=
    Finset.sum_nonneg fun j hj ↦ mul_nonneg
      ((one_div_pos.mpr hD).le.trans (hprice j hj)) (hcost j hj)
  -- First charge the checks in the light rows, without enlarging the surviving set.
  have checks := sum_check_charges_le surviving vertex symmetry weight cost
    (v := 2 * (B : ℝ) ^ (k * G))
    (s := (1 + 2 * (B : ℝ) ^ (k * G)) * 100 * k * R * (B : ℝ) ^ 6)
    hD (by positivity) (by positivity) hcost hprice hvertex hsymmetry hvuse hsuse
  simp only [Nat.cast_mul, Nat.cast_ofNat] at checks
  have hphysical := checks.trans (check_allowance_le hk' hR' hB' (Nat.cast_nonneg g)
    hL'.le hN'.le hM'.le hε hpad')
  have hwires := wire_allowance_le (Nat.cast_nonneg g) hG' hN' hCv hη hpad' hq hdamage
    (Finset.sum_nonneg fun x _ ↦ hf x) hcount
  -- Clear the original denominator once, keeping the two budgets separate.
  dsimp only
  apply (div_le_iff₀ hM').mpr
  rw [add_mul]
  refine le_trans ?_ (add_le_add hwires hphysical)
  refine sum_decoded_le_wire_add wires heavy f decoded _ (by positivity) hf hdegree hheavy ?_
  intro i
  rw [← add_assoc]
  exact hlight i

end SpectralSoundness.Packets

end
