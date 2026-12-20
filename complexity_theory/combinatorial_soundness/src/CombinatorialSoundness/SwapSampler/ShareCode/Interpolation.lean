/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.SwapSampler.ShareCode.BinaryField
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Bit-mask Lagrange interpolation over the binary share field

This module proves that the executable Lagrange evaluator `gfLagrange` — matching the evaluator
embedded in `decodeSwapSampler` — computes exact polynomial interpolation over
`GF hd h`.

## Role in the argument

In the swap-sampler share code, each logical qubit is represented as evaluations of a low-degree
polynomial over `GF(2^d)`. To decode a surviving subset of shares back to the secret evaluation at
`0` and the environment symbols, the reversible circuit builder
(`SwapSampler.ShareCode.ReversibleCircuit`) probes `gfLagrange` on standard basis masks to
synthesize the linear evaluation matrix over `ZMod 2`. This module bridges the concrete bit-mask
loop `gfLagrange` to Mathlib's `Lagrange.interpolate` and proves exact recovery for polynomials of
degree strictly below the number of interpolation nodes (`gfLagrange_recovers`, `gfEquiv_lagrange`).

## Mathematical objects and invariants

- **Fermat inversion (`gfValue_inverse`, `gfEquiv_inverse`)**: because `|GF hd h| = 2^d`,
  raising a nonzero field element to `2^d - 2` computes its multiplicative inverse. When `2 ≤ d`,
  `2^d - 2 ≥ 2 > 0`, so `0^(2^d - 2) = 0 = 0⁻¹` as well (`inverse_including_zero`), avoiding any
  branch on zero denominators inside intermediate terms.
- **Characteristic-2 Lagrange basis (`factorWord`, `lagrangeTerm`, `gfLagrange`)**: since
  subtraction coincides with addition in characteristic `2` (`CharTwo.sub_eq_add`), each factor
  `z - y` is computed by bitwise XOR `z ^^^ y`, and each Lagrange basis evaluation is the product
  of numerator factors times the `(2^d - 2)`-th power of the denominator product.
- **Ordered sample lookup (`sampleAt`)**: the sample list is aligned with the node list `pts`.
  When `pts` has no duplicates and the lengths agree, mapping `sampleAt pts samples` over
  `pts` recovers `samples` (`map_sampleAt`). The node map `gfValue` is injective on masks that
  fit in `d` bits (`gfValue_injOn`).

## Main declarations

- `gfLagrange`: executable bit-mask Lagrange evaluator at `atPoint` from `(points, samples)`.
- `sampleAt`, `map_sampleAt`: positional lookup into a point-aligned sample list.
- `gfValue_inverse`, `gfEquiv_inverse`: Fermat inversion via `gfPower ... (2^d - 2)`.
- `gfValue_injOn`: injectivity of `gfValue` on `d`-bit node sets.
- `gfLagrange_spec`, `gfLagrange_recovers`, `gfEquiv_lagrange`: canonical range bound,
  equivalence with `Lagrange.interpolate`, and uniqueness of the interpolated polynomial.
-/

public section

namespace CombinatorialSoundness.SwapSampler

/-- Evaluate the bit-mask Lagrange sum using `x^(q - 2)` for inversion. For the selected field
of size `q = 2^d` with `2 ≤ d`, distinct `d`-bit nodes, matching samples and a `d`-bit target,
`gfLagrange_spec` identifies this sum with evaluation of the unique interpolant. -/
@[expose] def gfLagrange (mul : Nat → Nat → Nat) (q : Nat) (points : List Nat) (atPoint : Nat)
    (samples : List Nat) := (points.zip samples).foldl (fun total entry ↦
      let others := points.filter (· != entry.1)
      let num := others.foldl (fun z y ↦ mul z (atPoint ^^^ y)) 1
      let den := others.foldl (fun z y ↦ mul z (entry.1 ^^^ y)) 1
      total ^^^ mul entry.2 (mul num (gfPower mul den (q-2)))) 0

/-- Look up the sample paired with node `i` in point-list order, defaulting to `0` if `i` is
absent. Selected symbols are supplied in `pts` order rather than field-element order. -/
@[expose] def sampleAt (pts samples : List ℕ) (i : ℕ) : ℕ := samples[pts.idxOf i]?.getD 0

/-- Mapping `sampleAt pts samples` over a duplicate-free node list `pts` of the same length as
`samples` recovers `samples` entrywise. -/
theorem map_sampleAt {pts samples : List ℕ} (hn : pts.Nodup)
    (hl : samples.length = pts.length) : pts.map (sampleAt pts samples) = samples := by
  apply List.ext_getElem (by simpa using hl.symm)
  intro j hj hj'
  have hj₀ : j < pts.length := by simpa using hj
  simp [sampleAt, hn.idxOf_getElem, List.getElem?_eq_getElem hj']

open Polynomial

section FieldArithmetic

variable {d m : ℕ} (hd : 0 < d) (h : leastModulus d = some m)

include hd h

/-- Raising a nonzero canonical `d`-bit mask to `2^d - 2` computes its multiplicative inverse in
`GF hd h`, by Fermat's little theorem in a finite field of order `2^d`. -/
theorem gfValue_inverse {x : ℕ} (hx : x < 2 ^ d) (hne : x ≠ 0) :
    gfValue hd h (gfPower (gfTimes d m) x (2 ^ d - 2)) = (gfValue hd h x)⁻¹ := by
  have hn : gfValue hd h x ≠ 0 := by
    change gfEquiv hd h ⟨x, hx⟩ ≠ 0
    rw [← gfEquiv_zero hd h, (gfEquiv hd h).injective.ne_iff]
    exact fun e ↦ hne (congrArg Fin.val e)
  rw [(gfPower_spec hd h hx _).2]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ]
  have hc := Nat.one_lt_two_pow hd.ne'
  rw [show 2 ^ d - 2 + 1 = 2 ^ d - 1 by omega, ← card_GF hd h]
  exact FiniteField.pow_card_sub_one_eq_one _ hn

-- For `2 ≤ d`, `2^d - 2 > 0`, so Fermat exponentiation also sends `0` to `0⁻¹ = 0`.
private theorem inverse_including_zero (hd₂ : 2 ≤ d) {x : ℕ} (hx : x < 2 ^ d) :
    gfValue hd h (gfPower (gfTimes d m) x (2 ^ d - 2)) = (gfValue hd h x)⁻¹ := by
  obtain rfl | hn := Nat.eq_zero_or_pos x
  · have hq := Nat.pow_le_pow_right (by decide : 0 < 2) hd₂
    rw [(gfPower_spec hd h hx _).2, gfValue_zero, inv_zero, zero_pow (by omega)]
  · exact gfValue_inverse hd h hx hn.ne'

-- Product `∏ y ∈ ps, (a ^^^ y)` computed in `GF hd h` via `gfTimes`.
private def factorWord (d m a : ℕ) (ps : List ℕ) : ℕ :=
  ps.foldl (fun z y ↦ gfTimes d m z (a ^^^ y)) 1

-- Because subtraction equals addition in characteristic 2, `factorWord` evaluates the exact
-- product `∏ y ∈ ps, (gfValue a - gfValue y)` inside canonical `d`-bit masks.
private theorem factorWord_spec {a : ℕ} (ha : a < 2 ^ d) (ps : List ℕ)
    (hp : ∀ i ∈ ps, i < 2 ^ d) :
    factorWord d m a ps < 2 ^ d ∧ gfValue hd h (factorWord d m a ps) =
      (ps.map fun y ↦ gfValue hd h a - gfValue hd h y).prod := by
  have aux (z : ℕ) (hz : z < 2 ^ d) :
      let r := ps.foldl (fun z y ↦ gfTimes d m z (a ^^^ y)) z
      r < 2 ^ d ∧ gfValue hd h r =
        gfValue hd h z * (ps.map fun y ↦ gfValue hd h a - gfValue hd h y).prod := by
    induction ps generalizing z with
    | nil => simpa using hz
    | cons y ys ih =>
      have hy := hp y (List.mem_cons_self ..)
      have ht := ih (fun i hi ↦ hp i (List.mem_cons_of_mem _ hi)) _ (gfTimes_lt hd h z (a ^^^ y))
      refine ⟨ht.1, ?_⟩
      rw [List.foldl_cons, ht.2, gfValue_times hd h _ (Nat.xor_lt_two_pow ha hy),
        gfValue_xor, List.map_cons, List.prod_cons, CharTwo.sub_eq_add, mul_assoc]
  simpa [factorWord] using aux 1 (Nat.one_lt_two_pow hd.ne')

-- Single summand of `gfLagrange`: sample `v` weighted by the Lagrange basis polynomial for node
-- `i` evaluated at `z`.
private def lagrangeTerm (d m : ℕ) (pts : List ℕ) (z i v : ℕ) : ℕ :=
  let others := pts.filter (· != i)
  let mul := gfTimes d m
  mul v (mul (factorWord d m z others) (gfPower mul (factorWord d m i others) (2 ^ d - 2)))

-- Each summand matches `gfValue v * (Lagrange.basis pts.toFinset gfValue i).eval (gfValue z)`.
private theorem lagrangeTerm_spec (hd₂ : 2 ≤ d) (pts : List ℕ) (hn : pts.Nodup)
    (hp : ∀ i ∈ pts, i < 2 ^ d) {z i : ℕ} (hz : z < 2 ^ d) (hi : i < 2 ^ d) (v : ℕ) :
    gfValue hd h (lagrangeTerm d m pts z i v) = gfValue hd h v *
      (Lagrange.basis pts.toFinset (gfValue hd h) i).eval (gfValue hd h z) := by
  let others := pts.filter (· != i)
  have ho : ∀ j ∈ others, j < 2 ^ d := fun j hj ↦ hp j (List.mem_filter.mp hj).1
  have hn' := factorWord_spec hd h hz others ho
  have hd' := factorWord_spec hd h hi others ho
  have he : others.toFinset = pts.toFinset.erase i := by
    ext j
    simp [others, and_comm]
  change gfValue hd h (gfTimes d m v (gfTimes d m _ _)) = _
  rw [gfValue_times hd h _ (gfTimes_lt hd h _ _),
    gfValue_times hd h _ (gfPower_spec hd h hd'.1 _).1, inverse_including_zero hd h hd₂ hd'.1,
    hn'.2, hd'.2]
  rw [← List.prod_toFinset _ (hn.filter _), ← List.prod_toFinset _ (hn.filter _)]
  change _ * ((∏ j ∈ others.toFinset, _) * (∏ j ∈ others.toFinset, _)⁻¹) = _
  rw [he, Lagrange.basis, eval_prod]
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib]
  ac_rfl

/-- For `2 ≤ d` and duplicate-free `d`-bit nodes `pts` paired with `samples`, `gfLagrange`
returns a canonical `d`-bit mask whose field value equals `Lagrange.interpolate` evaluated at
`gfValue hd h z`. -/
theorem gfLagrange_spec (hd₂ : 2 ≤ d) (pts samples : List ℕ) (hn : pts.Nodup)
    (hp : ∀ i ∈ pts, i < 2 ^ d) (hl : samples.length = pts.length)
    {z : ℕ} (hz : z < 2 ^ d) :
    let r := gfLagrange (gfTimes d m) (2 ^ d) pts z samples
    r < 2 ^ d ∧ gfValue hd h r = (Lagrange.interpolate pts.toFinset (gfValue hd h)
      (fun i ↦ gfValue hd h (sampleAt pts samples i))).eval (gfValue hd h z) := by
  let val := sampleAt pts samples
  let term (j : ℕ) := lagrangeTerm d m pts z j (val j)
  let weight (j : ℕ) := gfValue hd h (val j) *
    (Lagrange.basis pts.toFinset (gfValue hd h) j).eval (gfValue hd h z)
  have aux (qs : List ℕ) (hs : qs ⊆ pts) (a : ℕ) (ha : a < 2 ^ d) :
      let r := qs.foldl (fun b j ↦ b ^^^ term j) a
      r < 2 ^ d ∧ gfValue hd h r = gfValue hd h a + (qs.map weight).sum := by
    induction qs generalizing a with
    | nil => simpa using ha
    | cons j js ih =>
      have ht : term j < 2 ^ d := gfTimes_lt hd h _ _
      have hj := hp j (hs (List.mem_cons_self ..))
      have hh := ih (fun _ hk ↦ hs (List.mem_cons_of_mem j hk)) _ (Nat.xor_lt_two_pow ha ht)
      refine ⟨hh.1, ?_⟩
      rw [List.foldl_cons, hh.2, gfValue_xor, List.map_cons, List.sum_cons, ← add_assoc]
      rw [show gfValue hd h (term j) = weight j from lagrangeTerm_spec hd h hd₂ pts hn hp hz hj _]
  have hzipped : pts.zip samples = pts.map (fun j ↦ (j, val j)) := by
    apply List.ext_getElem (by simp [hl])
    intro j h₁ h₂
    have hj : j < samples.length := by simpa [hl] using h₂
    simp [val, sampleAt, hn.idxOf_getElem, List.getElem?_eq_getElem hj]
  unfold gfLagrange
  rw [hzipped, List.foldl_map]
  have ht := aux pts (by rfl) 0 (Nat.two_pow_pos _)
  refine ⟨ht.1, ?_⟩
  change gfValue hd h (pts.foldl (fun b j ↦ b ^^^ term j) 0) = _
  rw [ht.2, gfValue_zero, zero_add, ← List.sum_toFinset _ hn, Lagrange.interpolate_apply,
    eval_finsetSum]
  simp [weight, val]

/-- `gfValue hd h` is injective on any set of canonical `d`-bit node masks. -/
theorem gfValue_injOn (pts : List ℕ) (hp : ∀ i ∈ pts, i < 2 ^ d) :
    Set.InjOn (gfValue hd h) pts.toFinset := by
  intro i hi j hj hij
  have he : gfEquiv hd h ⟨i, hp i (List.mem_toFinset.mp hi)⟩ =
      gfEquiv hd h ⟨j, hp j (List.mem_toFinset.mp hj)⟩ := hij
  exact congrArg Fin.val ((gfEquiv hd h).injective he)

/-- On distinct `d`-bit nodes (`2 ≤ d`) with one sample per node, `gfLagrange` recovers `f`
at every `d`-bit target if `f` matches the samples and has degree below the node count. -/
theorem gfLagrange_recovers (hd₂ : 2 ≤ d) (pts samples : List ℕ) (hn : pts.Nodup)
    (hp : ∀ i ∈ pts, i < 2 ^ d) (hl : samples.length = pts.length)
    (f : Polynomial (GF hd h)) (hf : f.degree < pts.length)
    (hs : ∀ i ∈ pts, f.eval (gfValue hd h i) = gfValue hd h (sampleAt pts samples i))
    {z : ℕ} (hz : z < 2 ^ d) :
    gfValue hd h (gfLagrange (gfTimes d m) (2 ^ d) pts z samples) = f.eval (gfValue hd h z) := by
  rw [(gfLagrange_spec hd h hd₂ pts samples hn hp hl hz).2]
  congr 1
  apply (Lagrange.eq_interpolate_of_eval_eq _ (gfValue_injOn hd h pts hp) _ _).symm
  · rwa [List.toFinset_card_of_nodup hn]
  · simpa using hs

/-- `gfPower (gfTimes d m) x (2^d - 2)` intertwines `gfEquiv` with inversion of nonzero elements
in `GF hd h`. -/
theorem gfEquiv_inverse (x : Fin (2 ^ d)) (hx : x ≠ 0) :
    gfEquiv hd h ⟨gfPower (gfTimes d m) x (2 ^ d - 2), (gfPower_spec hd h x.isLt _).1⟩ =
      (gfEquiv hd h x)⁻¹ :=
  gfValue_inverse hd h x.isLt (fun he ↦ hx (Fin.ext he))

/-- The bit-mask Lagrange evaluator reads the unique degree-`< pts.length` interpolant over
`GF hd h`, including for the empty list where only the zero polynomial has degree strictly below
zero. Samples need not be canonical masks. -/
theorem gfEquiv_lagrange (hd₂ : 2 ≤ d) (pts samples : List ℕ) (hn : pts.Nodup)
    (hp : ∀ i ∈ pts, i < 2 ^ d) (hl : samples.length = pts.length) (z : Fin (2 ^ d)) :
    let r := gfLagrange (gfTimes d m) (2 ^ d) pts z samples
    ∃! f : Polynomial (GF hd h), f.degree < pts.length ∧
      (∀ i ∈ pts, f.eval (gfValue hd h i) = gfValue hd h (sampleAt pts samples i)) ∧
      gfEquiv hd h ⟨r, (gfLagrange_spec hd h hd₂ pts samples hn hp hl z.isLt).1⟩ =
        f.eval (gfEquiv hd h z) := by
  let v (i : ℕ) := gfValue hd h (sampleAt pts samples i)
  have he := gfValue_injOn hd h pts hp
  have hc := List.toFinset_card_of_nodup hn
  refine ⟨Lagrange.interpolate pts.toFinset (gfValue hd h) v, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← hc]
    exact Lagrange.degree_interpolate_lt _ he
  · exact fun i hi ↦ Lagrange.eval_interpolate_at_node v he (List.mem_toFinset.mpr hi)
  · exact (gfLagrange_spec hd h hd₂ _ _ hn hp hl z.isLt).2
  · rintro p ⟨hh, hs, _⟩
    exact Lagrange.eq_interpolate_of_eval_eq v he (hc.symm ▸ hh) (fun i hi ↦
      hs i (List.mem_toFinset.mp hi))

end FieldArithmetic

end CombinatorialSoundness.SwapSampler
