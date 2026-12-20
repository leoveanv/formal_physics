/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
import CombinatorialSoundness.Expanders.AffineSquare.Fourier
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine-square host steps, walk permutations, and lazy-walk spectral contraction

This module defines the row-major natural-number transitions of the degree-8 affine-square host
graph, packages single steps and base-16 walk words as bijections on `Fin (s * s)`, and proves
that the 16-label lazy walk operator contracts the mean-zero L² norm by `31 / 32` per step.

## Role in the argument

The swap-sampler decoder (`SwapSampler.Decode`) and bit-RAM check generator index host vertices
in row-major order `x * s + y` and read length-`p` walk words most-significant-nibble first,
with labels `0..7` applying the eight affine-square moves and labels `8..15` holding in place.
`Expanders.AffineSquare.hlwAffineExpander` yields the one-sided bound `adjAvg_rayleigh` used
for cuts in `Host.Component`. For `Host.Sampling`, the lazy operator connects two descriptions
of the same distribution: the average over words (`lazyWalk_iterate_words`) and the iterated
operator with an L² contraction bound (`lazyWalk_iterate_l2`).

## Mathematical model and key proof ideas

- **Label-weighted multigraph**: labels `0..7` correspond via `gridEquiv` to the eight affine
  shear-and-shift maps `affineStep` of `HLWAffineExpander`, keeping label multiplicities even on
  small grids where two labels may hit the same neighbor or self-loop. Labels `8..15` act as the
  identity (`stepNat_hold`), so `lazyWalk = (1 / 2) * I + (1 / 2) * adjAvg` (`lazyWalk_split`).
- **Eigenbasis-free L² contraction**: averaging permutations gives `⟨f, adjAvg f⟩ ≥ -‖f‖²`,
  so adding the holding steps makes `lazyWalk` positive semidefinite (`lazyWalk_psd`). On
  mean-zero functions `adjAvg_rayleigh` gives `⟨f, W f⟩ ≤ (31 / 32) * ‖f‖²` (`lazyWalk_rayleigh`).
  Applying the quadratic discriminant to `⟨a f + g, W (a f + g)⟩ ≥ 0`
  yields a generalized Cauchy–Schwarz inequality (`lazyWalk_cauchy`) without constructing an
  eigenbasis, giving `‖W f‖² ≤ (31 / 32)² * ‖f‖²` (`lazyWalk_l2`) and iterating directly to
  `‖W^[p] f‖² ≤ (31 / 32)^(2 * p) * ‖f‖²` (`lazyWalk_iterate_l2`).
- **Word-average correspondence**: decomposing each base-16 word of length `p + 1` into its most
  significant nibble and length-`p` suffix (`joinWord`) identifies `(lazyWalk s hs)^[p] f v` with
  the uniform average of `f (walkFin s hs p w v)` over all `16 ^ p` words
  (`lazyWalk_iterate_words`).

## Main declarations

- `stepNat`, `invLabel`, `walkNat`, `unwalkNat`: row-major arithmetic host steps and MSB-first
  base-16 walks / inverse walks.
- `gridEquiv`, `affineStep`: row-major bijection between `Fin ((t + 1) * (t + 1))` and
  `ZMod (t + 1) × ZMod (t + 1)` and the eight degree-8 affine-square maps.
- `stepFin`, `walkFin`, `unwalkNat_eq_iff`: single-step and multi-step host permutations on
  `Fin (s * s)`.
- `adjAvg`, `lazyWalk`: normalized 8-label adjacency and 16-label lazy walk operators.
- `adjAvg_rayleigh`, `lazyWalk_psd`, `lazyWalk_rayleigh`, `lazyWalk_l2`, `lazyWalk_iterate_l2`:
  spectral and iterated L² contraction bounds on mean-zero functions.
- `lazyWalk_iterate_words`: exact identity between iterated `lazyWalk` and uniform word averages.
-/

public section

namespace CombinatorialSoundness.SwapSampler

/-- Single indexed host move on a row-major `s × s` grid (`src = x * s + y`): labels `0..7`
apply the eight degree-8 affine-square shear-and-shift maps modulo `s`, and every label `≥ 8`
holds at `src`. -/
@[expose] def stepNat (s label src : ℕ) : ℕ :=
  let x := src / s
  let y := src % s
  let sub := fun a t ↦ (a + (s - t % s)) % s
  match label with
  | 0 => ((x + 2 * y) % s) * s + y
  | 1 => x * s + (y + 2 * x) % s
  | 2 => ((x + 2 * y + 1) % s) * s + y
  | 3 => x * s + (y + 2 * x + 1) % s
  | 4 => sub x (2 * y) * s + y
  | 5 => x * s + sub y (2 * x)
  | 6 => sub x (2 * y + 1) * s + y
  | 7 => x * s + sub y (2 * x + 1)
  | _ => src

/-- Involution pairing each active step label `0..3` with its inverse label `4..7`, and fixing
every holding label `≥ 8`. -/
@[expose] def invLabel (label : ℕ) : ℕ :=
  if label < 4 then label + 4 else if label < 8 then label - 4 else label

/-- Forward length-`p` host walk starting at `src`, reading the base-16 nibbles of `word` from
most significant (`p - 1`) down to least significant (`0`). -/
@[expose] def walkNat (s p src word : ℕ) : ℕ := ((List.range p).reverse).foldl
  (fun cur i ↦ stepNat s (word / 16 ^ i % 16) cur) src

/-- Inverse length-`p` host walk starting at `dest`, undoing `walkNat` by applying inverted
base-16 nibbles from least significant (`0`) up to most significant (`p - 1`). -/
@[expose] def unwalkNat (s p dest word : ℕ) : ℕ := (List.range p).foldl
  (fun x i ↦ stepNat s (invLabel (word / 16 ^ i % 16)) x) dest

/-- Row-major coordinate packing `x * s + y` stays below `s * s` whenever `x < s` and `y < s`. -/
theorem grid_index_lt {s x y : ℕ} (hx : x < s) (hy : y < s) : x * s + y < s * s :=
  (Nat.add_lt_add_left hy _).trans_le (Nat.succ_mul x s ▸ Nat.mul_le_mul_right s hx)

/-- Every label `≥ 8` is a holding move of `stepNat`. -/
theorem stepNat_hold (s label src : ℕ) (hl : 8 ≤ label) : stepNat s label src = src := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_comm]
  rfl

/-- `stepNat` preserves the `s × s` grid range `src < s * s` for every `s > 0` and every label. -/
theorem stepNat_lt {s src : ℕ} (hs : 0 < s) (label : ℕ) (hx : src < s * s) :
    stepNat s label src < s * s := by
  have hd := (Nat.div_lt_iff_lt_mul hs).2 hx
  by_cases hl : label < 8
  · interval_cases label <;> apply grid_index_lt <;> first | exact Nat.mod_lt _ hs | exact hd
  · rwa [stepNat_hold _ _ _ (by omega)]

/-- Row-major coordinate equivalence between `Fin ((t + 1) * (t + 1))` and the discrete torus
`ZMod (t + 1) × ZMod (t + 1)`. -/
@[expose] def gridEquiv (t : ℕ) : Fin ((t + 1) * (t + 1)) ≃ ZMod (t + 1) × ZMod (t + 1) where
  toFun v := (↑(v.val / (t + 1)), ↑(v.val % (t + 1)))
  invFun v := ⟨v.1.val * (t + 1) + v.2.val, grid_index_lt v.1.val_lt v.2.val_lt⟩
  left_inv v := by
    apply Fin.ext
    dsimp
    rw [ZMod.val_natCast_of_lt ((Nat.div_lt_iff_lt_mul (Nat.succ_pos t)).2 v.isLt),
      ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.succ_pos t)), Nat.div_add_mod' _ _]
  right_inv v := by
    obtain ⟨x, y⟩ := v
    dsimp
    simp only [Nat.mul_comm x.val (t + 1), Nat.mul_add_div (Nat.succ_pos t),
      Nat.div_eq_of_lt y.val_lt, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt y.val_lt,
      ZMod.natCast_zmod_val]

/-- The eight degree-8 affine-square shear-and-shift maps on `ZMod (t + 1) × ZMod (t + 1)`
matching `CombinatorialSoundness.HLWAffineExpander` (proved internally in
`Expanders.AffineSquare.Fourier`), keeping label multiplicity including repeated neighbors. -/
@[expose] def affineStep (t : ℕ) (i : Fin 8) (v : ZMod (t + 1) × ZMod (t + 1)) :
    ZMod (t + 1) × ZMod (t + 1) :=
  let x := v.1
  let y := v.2
  match i.val with
  | 0 => (x + 2 * y, y)
  | 1 => (x, y + 2 * x)
  | 2 => (x + 2 * y + 1, y)
  | 3 => (x, y + 2 * x + 1)
  | 4 => (x - 2 * y, y)
  | 5 => (x, y - 2 * x)
  | 6 => (x - 2 * y - 1, y)
  | _ => (x, y - 2 * x - 1)

-- Coordinate unpacking for a packed row-major index under `gridEquiv`.
private theorem grid_pack {t x y : ℕ} (hx : x < t + 1) (hy : y < t + 1) :
    gridEquiv t ⟨x * (t + 1) + y, grid_index_lt hx hy⟩ = (↑x, ↑y) := by
  change ((↑((x * (t + 1) + y) / (t + 1)) : ZMod (t + 1)),
    (↑((x * (t + 1) + y) % (t + 1)) : ZMod (t + 1))) = _
  simp only [Nat.mul_comm x (t + 1), Nat.mul_add_div (Nat.succ_pos t), Nat.div_eq_of_lt hy,
    Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]

-- Natural-number subtraction wraparound `(a + (s - b % s)) % s` casts to `a - b` in `ZMod s`.
private theorem cast_sub_mod (s a b : ℕ) (hs : 0 < s) :
    (((a + (s - b % s)) % s : ℕ) : ZMod s) = (a : ZMod s) - b := by
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (Nat.mod_lt b hs).le,
    ZMod.natCast_self, ZMod.natCast_mod]
  ring

-- `gridEquiv` intertwines the arithmetic step `stepNat` with the algebraic map `affineStep`.
private theorem grid_stepNat (t : ℕ) (i : Fin 8) (v : Fin ((t + 1) * (t + 1))) :
    gridEquiv t ⟨stepNat (t + 1) i.val v.val, stepNat_lt (Nat.succ_pos t) i.val v.isLt⟩ =
      affineStep t i (gridEquiv t v) := by
  let x := v.val / (t + 1)
  let y := v.val % (t + 1)
  have hx : x < t + 1 := (Nat.div_lt_iff_lt_mul (Nat.succ_pos t)).2 v.isLt
  have hy : y < t + 1 := Nat.mod_lt _ (Nat.succ_pos t)
  have hm (n : ℕ) := Nat.mod_lt n (Nat.succ_pos t)
  fin_cases i
  · refine (grid_pack (hm (x + 2 * y)) hy).trans ?_
    dsimp [affineStep, gridEquiv]
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, x, y]
  · refine (grid_pack hx (hm (y + 2 * x))).trans ?_
    dsimp [affineStep, gridEquiv]
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, x, y]
  · refine (grid_pack (hm (x + 2 * y + 1)) hy).trans ?_
    dsimp [affineStep, gridEquiv]
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, x, y]
  · refine (grid_pack hx (hm (y + 2 * x + 1))).trans ?_
    dsimp [affineStep, gridEquiv]
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, x, y]
  · refine (grid_pack (hm (x + ((t + 1) - (2 * y) % (t + 1)))) hy).trans ?_
    dsimp [affineStep, gridEquiv]
    simp only [cast_sub_mod _ _ _ (Nat.succ_pos t), ZMod.natCast_mod,
      Nat.cast_mul, Nat.cast_ofNat, x, y]
  · refine (grid_pack hx (hm (y + ((t + 1) - (2 * x) % (t + 1))))).trans ?_
    dsimp [affineStep, gridEquiv]
    simp only [cast_sub_mod _ _ _ (Nat.succ_pos t), ZMod.natCast_mod,
      Nat.cast_mul, Nat.cast_ofNat, x, y]
  · refine (grid_pack (hm (x + ((t + 1) - (2 * y + 1) % (t + 1)))) hy).trans ?_
    dsimp [affineStep, gridEquiv]
    simp only [cast_sub_mod _ _ _ (Nat.succ_pos t), ZMod.natCast_mod, Nat.cast_add,
      Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, sub_sub, x, y]
  · refine (grid_pack hx (hm (y + ((t + 1) - (2 * x + 1) % (t + 1))))).trans ?_
    dsimp [affineStep, gridEquiv]
    simp only [cast_sub_mod _ _ _ (Nat.succ_pos t), ZMod.natCast_mod, Nat.cast_add,
      Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, sub_sub, x, y]

-- Restriction of `invLabel` to active step labels `Fin 8`.
private def flipEight (i : Fin 8) : Fin 8 := ⟨invLabel i.val, by
  have := i.isLt
  unfold invLabel
  split_ifs <;> omega⟩

private theorem affineStep_left (t : ℕ) (i : Fin 8) (v : ZMod (t + 1) × ZMod (t + 1)) :
    affineStep t (flipEight i) (affineStep t i v) = v := by
  obtain ⟨x, y⟩ := v
  fin_cases i <;> apply Prod.ext <;>
    norm_num [affineStep, flipEight, invLabel] <;> ring

/-- Label inversion `invLabel` is an involution on `ℕ`. -/
theorem invLabel_involutive : Function.Involutive invLabel := by
  intro i
  unfold invLabel
  split_ifs <;> omega

/-- Applying `stepNat` with `invLabel label` inverts `stepNat` with `label` on every valid
grid vertex `src < s * s`. -/
theorem stepNat_left {s src : ℕ} (hs : 0 < s) (label : ℕ) (hx : src < s * s) :
    stepNat s (invLabel label) (stepNat s label src) = src := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  by_cases hl : label < 8
  · let i : Fin 8 := ⟨label, hl⟩
    let v : Fin ((t + 1) * (t + 1)) := ⟨src, hx⟩
    let u : Fin ((t + 1) * (t + 1)) := ⟨stepNat _ i.val src, stepNat_lt hs _ hx⟩
    have he := (grid_stepNat t (flipEight i) u).trans
      ((congrArg (affineStep t (flipEight i)) (grid_stepNat t i v)).trans
        (affineStep_left t i (gridEquiv t v)))
    exact congrArg Fin.val ((gridEquiv t).injective he)
  · have hi : invLabel label = label := by simp [invLabel, hl, show ¬label < 4 by omega]
    rw [hi, stepNat_hold _ _ _ (by omega), stepNat_hold _ _ _ (by omega)]

/-- Single host move packaged as a permutation of `Fin (s * s)`, with inverse given by
`invLabel label`. -/
@[expose] def stepFin (s : ℕ) (hs : 0 < s) (label : ℕ) : Equiv.Perm (Fin (s * s)) where
  toFun v := ⟨stepNat s label v.val, stepNat_lt hs _ v.isLt⟩
  invFun v := ⟨stepNat s (invLabel label) v.val, stepNat_lt hs _ v.isLt⟩
  left_inv v := Fin.ext (stepNat_left hs _ v.isLt)
  right_inv v := Fin.ext (by
    simpa only [invLabel_involutive label] using stepNat_left hs (invLabel label) v.isLt)

/-- Underlying natural-number value of `stepFin` is `stepNat`. -/
theorem stepFin_val {s : ℕ} (hs : 0 < s) (l : ℕ) (v : Fin (s * s)) :
    (stepFin s hs l v).val = stepNat s l v.val := rfl

/-- Bridges the decoder's `Fin.ofNat`-based endpoint construction with the permutation `stepFin`. -/
theorem ofNat_stepNat {s : ℕ} [NeZero (s * s)] (hs : 0 < s) (l : ℕ) (v : Fin (s * s)) :
    Fin.ofNat (s * s) (stepNat s l v.val) = stepFin s hs l v :=
  Fin.ext (Nat.mod_eq_of_lt (stepNat_lt hs l v.isLt))

/-- The inverse permutation `(stepFin s hs l).symm` equals `stepFin s hs (invLabel l)`. -/
theorem stepFin_symm {s : ℕ} (hs : 0 < s) (l : ℕ) :
    (stepFin s hs l).symm = stepFin s hs (invLabel l) := Equiv.ext fun _ ↦ rfl

/-- `gridEquiv` conjugates `stepFin` on active labels `i : Fin 8` to `affineStep`. -/
theorem gridEquiv_stepFin (t : ℕ) (i : Fin 8) (v : Fin ((t + 1) * (t + 1))) :
    gridEquiv t (stepFin (t + 1) (Nat.succ_pos t) i.val v) = affineStep t i (gridEquiv t v) :=
  grid_stepNat t i v

/-- Unfolding a length-`p + 1` forward walk peels off its most significant nibble `p` first. -/
theorem walkNat_succ (s p x w : ℕ) :
    walkNat s (p + 1) x w = walkNat s p (stepNat s (w / 16 ^ p % 16) x) w := by
  simp [walkNat, List.range_succ]

/-- Unfolding a length-`p + 1` inverse walk applies the inverted nibble `p` last. -/
theorem unwalkNat_succ (s p x w : ℕ) :
    unwalkNat s (p + 1) x w = stepNat s (invLabel (w / 16 ^ p % 16)) (unwalkNat s p x w) := by
  simp [unwalkNat, List.range_succ]

/-- Forward host walks preserve the grid range `< s * s`. -/
theorem walkNat_lt {s : ℕ} (hs : 0 < s) (p w : ℕ) {x : ℕ} (hx : x < s * s) :
    walkNat s p x w < s * s := by
  induction p generalizing x with
  | zero => exact hx
  | succ p ih => exact walkNat_succ s p x w ▸ ih (stepNat_lt hs _ hx)

/-- Inverse host walks preserve the grid range `< s * s`. -/
theorem unwalkNat_lt {s : ℕ} (hs : 0 < s) (p w : ℕ) {x : ℕ} (hx : x < s * s) :
    unwalkNat s p x w < s * s := by
  induction p with
  | zero => exact hx
  | succ p ih => exact unwalkNat_succ s p x w ▸ stepNat_lt hs _ ih

/-- `unwalkNat` is a left inverse to `walkNat` on every valid grid index. -/
theorem unwalkNat_walkNat {s : ℕ} (hs : 0 < s) (p w : ℕ) {x : ℕ} (hx : x < s * s) :
    unwalkNat s p (walkNat s p x w) w = x := by
  induction p generalizing x with
  | zero => rfl
  | succ p ih => rw [walkNat_succ, unwalkNat_succ, ih (stepNat_lt hs _ hx), stepNat_left hs _ hx]

/-- `walkNat` is a left inverse to `unwalkNat` on every valid grid index. -/
theorem walkNat_unwalkNat {s : ℕ} (hs : 0 < s) (p w : ℕ) {x : ℕ} (hx : x < s * s) :
    walkNat s p (unwalkNat s p x w) w = x := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have he := stepNat_left hs (invLabel (w / 16 ^ p % 16)) (unwalkNat_lt hs p w hx)
    rw [invLabel_involutive] at he
    rw [unwalkNat_succ, walkNat_succ, he, ih]

/-- Length-`p` host walk along base-16 word `word`, packaged as a permutation of `Fin (s * s)`. -/
@[expose] def walkFin (s : ℕ) (hs : 0 < s) (p word : ℕ) : Equiv.Perm (Fin (s * s)) where
  toFun v := ⟨walkNat s p v.val word, walkNat_lt hs _ _ v.isLt⟩
  invFun v := ⟨unwalkNat s p v.val word, unwalkNat_lt hs _ _ v.isLt⟩
  left_inv v := Fin.ext (unwalkNat_walkNat hs _ _ v.isLt)
  right_inv v := Fin.ext (walkNat_unwalkNat hs _ _ v.isLt)

/-- Underlying natural-number value of `walkFin` is `walkNat`. -/
theorem walkFin_val {s : ℕ} (hs : 0 < s) (p w : ℕ) (v : Fin (s * s)) :
    (walkFin s hs p w v).val = walkNat s p v.val w := rfl

/-- Underlying natural-number value of `(walkFin s hs p w).symm` is `unwalkNat`. -/
theorem walkFin_symm_val {s : ℕ} (hs : 0 < s) (p w : ℕ) (v : Fin (s * s)) :
    ((walkFin s hs p w).symm v).val = unwalkNat s p v.val w := rfl

/-- Converts the decoder's inverse source-address check `unwalkNat s p dest w = src` into the
forward lane equation `walkFin s hs p w src = dest`. -/
theorem unwalkNat_eq_iff {s : ℕ} (hs : 0 < s) (p w : ℕ) (src dest : Fin (s * s)) :
    unwalkNat s p dest.val w = src.val ↔ walkFin s hs p w src = dest := by
  let e := walkFin s hs p w
  change (e.symm dest).val = src.val ↔ e src = dest
  rw [← Fin.ext_iff, Equiv.symm_apply_eq]
  exact eq_comm

noncomputable section

/-- Normalized adjacency operator averaging over the eight active affine-square step labels. -/
@[expose] def adjAvg (s : ℕ) (hs : 0 < s) (f : Fin (s * s) → ℝ) (v : Fin (s * s)) : ℝ :=
  (∑ l : Fin 8, f (stepFin s hs l.val v)) / 8

/-- Lazy random-walk operator averaging uniformly over all 16 labels (eight active moves plus
eight holding moves). -/
@[expose] def lazyWalk (s : ℕ) (hs : 0 < s) (f : Fin (s * s) → ℝ) (v : Fin (s * s)) : ℝ :=
  (∑ l : Fin 16, f (stepFin s hs l.val v)) / 16

-- Involution pairing labels on `Fin 16`, used to prove self-adjointness of `lazyWalk`.
private def flipSixteen : Equiv.Perm (Fin 16) :=
  let flip (i : Fin 16) : Fin 16 := ⟨invLabel i.val, by
    have := i.isLt
    unfold invLabel
    split_ifs <;> omega⟩
  have h (i : Fin 16) : flip (flip i) = i := Fin.ext (invLabel_involutive i.val)
  ⟨flip, flip, h, h⟩

variable {s : ℕ} (hs : 0 < s)

/-- Mean-zero Rayleigh upper bound `15 / 16` for `adjAvg`, transported from
`Expanders.AffineSquare.hlwAffineExpander` through `gridEquiv`. -/
theorem adjAvg_rayleigh (f : Fin (s * s) → ℝ) (hf : ∑ v, f v = 0) :
    ∑ v, f v * adjAvg s hs f v ≤ (15 / 16 : ℝ) * ∑ v, (f v) ^ 2 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  let e := gridEquiv t
  let g := fun v ↦ f (e.symm v)
  have he (v) : g (e v) = f v := congrArg f (e.symm_apply_apply v)
  have hi (l : Fin 8) (v) : g (affineStep t l (e v)) = f (stepFin _ hs l.val v) := by
    rw [← gridEquiv_stepFin]; exact he _
  have h := Expanders.AffineSquare.hlwAffineExpander t g
    (by rw [← e.sum_comp g]; simpa only [he] using hf)
  change ∑ v, g v * ((∑ l : Fin 8, g (affineStep t l v)) / 8) ≤ _ at h
  rw [← e.sum_comp (fun v ↦ g v * ((∑ l : Fin 8, g (affineStep t l v)) / 8)),
    ← e.sum_comp (fun v ↦ (g v) ^ 2)] at h
  simpa only [he, hi, adjAvg] using h

/-- Every label `l ≥ 8` acts as the identity permutation in `stepFin`. -/
theorem stepFin_hold (l : ℕ) (hl : 8 ≤ l) (v : Fin (s * s)) : stepFin s hs l v = v :=
  Fin.ext (stepNat_hold _ _ _ hl)

/-- Decomposition `lazyWalk = (1 / 2) * I + (1 / 2) * adjAvg` splitting the 16 labels into eight
active moves and eight holds. -/
theorem lazyWalk_split (f : Fin (s * s) → ℝ) (v : Fin (s * s)) :
    lazyWalk s hs f v = (1 / 2) * f v + (1 / 2) * adjAvg s hs f v := by
  unfold lazyWalk adjAvg
  rw [Fin.sum_univ_add (a := 8) (b := 8)]
  simp only [Fin.val_castAdd, Fin.val_natAdd, stepFin_hold hs _ (Nat.le_add_right 8 _),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private theorem sum_pair_steps {d : ℕ} (f g : Fin (s * s) → ℝ) :
    ∑ v, f v * ((∑ l : Fin d, g (stepFin s hs l.val v)) / d) =
      (∑ l : Fin d, ∑ v, f v * g (stepFin s hs l.val v)) / d := by
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]

/-- Self-adjointness of `lazyWalk` with respect to the standard inner product on `Fin (s * s)`. -/
theorem lazyWalk_symmetric (f g : Fin (s * s) → ℝ) :
    ∑ v, f v * lazyWalk s hs g v = ∑ v, lazyWalk s hs f v * g v := by
  have h (l : Fin 16) : ∑ v, f v * g (stepFin s hs l.val v) =
      ∑ v, g v * f (stepFin s hs (flipSixteen l).val v) := by
    let e := stepFin s hs l.val
    change _ = ∑ v, g v * f (e.symm v)
    rw [← Equiv.sum_comp e (fun v ↦ g v * f (e.symm v))]
    simp only [e.symm_apply_apply, mul_comm]
    rfl
  simp_rw [mul_comm (lazyWalk s hs f _) (g _)]
  unfold lazyWalk
  rw [← Nat.cast_ofNat (R := ℝ) (n := 16), sum_pair_steps, sum_pair_steps]
  simp_rw [h]
  rw [Equiv.sum_comp flipSixteen (fun l ↦ ∑ v, g v * f (stepFin s hs l.val v))]

/-- Constant functions are fixed by `lazyWalk`. -/
theorem lazyWalk_const (c : ℝ) : lazyWalk s hs (fun _ ↦ c) = fun _ ↦ c := by
  funext v
  simp [lazyWalk]

/-- `lazyWalk` preserves the total sum of a function on `Fin (s * s)`. -/
theorem sum_lazyWalk (f : Fin (s * s) → ℝ) : ∑ v, lazyWalk s hs f v = ∑ v, f v := by
  simpa only [one_mul, lazyWalk_const] using lazyWalk_symmetric hs (fun _ ↦ 1) f

/-- `lazyWalk` preserves the mean-zero subspace. -/
theorem lazyWalk_mean_zero (f : Fin (s * s) → ℝ) (hf : ∑ v, f v = 0) :
    ∑ v, lazyWalk s hs f v = 0 := (sum_lazyWalk hs f).trans hf

/-- Linearity of `lazyWalk` under real linear combinations `a * f + g`. -/
theorem lazyWalk_affine (a : ℝ) (f g : Fin (s * s) → ℝ) :
    lazyWalk s hs (fun v ↦ a * f v + g v) =
      fun v ↦ a * lazyWalk s hs f v + lazyWalk s hs g v := by
  funext v
  simp only [lazyWalk, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem lazyWalk_form (f : Fin (s * s) → ℝ) :
    ∑ v, f v * lazyWalk s hs f v =
      (1 / 2) * ∑ v, (f v) ^ 2 + (1 / 2) * ∑ v, f v * adjAvg s hs f v := by
  simp_rw [lazyWalk_split, mul_add, mul_left_comm (f _) (1 / 2), ← sq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Positive semidefiniteness of `lazyWalk`: the lazy weight `1 / 2` absorbs any negative
eigenvalues of `adjAvg`, ensuring `0 ≤ ⟨f, lazyWalk f⟩` for every `f`. -/
theorem lazyWalk_psd (f : Fin (s * s) → ℝ) : 0 ≤ ∑ v, f v * lazyWalk s hs f v := by
  have h (l : Fin 8) : -(∑ v, (f v) ^ 2) ≤ ∑ v, f v * f (stepFin s hs l.val v) := by
    let e := stepFin s hs l.val
    have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun v _ ↦
      show -((f v) ^ 2 + (f (e v)) ^ 2) ≤ 2 * (f v * f (e v)) by
        nlinarith [sq_nonneg (f v + f (e v))])
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Equiv.sum_comp e (fun v ↦ (f v) ^ 2),
      ← Finset.mul_sum] at h₁
    change _ ≤ ∑ v, f v * f (e v)
    linarith
  have H := Finset.sum_le_sum (s := Finset.univ) (fun l _ ↦ h l)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at H
  rw [lazyWalk_form]
  unfold adjAvg
  rw [← Nat.cast_ofNat (R := ℝ) (n := 8), sum_pair_steps]
  norm_num only [Nat.cast_ofNat]
  linarith

/-- Mean-zero Rayleigh upper bound `31 / 32` for `lazyWalk`, obtained by averaging `1` and
`15 / 16` via `lazyWalk_form`. -/
theorem lazyWalk_rayleigh (f : Fin (s * s) → ℝ) (hf : ∑ v, f v = 0) :
    ∑ v, f v * lazyWalk s hs f v ≤ (31 / 32 : ℝ) * ∑ v, (f v) ^ 2 := by
  rw [lazyWalk_form]
  linarith only [adjAvg_rayleigh hs f hf]

-- Cauchy–Schwarz for the positive semidefinite form `⟨u, lazyWalk v⟩` via the quadratic
-- discriminant of `a ↦ ⟨a f + g, lazyWalk (a f + g)⟩ ≥ 0`, avoiding an eigenbasis.
private theorem lazyWalk_cauchy (f g : Fin (s * s) → ℝ) :
    (∑ v, f v * lazyWalk s hs g v) ^ 2 ≤
      (∑ v, f v * lazyWalk s hs f v) * ∑ v, g v * lazyWalk s hs g v := by
  let W := lazyWalk s hs
  let B (u v : Fin (s * s) → ℝ) := ∑ i, u i * W v i
  have hsym : B g f = B f g := by
    simpa only [B, W, mul_comm (g _) (lazyWalk s hs f _)] using (lazyWalk_symmetric hs f g).symm
  have h (a : ℝ) : 0 ≤ B f f * (a * a) + (2 * B f g) * a + B g g := by
    have H := lazyWalk_psd hs (fun v ↦ a * f v + g v)
    rw [lazyWalk_affine] at H
    have hterm (v) : (a * f v + g v) * (a * W f v + W g v) =
        (a * a) * (f v * W f v) + a * (f v * W g v) + a * (g v * W f v) + g v * W g v := by
      ring
    change 0 ≤ ∑ v, (a * f v + g v) * (a * W f v + W g v) at H
    simp_rw [hterm] at H
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at H
    change 0 ≤ (a * a) * B f f + a * B f g + a * B g f + B g g at H
    rw [hsym] at H
    linarith
  have hd := discrim_le_zero h
  change (B f g) ^ 2 ≤ B f f * B g g
  unfold discrim at hd
  linarith

/-- One-step L² contraction of `lazyWalk` on mean-zero functions with factor `31 / 32`. -/
theorem lazyWalk_l2 (f : Fin (s * s) → ℝ) (hf : ∑ v, f v = 0) :
    ∑ v, (lazyWalk s hs f v) ^ 2 ≤ (31 / 32 : ℝ) ^ 2 * ∑ v, (f v) ^ 2 := by
  let g := lazyWalk s hs f
  let F := ∑ v, (f v) ^ 2
  let G := ∑ v, (g v) ^ 2
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  change G ≤ (31 / 32 : ℝ) ^ 2 * F
  rcases hG.eq_or_lt with hz | hp
  · rw [← hz]; positivity
  apply le_of_mul_le_mul_right (a := G) (by
    calc
      G * G = (∑ v, f v * lazyWalk s hs g v) ^ 2 := by
        rw [lazyWalk_symmetric]
        change G * G = (∑ v, g v * g v) ^ 2
        simp only [← sq, G]
      _ ≤ _ := lazyWalk_cauchy hs f g
      _ ≤ ((31 / 32) * F) * ((31 / 32) * G) :=
        mul_le_mul (lazyWalk_rayleigh hs f hf)
          (lazyWalk_rayleigh hs g (lazyWalk_mean_zero hs f hf))
          (lazyWalk_psd hs g) (by positivity)
      _ = ((31 / 32) ^ 2 * F) * G := by ring) hp

/-- Iterated `p`-step L² contraction of `lazyWalk` on mean-zero functions:
`‖(lazyWalk)^[p] f‖² ≤ (31 / 32)^(2 * p) * ‖f‖²`. -/
theorem lazyWalk_iterate_l2 (p : ℕ) (f : Fin (s * s) → ℝ) (hf : ∑ v, f v = 0) :
    ∑ v, ((lazyWalk s hs)^[p] f v) ^ 2 ≤ (31 / 32 : ℝ) ^ (2 * p) * ∑ v, (f v) ^ 2 := by
  induction p generalizing f with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply]
    calc
      _ ≤ _ := ih _ (lazyWalk_mean_zero hs f hf)
      _ ≤ (31 / 32 : ℝ) ^ (2 * p) * ((31 / 32) ^ 2 * ∑ v, (f v) ^ 2) :=
        mul_le_mul_of_nonneg_left (lazyWalk_l2 hs f hf) (by positivity)
      _ = _ := by rw [Nat.mul_succ, pow_add]; ring

private theorem digit_mod {i p : ℕ} (hi : i < p) (w : ℕ) :
    w % 16 ^ p / 16 ^ i % 16 = w / 16 ^ i % 16 := by
  rw [← Nat.mod_mul_right_div_self, ← pow_succ,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ hi), pow_succ, Nat.mod_mul_right_div_self]

/-- A length-`p` forward walk depends only on the lowest `p` base-16 nibbles `w % 16 ^ p`. -/
theorem walkNat_mod (s p x w : ℕ) : walkNat s p x (w % 16 ^ p) = walkNat s p x w := by
  apply List.foldl_ext
  intro cur i hi
  rw [digit_mod (List.mem_range.mp (List.mem_reverse.mp hi))]

-- Bijection splitting a length-`p + 1` base-16 word into its first (MSB) nibble and length-`p`
-- suffix.
private def joinWord (p : ℕ) : Fin 16 × Fin (16 ^ p) ≃ Fin (16 ^ (p + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' 16 p).symm)

private theorem joinWord_walk (p : ℕ) (l : Fin 16) (w : Fin (16 ^ p)) (v : Fin (s * s)) :
    walkFin s hs (p + 1) (joinWord p (l, w)).val v =
      walkFin s hs p w.val (stepFin s hs l.val v) := by
  apply Fin.ext
  change walkNat s (p + 1) v.val (w.val + 16 ^ p * l.val) =
    walkNat s p (stepNat s l.val v.val) w.val
  rw [walkNat_succ, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt w.isLt,
    Nat.zero_add, Nat.mod_eq_of_lt l.isLt, ← walkNat_mod s p _ (w.val + 16 ^ p * l.val),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w.isLt]

/-- Expresses the `p`-step lazy walk `(lazyWalk s hs)^[p] f v` as the uniform average of
`f (walkFin s hs p w v)` over all `16 ^ p` length-`p` words (counted with multiplicity). -/
theorem lazyWalk_iterate_words (p : ℕ) (f : Fin (s * s) → ℝ) (v : Fin (s * s)) :
    (lazyWalk s hs)^[p] f v = (∑ w : Fin (16 ^ p), f (walkFin s hs p w.val v)) / (16 : ℝ) ^ p := by
  induction p generalizing v with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, div_one]
    exact (Fintype.sum_unique (fun _ : Fin 1 ↦ f v)).symm
  | succ p ih =>
    rw [Function.iterate_succ_apply', lazyWalk, ← (joinWord p).sum_comp, Fintype.sum_prod_type]
    simp_rw [ih, joinWord_walk, ← Finset.sum_div]
    rw [pow_succ, div_div]

end

end CombinatorialSoundness.SwapSampler

end
