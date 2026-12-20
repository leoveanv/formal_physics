/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Codes.CSSCode
public import CombinatorialSoundness.Codes.SingleShotDecoder
public import CombinatorialSoundness.Complexity.BitRAM.PolyTime
public import CombinatorialSoundness.Circuits.CircuitMatrix
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.OfFn

/-!
# Standing family of quantum locally testable codes

This module defines the interface for a family of single-logical-qubit CSS quantum locally testable
codes equipped with uniform linear-size check descriptions, polynomial-time single-shot decoding,
and constant-depth coherent error-suppression circuits.

## Role in the argument

The comparison corollary `combinatorialSoundnessH` includes a good-code hypothesis in two
branches of the Bafna–Nguyen–Zhang target. It uses this interface to state that hypothesis,
not to prove it. The swap sampler reaches the constant cap without a code family, so neither
the main theorem nor the proof of the corollary needs to construct one.

## Mathematical model

A value of `NiceQLTC alpha` packages a strictly increasing sequence of block sizes `1 + r j`,
CSS codes `Q j : CSSCode 1 (r j)` with row and column weights at most `w`, eventually linear
check count, and positive `delta j` relating relative syndrome weight to relative distance
from the check kernel (`test_x`, `test_z`). Two uniform polynomial-time algorithms generate
the checks (`checks_poly`) and compute `fast` (`decode_poly`). The circuits applying `slow`
coherently to the data have common bounds on depth and gate arity (`layers`, `applied`).
The interface does not require an algorithm to generate these circuits.

## Main declarations

- `CombinatorialSoundness.NiceQLTC`: family with polynomial-time decoding and bounded-depth coherent
  error suppression.
-/

@[expose] public section

namespace CombinatorialSoundness

/-- Standing family of `[[1 + r j, 1]]` CSS quantum locally testable codes at strictly increasing
block lengths, with constant check locality `w`, linear check count, local testability
(`test_x`, `test_z`), uniform polynomial-time check generation and decoding (`fast`), and
circuits applying `slow` with uniformly bounded depth and gate arity. On noiseless syndromes
within the decoding radius, `fast` removes the reduced error and `slow` contracts it. -/
structure NiceQLTC (alpha : ℝ) where
  r : ℕ → ℕ
  increasing : StrictMono r
  Q : (j : ℕ) → CSSCode 1 (r j)
  delta : ℕ → ℝ
  alpha_pos : 0 < alpha
  delta_pos : ∀ j, 0 < delta j
  w : ℕ
  lo : ℝ
  hi : ℝ
  lo_pos : 0 < lo
  hi_pos : 0 < hi
  cutoff : ℕ
  -- Linear check count `m = Θ(n)` with uniform family constants `lo`, `hi`, `cutoff`.
  check_count : ∀ j, cutoff ≤ 1 + r j →
    lo * (1 + r j : ℕ) ≤ ((Q j).rx + (Q j).rz : ℕ) ∧
    (((Q j).rx + (Q j).rz : ℕ) : ℝ) ≤ hi * (1 + r j : ℕ)
  nonempty_test : ∀ j, 0 < (Q j).rx + (Q j).rz
  -- Constant row and column weight bound `w` across the entire family.
  x_row : ∀ j (a : Fin (Q j).rx), hammingNorm ((Q j).hx a) ≤ w
  z_row : ∀ j (a : Fin (Q j).rz), hammingNorm ((Q j).hz a) ≤ w
  column : ∀ j (i : Fin (1 + r j)),
    hammingNorm (fun a ↦ (Q j).hx a i) + hammingNorm (fun a ↦ (Q j).hz a i) ≤ w
  -- Local testability for X and Z errors relative to distance from `ker hz` and `ker hx`.
  test_x : ∀ j (e : Fin (1 + r j) → ZMod 2),
    (hammingNorm ((Q j).hz.mulVec e) : ℝ) / ((Q j).rx + (Q j).rz : ℕ) ≥
      delta j *
        Finset.inf'
          (Finset.univ.filter (fun z : Fin (1 + r j) → ZMod 2 ↦ Matrix.mulVec (Q j).hz z = 0))
          (Exists.intro 0 (Finset.mem_filter.mpr
            (And.intro (Finset.mem_univ _) (Matrix.mulVec_zero (Q j).hz))))
          (fun z ↦ hammingNorm (e + z)) / (1 + r j : ℕ)
  test_z : ∀ j (e : Fin (1 + r j) → ZMod 2),
    (hammingNorm ((Q j).hx.mulVec e) : ℝ) / ((Q j).rx + (Q j).rz : ℕ) ≥
      delta j *
        Finset.inf'
          (Finset.univ.filter (fun z : Fin (1 + r j) → ZMod 2 ↦ Matrix.mulVec (Q j).hx z = 0))
          (Exists.intro 0 (Finset.mem_filter.mpr
            (And.intro (Finset.mem_univ _) (Matrix.mulVec_zero (Q j).hx))))
          (fun z ↦ hammingNorm (e + z)) / (1 + r j : ℕ)
  fast : ∀ j, SingleShotDecoder (Q j).hx (Q j).hz alpha (delta j) alpha 0
  slow : ∀ j, SingleShotDecoder (Q j).hx (Q j).hz alpha (delta j) alpha (1/100)
  -- Uniform polynomial-time bit-RAM generation of the binary parity-check matrices.
  checks_poly : ∃ A : PolyTime, ∀ j,
    let inp := List.replicate (1 + r j) true ++ [false]
    runBitRam A.prog inp (A.C * (inp.length + 1) ^ A.d) =
      some ((List.replicate (Q j).rx true ++ [false]) ++
        (List.replicate (Q j).rz true ++ [false]) ++
        (List.replicate (1 + r j) true ++ [false]) ++
        List.flatten (List.ofFn (fun i ↦ List.ofFn (fun l ↦ decide ((Q j).hx i l ≠ 0)))) ++
        List.flatten (List.ofFn (fun i ↦ List.ofFn (fun l ↦ decide ((Q j).hz i l ≠ 0)))))
  -- Uniform polynomial-time bit-RAM realization of the exact single-shot decoder `fast`.
  decode_poly : ∃ A : PolyTime, ∀ j (u : Fin (Q j).rz → ZMod 2) (v : Fin (Q j).rx → ZMod 2),
    let inp := (List.replicate (1 + r j) true ++ [false]) ++
      List.ofFn (fun i ↦ decide (u i ≠ 0)) ++ List.ofFn (fun i ↦ decide (v i ≠ 0))
    runBitRam A.prog inp (A.C * (inp.length + 1) ^ A.d) =
      some (List.ofFn (fun i ↦ decide (((fast j).propose u v).1 i ≠ 0)) ++
        List.ofFn (fun i ↦ decide (((fast j).propose u v).2 i ≠ 0)))
  -- Common depth and gate-arity bounds for the parallel circuits applying `slow`.
  depthCap : ℕ
  localityCap : ℕ
  scratch : ℕ → ℕ
  layers : (j : ℕ) → Fin depthCap →
    List (LocalGate (Fin (1 + r j) ⊕ (Fin (Q j).rz ⊕ (Fin (Q j).rx ⊕ Fin (scratch j)))))
  locality : ∀ j t g, g ∈ layers j t → g.arity ≤ localityCap
  parallel : ∀ j t (a b : Fin (layers j t).length), a ≠ b →
    Disjoint (Finset.univ.map ((layers j t).get a).ports)
      (Finset.univ.map ((layers j t).get b).ports)
  applied : ∀ j (u : Fin (Q j).rz → ZMod 2) (v : Fin (Q j).rx → ZMod 2),
    ∃ work : (Fin (Q j).rz ⊕ (Fin (Q j).rx ⊕ Fin (scratch j)) → Fin 2) → ℂ,
    ∀ (a b : Fin (1 + r j) → Fin 2)
      (z : Fin (Q j).rz ⊕ (Fin (Q j).rx ⊕ Fin (scratch j)) → Fin 2),
      (circuitMatrix (List.ofFn (layers j)).flatten) (Sum.elim a z)
        (Sum.elim b (Sum.elim u (Sum.elim v (fun _ ↦ 0)))) =
      (pauliString (fun i ↦ if ((slow j).propose u v).1 i = 0 then 0 else 1) *
       pauliString (fun i ↦ if ((slow j).propose u v).2 i = 0 then 0 else 3)) a b * work z

end CombinatorialSoundness

end
