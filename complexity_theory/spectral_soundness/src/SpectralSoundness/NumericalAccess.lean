/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
public import SpectralSoundness.Access.Interface
public import SpectralSoundness.Generator.LinearInput
public import SpectralSoundness.Evaluation.Scalar
import SpectralSoundness.Proofs.NumericalAccess

/-!
# Physical access to the compact output

The request contains only the check index, precision and the compact
description. It gives no unary padding for compressed scalar counts.
A first program reads the ordered ports and exact prices. A second
prints the queries to input literals. The answer consumer has no reader
parameter. With an actual input reader a single compiled program returns
the same dense answers on the unpadded request.

Bounds include the original table compiler. Both matrices have fixed
precision guards. The scalar tags need no input entry reader.
-/

public section

namespace SpectralSoundness

open Access Generator Input Reduction Polynomial
open scoped Matrix.Norms.L2Operator

/-- Recover ordered sites, rational weights and both numerical matrices at
the actual output indices. The machine returning the matrices uses the same
compact bits and has the same answers as the explicit reader protocol. -/
theorem numerical_access {k Δ j : ℕ} (hk : 2 ≤ k) (hj : 0 < j) :
    ∃ (geometry ask finish scalar : PolyTime) (Q : ℕ[X]),
      (∀ (Γ : LocalLiteralLanguage) (n : ℕ) (H : InputHamiltonianSpec Γ k Δ n),
        let t := inputTables H
        let o := generated H hj
        call (tableCompiler k) (encodeInput H) = some t.encode ∧
        interpret Γ k Δ hj t = Part.some o ∧
        call scalar t.encode = some (scalarResponse t.header.tag) ∧
        ∃ (den : ℕ) (num : Fin o.count → ℕ), 0 < den ∧
          (∀ i, o.checks.weight i = (num i : ℝ) / den) ∧
          call geometry t.encode = some (metadata o den num) ∧
          dictionaryClock k (encodeInput H).length + charge geometry t.encode +
            charge scalar t.encode ≤ Q.eval (encodeInput H).length) ∧
      ∀ (Γ : LocalLiteralLanguage) (reader : Γ.Reader k),
        ∃ (machine : PolyTime) (P : ℕ[X]), ∀ (n : ℕ) (H : InputHamiltonianSpec Γ k Δ n)
          (p : ℕ),
          let t := inputTables H
          let o := generated H hj
          ∀ i : Fin o.count,
            let x := request p i.val t
            ∃ (qs : List LiteralQuery) (ans : List Bool)
              (A B : Matrix (Local o i) (Local o i) RatPair),
              call ask x = some (queries qs) ∧
              (t.header.tag ≠ .active → qs = []) ∧
              (∀ q ∈ qs, 0 < q.arity ∧ q.arity ≤ k ∧ Γ.accepts q.arity q.word ∧
                (∃ r, (H.arity r).val = q.arity ∧ H.word r = q.word) ∧
                (q.precision = p + packetGuard k Δ j ∨
                  q.precision = p + packetReflectionGuard k Δ j)) ∧
              responses reader.machine qs = some ans ∧
              call finish (supplied ans x) = some (matrices A B) ∧
              call machine x = some (matrices A B) ∧
              dictionaryClock k (encodeInput H).length + charge geometry t.encode +
                charge ask x + (qs.map fun q ↦ charge reader.machine q.encode).sum +
                charge finish (supplied ans x) + charge machine x ≤
                  P.eval ((encodeInput H).length + p) ∧
              ‖A.map RatPair.toComplex - (o.checks.term i).val‖ ≤ dyadicError p ∧
              ‖B.map RatPair.toComplex - (1 - (2 : ℂ) • (o.checks.term i).val)‖ ≤
                dyadicError p :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpectralSoundness.Proofs.numerical_access hk hj
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpectralSoundness

end
-- FROZEN_ANCHOR_SUFFIX_END
