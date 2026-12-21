/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Certified
import SpectralSoundness.Access.CheckProgram
import SpectralSoundness.Access.DecisionProgram
import SpectralSoundness.Access.DenseProgram
import SpectralSoundness.Access.OrbitProgram
import SpectralSoundness.Access.ProductProgram
import SpectralSoundness.Access.SectorProgram

/-!
# Numerical access on the actual compact tape

* `active_consumer` builds the two dense matrices in port order. Each
  color uses an ordered product of computed factors; symmetry uses the
  joint source partition. Both evaluations fetch their own guarded words.
* `numerical_access` combines this computation with the scalar exits,
  the geometry pass and the total simulation of a promised reader.

The statement keeps the locality regime of the amplification theorem.
The numerical subroutines themselves require no lower bound on locality.
-/

public section

namespace SpectralSoundness.Proofs

open Access Compute Generator Input Reduction Polynomial
open scoped Matrix.Norms.L2Operator

/-- A common answer consumer with no access to the reader except through
the responses present on its tape. -/
theorem active_consumer (k Δ : ℕ) {j : ℕ} (hj : 0 < j) :
    Feasible (Served.tape (k := k) (Δ := Δ) (j := j)) (fun s ↦ s.result hj) :=
  consume_blocks (block_process (orbit_process k Δ j)
    (color_process (product_process (factor_process k Δ hj))))

/-- Static reconstruction and numerical access for each compactly generated
check, with every clock charged at original length and requested precision. -/
theorem numerical_access {k Δ j : ℕ} (_hk : 2 ≤ k) (hj : 0 < j) :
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
  numerical_of_served k Δ hj (active_consumer k Δ hj)

end SpectralSoundness.Proofs

end
