/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Branches

/-!
# Certifying the compact numerical protocol

* On active requests the consumer returns the two guarded evaluations of
  one occurrence. The accuracy estimates refer to that same ordered check.
* On scalar requests the printer issues no calls and both matrices are exact.
* `numerical_of_served` combines these branches with geometry and the compiled
  reader protocol, charging all clocks against the explicit input and precision.
-/

public section

namespace SpectralSoundness.Access

open Compute Generator Input Reduction Polynomial
open scoped Matrix.Norms.L2Operator

-- Keep the syntactic values used in the consumer, not merely approximations
-- satisfying the same error bounds.
private theorem served_accuracy {k Δ j : ℕ} (s : Served k Δ j) (hj : 0 < j) :
    let o := packetOutput s.selection.active.canonical hj
    let i := s.index hj
    let p := s.selection.precision
    ∃ A B : Matrix (Local o i) (Local o i) RatPair,
      s.result hj = matrices A B ∧
      ‖A.map RatPair.toComplex - (o.checks.term i).val‖ ≤ dyadicError p ∧
      ‖B.map RatPair.toComplex - (1 - (2 : ℂ) • (o.checks.term i).val)‖ ≤ dyadicError p := by
  intro o i p
  have access := local_access s.selection.active.input hj s.reader s.selection.active.live
  have estimates := (access.2.2.2 i).2.2 p
  exact ⟨_, _, rfl, estimates.1, estimates.2.2.1⟩

-- There is just one ordered check on either scalar exit.
private theorem scalar_accuracy (b : Bool) (p : ℕ) :
    let o := Output.scalar b
    ∀ i : Fin o.count, ∃ A B : Matrix (Local o i) (Local o i) RatPair,
      scalarReply b = matrices A B ∧
      ‖A.map RatPair.toComplex - (o.checks.term i).val‖ ≤ dyadicError p ∧
      ‖B.map RatPair.toComplex - (1 - (2 : ℂ) • (o.checks.term i).val)‖ ≤ dyadicError p := by
  intro o i
  have exact_error {A B : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ} (h : A = B) :
      ‖A - B‖ ≤ dyadicError p := by
    rw [h, sub_self, norm_zero]
    unfold dyadicError
    positivity
  exact ⟨scalarMatrix (if b then 1 else 0), scalarMatrix (if b then -1 else 1), rfl,
    exact_error (scalar_matrices b).1, exact_error (scalar_matrices b).2⟩

/-- From a uniform evaluator on supplied active requests, obtain both static
programs and a complete reader protocol for every generated check. -/
theorem numerical_of_served (k Δ : ℕ) {j : ℕ} (hj : 0 < j)
    (consumer : Feasible (Served.tape (k := k) (Δ := Δ) (j := j)) (fun s ↦ s.result hj)) :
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
                dyadicError p := by
  obtain ⟨geometry, scalar, Q, static⟩ := static_programs k Δ hj
  obtain ⟨ask, finish, pre, post, small⟩ := dispatch_programs hj consumer
  refine ⟨geometry, ask, finish, scalar, Q, static, ?_⟩
  intro Γ reader
  obtain ⟨machine, K, d, run⟩ := protocol ask finish reader.machine
  refine ⟨machine, dictionaryPolynomial k + afterTable k geometry +
    (clock K d).comp (requestSize k Δ j), ?_⟩
  intro n H p t o
  -- Transfer the clock before identifying the output: the index is still
  -- bounded by the original generated count on either branch.
  have trace (i : Fin o.count) (qs : List LiteralQuery)
      (printed : call ask (request p i.val t) = some (queries qs)) :=
    let result := run _ _ printed
    And.intro result.1 (And.intro result.2.1 (total_bound H hj p i geometry K d _ result.2.2))
  unfold o at trace ⊢
  by_cases live : (inputTables H).header.tag = .active
  · rw [active_output H hj live] at trace ⊢
    intro i x
    let a : Active k Δ := ⟨n, Γ, H, live⟩
    let s : Selection k Δ j := ⟨a, p, i.cast (Served.addressCount_eq a hj).symm⟩
    let u : Served k Δ j := ⟨s, reader⟩
    -- The cast changes neither the printed ordinal nor the occurrence evaluated.
    have address : s.index.val = i.val := Fin.val_cast (Served.addressCount_eq a hj).symm i
    have tape : s.tape = x := congrArg (fun r ↦ request p r t) address
    have printed := pre s
    rw [tape] at printed
    obtain ⟨answers, combined, price⟩ := trace i s.demands printed
    -- The ordered response bytes are precisely those supplied to this consumer.
    have replies : batch ((s.demands.map LiteralQuery.encode).map reader.machine.answer) =
        u.replies := by rw [List.map_map]; rfl
    rw [replies] at answers combined price
    have index : u.index hj = i :=
      Fin.ext ((Fin.val_cast (Served.addressCount_eq a hj) s.index).trans address)
    have accuracy := served_accuracy u hj
    dsimp only at accuracy
    rw [index] at accuracy
    obtain ⟨A, B, bits, test, refl⟩ := accuracy
    have result := (post u).trans (congrArg some bits)
    change call finish (supplied u.replies s.tape) = _ at result
    rw [tape] at result
    refine ⟨s.demands, u.replies, A, B, printed, fun h ↦ False.elim (h live),
      valid_demands s, answers, result, combined.trans result, ?_, test, refl⟩
    simpa only [← Nat.add_assoc] using price
  · obtain ⟨b, output, reply⟩ := scalar_output H hj live
    rw [output] at trace ⊢
    intro i x
    obtain ⟨printed, computed⟩ := small Γ n H live p i.val
    obtain ⟨answers, combined, price⟩ := trace i [] printed
    obtain ⟨A, B, bits, test, refl⟩ := scalar_accuracy b p i
    have result := (computed (batch [])).trans (congrArg some (reply.trans bits))
    refine ⟨[], batch [], A, B, printed, fun _ ↦ rfl, ?_, answers, result,
      combined.trans result, ?_, test, refl⟩
    · exact fun _ h ↦ False.elim (List.not_mem_nil h)
    · simpa only [← Nat.add_assoc, List.map_nil] using price

end SpectralSoundness.Access

end
