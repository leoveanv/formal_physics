/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Geometry
public import SpectralSoundness.Access.Budget
public import SpectralSoundness.Evaluation.Scalar

/-!
# Dispatching geometry and scalar requests

The first gamma field of the emitted tape determines the branch. Both
scalar branches have the same geometry, but different dense answers.
On an active tape invoke the geometry program built from integer graph
counts. Neither program needs a literal reader. The interpretation and
both executions refer to the same emitted compact description.

* `active_output` and `scalar_output` identify the two forms of generated output.
* `static_programs` supplies the geometry and scalar programs before any reader choice.
-/

public section

namespace SpectralSoundness.Access

open Generator Compute Input Complexity Polynomial

/-- A compact header can be inspected without expanding any count. -/
theorem tag_bits {I : Type} {x : I → Bits} {t : I → InputTables}
    (h : Feasible x (fun i ↦ (t i).encode)) :
    Feasible x (fun i ↦ (t i).header.tag.code.bits) := by
  let rest (s : InputTables) := gammaEncode s.header.n ++ gammaEncode s.header.M ++
    gammaEncode s.header.scalarOne.toNat ++ blockBits (s.active.map fun w ↦ [w]) ++
    blockBits s.rows
  have eq (i : I) : (t i).encode = gammaEncode (t i).header.tag.code ++ rest (t i) := by
    simp only [InputTables.encode, TableHeader.encode, rest, List.append_assoc]
  exact (h.congr eq).gamma_split.fst

/-- The active tag is code two. The computation compares actual header bits. -/
theorem active_test {I : Type} {x : I → Bits} {t : I → InputTables}
    (h : Feasible x (fun i ↦ (t i).encode)) :
    Feasible x (fun i ↦ [decide ((t i).header.tag = .active)]) := by
  refine ((tag_bits h).bits_eq (Feasible.const x (2 : ℕ).bits)).congr ?_
  intro i
  cases (t i).header.tag <;> rfl

variable {Γ : LocalLiteralLanguage} {k Δ n j : ℕ} (H : InputHamiltonianSpec Γ k Δ n)
    (hj : 0 < j)

/-- Identify the active output without changing its dependent occurrence type. -/
theorem active_output (live : (inputTables H).header.tag = .active) :
    generated H hj = packetOutput (canonicalInput H) hj := by
  obtain ⟨clear, pos⟩ := (inputTables_tag_active_iff H).mp live
  rw [generated, clear, ite_eq_right (by decide : false ≠ true), ite_eq_right pos.ne']

/-- The branch determined by a scalar tag has just one test and unit price. -/
theorem scalar_output (small : (inputTables H).header.tag ≠ .active) :
    ∃ b, generated H hj = Output.scalar b ∧
      scalarResponse (inputTables H).header.tag = scalarReply b := by
  obtain ⟨b, part, bits⟩ := scalar_interpret Γ k Δ hj (inputTables H) small
  rw [interpret_inputTables] at part
  exact ⟨b, Part.some_injective part, bits⟩

private noncomputable def unaryGeometry : Bits := metadata (Output.scalar false) 1 (fun _ ↦ 1)

private theorem dispatch_geometry (active : PolyTime) :
    ∃ g : PolyTime, ∀ t : InputTables, call g t.encode =
      some (if t.header.tag = .active then active.answer t.encode else unaryGeometry) :=
  ((active_test (t := fun t ↦ t) (Feasible.id InputTables.encode)).select
    ((Feasible.id _).invoke active) (.const _ unaryGeometry)).compile

/-- The full geometry and scalar programs precede all language parameters.
Clock charging uses the actual output length of the dictionary compiler. -/
theorem static_programs (k Δ : ℕ) {j : ℕ} (hj : 0 < j) :
    ∃ (g scalar : PolyTime) (Q : ℕ[X]),
      ∀ (Γ : LocalLiteralLanguage) (n : ℕ) (H : InputHamiltonianSpec Γ k Δ n),
        let t := inputTables H
        let o := generated H hj
        call (tableCompiler k) (encodeInput H) = some t.encode ∧
        interpret Γ k Δ hj t = Part.some o ∧
        call scalar t.encode = some (scalarResponse t.header.tag) ∧
        ∃ (den : ℕ) (num : Fin o.count → ℕ), 0 < den ∧
          (∀ i, o.checks.weight i = (num i : ℝ) / den) ∧
          call g t.encode = some (metadata o den num) ∧
          dictionaryClock k (encodeInput H).length + charge g t.encode +
            charge scalar t.encode ≤ Q.eval (encodeInput H).length := by
  obtain ⟨active, correct⟩ := active_geometry k Δ hj
  obtain ⟨g, run⟩ := dispatch_geometry active
  obtain ⟨scalar, reply⟩ := scalar_dispatch
  obtain ⟨_, values⟩ := reply k
  refine ⟨g, scalar, dictionaryPolynomial k + afterTable k g + afterTable k scalar, ?_⟩
  intro Γ n H t o
  refine ⟨tableCompiler_output H, interpret_inputTables H hj, (values Γ Δ n H).2.1, ?_⟩
  unfold o
  rw [run]
  by_cases live : t.header.tag = .active
  · rw [active_output H hj live, ite_eq_left live]
    let a : Active k Δ := ⟨n, Γ, H, live⟩
    obtain ⟨d, p, pos, exact_price, ans⟩ := correct a
    exact ⟨d, p, pos, exact_price, congrArg some (active.answer_of_run ans),
      static_bound H g scalar⟩
  · obtain ⟨b, eq, _⟩ := scalar_output H hj live
    rw [eq, ite_eq_right live]
    refine ⟨1, fun _ ↦ 1, Nat.one_pos, ?_, ?_, static_bound H g scalar⟩
    · intro i
      change (1 : ℝ) = (↑(1 : ℕ) : ℝ) / (↑(1 : ℕ) : ℝ)
      simp
    · cases b <;> rfl

end SpectralSoundness.Access

end
