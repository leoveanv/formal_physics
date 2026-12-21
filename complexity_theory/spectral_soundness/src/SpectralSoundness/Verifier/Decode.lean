/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Bits
import SpectralSoundness.Compute.Bounded
import SpectralSoundness.Compute.Decode
import SpectralSoundness.Compute.Query

/-!
# Reading a printed verifier circuit

The printer emits terminated unary fields, with no separators between gates. The gate
identifier fixes the number of wire addresses, and the gate count fixes the length of
the outer stream. Both levels can thus be read without looking past the last field.

* `Circuit.input_bound` charges all wires, gates and operand occurrences to the input.
* `Circuit.encode_injective` recovers the ordered wire embeddings and every header field.
* `Circuit.decode_feasible` realizes the conversion to framed working records by one
  polynomially clocked program, independent of the register width.
-/

public section

namespace SpectralSoundness.Verifier

open Compute History Reduction.LiteralQuery

variable {d : ℕ}

-- All ports of a step occur in the same order in the source and working representations.
private theorem step_fields (g : Step d) :
    g.encode = unary g.gate.code ++ (Timeline.workPorts g).flatMap unary := by
  rw [Step.encode, Timeline.workPorts, List.flatMap_def, List.map_ofFn]
  rfl

-- The zero terminator pays for an operand even when its address is zero.
private theorem ports_bound (ps : List ℕ) : ps.length ≤ (ps.flatMap unary).length := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    rw [List.flatMap_cons, List.length_cons, List.length_append, Nat.add_comm _ 1]
    exact Nat.add_le_add (by simp [unary]) ih

-- Retain multiplicity when a wire occurs in several steps.
private theorem operands_bound (gs : List (Step d)) :
    operands gs ≤ (gs.flatMap Step.encode).length := by
  induction gs with
  | nil => exact le_rfl
  | cons g gs ih =>
    rw [List.flatMap_cons, List.length_append, step_fields, List.length_append]
    refine Nat.add_le_add (Nat.le_add_left_of_le ?_) ih
    simpa only [Timeline.workPorts, List.length_ofFn] using ports_bound (Timeline.workPorts g)

/-- The printed width and gate count pay for the register and the list separately
from the unary address of every operand occurrence. -/
theorem Circuit.input_bound (V : Circuit) :
    V.wires + V.gates.length + operands V.gates ≤ V.encode.length := by
  have ports := operands_bound V.gates
  simp only [Circuit.encode, unary, List.length_append, List.length_replicate,
    List.length_singleton]
  omega

-- The gate identifier will determine the boundary between two consecutive port lists.
private theorem tag_injective : Function.Injective Gate.code := by
  intro g h
  cases g <;> cases h <;> decide

-- Keep the suffix in the uniqueness statement, since each field has variable length.
private theorem count_inj {m n : ℕ} {u v : Bits}
    (h : unary m ++ u = unary n ++ v) : m = n ∧ u = v := by
  simpa only [readUnary_append, Option.some.injEq, Prod.mk.injEq] using congrArg readUnary h

-- The same argument applies to a gate's operands and to the outer gate stream.
private theorem stream_inj {A : Type} {e : A → Bits}
    (one : ∀ {a b : A} {u v : Bits}, e a ++ u = e b ++ v → a = b ∧ u = v)
    {xs ys : List A} {u v : Bits} (len : xs.length = ys.length)
    (h : xs.flatMap e ++ u = ys.flatMap e ++ v) : xs = ys ∧ u = v := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp len.symm
    exact ⟨rfl, h⟩
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨rfl, tail⟩ := one h
      obtain ⟨rfl, rfl⟩ := ih (Nat.succ.inj len) tail
      exact ⟨rfl, rfl⟩

-- Knowing the symbol identifies both the port count and the domain of the embedding.
private theorem step_inj {g h : Step d} {u v : Bits} (eq : g.encode ++ u = h.encode ++ v) :
    g = h ∧ u = v := by
  obtain ⟨a, p⟩ := g
  obtain ⟨b, q⟩ := h
  rw [step_fields, step_fields, List.append_assoc, List.append_assoc] at eq
  obtain ⟨tag, rest⟩ := count_inj eq
  obtain rfl : a = b := tag_injective tag
  obtain ⟨ports, tail⟩ := stream_inj count_inj
    (by simp only [Timeline.workPorts, List.length_ofFn]) rest
  have hp : p = q := Function.Embedding.ext fun i ↦
    Fin.ext (congrFun (List.ofFn_injective ports) i)
  exact ⟨by rw [hp], tail⟩

/-- No two verifier circuits give the same input to the classical transformation. -/
theorem Circuit.encode_injective : Function.Injective Circuit.encode := by
  rintro ⟨d, w, fit, i, gs⟩ ⟨d', w', fit', j, hs⟩ h
  simp only [Circuit.encode, List.append_assoc] at h
  obtain ⟨rfl, witness⟩ := count_inj h
  obtain ⟨rfl, output⟩ := count_inj witness
  obtain ⟨out, count⟩ := count_inj output
  obtain rfl := Fin.ext out
  obtain ⟨len, body⟩ := count_inj count
  obtain ⟨rfl, _⟩ := stream_inj step_inj (u := []) (v := []) len (by rw [body])
  rfl

-- Dispatch on the actual unary identifier, never on a free arity parameter.
private theorem read_arity {I : Type} {x : I → Bits} {g : I → Gate}
    (h : Feasible x (fun i ↦ tally (g i).code)) : Feasible x (fun i ↦ tally (g i).arity) := by
  refine Feasible.bounded (f := g) h (tally_injective.comp tag_injective)
    [.idle, .hadamard, .phase, .flip, .controlled, .toffoli, .swap] ?_ ?_
  · intro i
    cases g i <;> decide
  · intro a _
    exact (Feasible.const _ (tally a.arity)).congr fun i ↦ by rw [i.property]

private theorem read_port :
    Feasible (fun v : ℕ × Bits ↦ unary v.1 ++ v.2) (fun v ↦ pack (tally v.1) v.2) := by
  have tape := Feasible.id (fun v : ℕ × Bits ↦ unary v.1 ++ v.2)
  exact tape.count_prefix.pair tape.after_count

-- The bound on a wire index is carried only by the proof index, not by the program.
private abbrev AnyStep := (n : ℕ) × Step n

-- Leave the next gate's identifier untouched, including after a zero-port idle step.
private theorem read_step :
    Feasible (fun v : AnyStep × Bits ↦ v.1.2.encode ++ v.2)
      (fun v ↦ pack v.1.2.bits v.2) := by
  let tag (v : AnyStep × Bits) := v.1.2.gate
  let ports (v : AnyStep × Bits) := Timeline.workPorts v.1.2
  have tape : Feasible (fun v : AnyStep × Bits ↦ v.1.2.encode ++ v.2)
      (fun v ↦ unary (tag v).code ++ ((ports v).flatMap unary ++ v.2)) := by
    refine (Feasible.id _).congr fun v ↦ ?_
    rw [step_fields, List.append_assoc]
  have count := read_arity tape.count_prefix
  have fields := Feasible.decode_many (xs := ports) read_port
    (count.congr fun v ↦ by simp only [ports, Timeline.workPorts, List.length_ofFn, tag])
    tape.after_count
  exact (tape.count_prefix.pair fields.fst).pair fields.snd

-- The supplied gate count pays for all iterations, independently of the width.
private theorem read_gates {x : Circuit → Bits}
    (h : Feasible x (fun V ↦ unary V.gates.length ++ V.gates.flatMap Step.encode)) :
    Feasible x (fun V ↦ stepBits V.gates) := by
  let steps (V : Circuit) := V.gates.map fun g ↦ (⟨V.wires, g⟩ : AnyStep)
  have fields := Feasible.decode_many (xs := steps) (y := fun _ ↦ [])
    (e := fun g ↦ g.2.encode) (out := fun g ↦ g.2.bits) read_step
    (h.count_prefix.congr fun V ↦ by simp only [steps, List.length_map])
    (h.after_count.congr fun V ↦ by simp only [steps, List.flatMap_map, List.append_nil])
  exact fields.fst.congr fun V ↦ by simp only [steps, stepBits, series, List.flatMap_map]

/-- A single clocked program converts all printed circuits to the framed representation
used by the classical circuit compiler. -/
theorem Circuit.decode_feasible : Feasible Circuit.encode Circuit.bits := by
  have wires : Feasible Circuit.encode (fun V ↦ unary V.wires ++ (unary V.witness ++
      (unary V.output.val ++ (unary V.gates.length ++ V.gates.flatMap Step.encode)))) :=
    (Feasible.id _).congr fun V ↦ by simp only [Circuit.encode, List.append_assoc]
  have witness := wires.after_count
  have output := witness.after_count
  exact wires.count_prefix.pair (witness.count_prefix.pair
    (output.count_prefix.pair (read_gates output.after_count)))

end SpectralSoundness.Verifier

end
