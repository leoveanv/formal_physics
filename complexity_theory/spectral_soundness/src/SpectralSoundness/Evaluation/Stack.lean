/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Reduction.LiteralClock

/-!
# Postorder instructions on a binary rational stack

A stack is one bit stream. Each record has two signs and four prefixed magnitudes.
A unary instruction parses one record; a binary instruction parses the right operand
before the left. Underflow or failure to parse a required record stops evaluation.

Each step charges one constructor, its arithmetic or input-reader work, and the
lengths of the records it consumes and produces. This is a priced abstract machine,
not a bit-RAM compiler for template reconstruction or for the stack operations.
-/

@[expose] public section

namespace SpectralSoundness.Reduction.Postfix

open Arithmetic

/-- A literal request, a rational constant, or one arithmetic operation.
There is no instruction to evaluate a whole subtree. -/
inductive Op (α : Type) where
  | fetch (i : α)
  | constant (r : ℚ)
  | add
  | mul
  | neg
  | conj

variable {α : Type}

/-- Emit each operand before the operation that consumes it. -/
def compile : LiteralExpr α → List (Op α)
  | .input i => [.fetch i]
  | .rat r => [.constant r]
  | .add e f => compile e ++ compile f ++ [.add]
  | .mul e f => compile e ++ compile f ++ [.mul]
  | .neg e => compile e ++ [.neg]
  | .conj e => compile e ++ [.conj]

/-- Price a stack write, including the record bits and the instruction itself. -/
def push (s : Priced (List Bool)) (z : Priced RatPair) : Priced (List Bool) :=
  ⟨z.value.word ++ s.value, s.work + z.work + 1 + z.value.word.length⟩

/-- Pop one prefix and charge its canonical word length. Generated records are canonical. -/
def pop (s : Priced (List Bool)) : Option (RatPair × Priced (List Bool)) := do
  let (z, rest) ← RatPair.readWord s.value
  return (z, ⟨rest, s.work + z.word.length⟩)

/-- One instruction, with a separate charge for each occurrence of a query. -/
def step (read : α → Priced RatPair) (s : Priced (List Bool)) :
    Op α → Option (Priced (List Bool))
  | .fetch i =>
    let z := read i
    some (push ⟨s.value, s.work + z.work⟩ (load z.value))
  | .constant r => some (push s (load ⟨r, 0⟩))
  | .neg => do
    let (a, t) ← pop s
    return push t (load ⟨-a.re, -a.im⟩)
  | .conj => do
    let (a, t) ← pop s
    return push t (load ⟨a.re, -a.im⟩)
  | .add => do
    let (b, t) ← pop s
    let (a, u) ← pop t
    return push u (pairAdd a b)
  | .mul => do
    let (b, t) ← pop s
    let (a, u) ← pop t
    return push u (pairMul a b)

/-- Run the list from a specified initial stack and prior charge. -/
def execute (read : α → Priced RatPair) (code : List (Op α)) (s : Priced (List Bool)) :
    Option (Priced (List Bool)) :=
  code.foldlM (step read) s

variable {a q : ℕ}

/-- Enumerate pairs of basis words with row outermost, in the emitter's digit order. -/
def cells (a q : ℕ) : List ((Fin a → Fin q) × (Fin a → Fin q)) :=
  let axis := (List.finRange (q ^ a)).map finFunctionFinEquiv.symm
  axis.flatMap fun i ↦ axis.map fun j ↦ (i, j)

/-- Push cells in reverse order so that the first entry is at the top. -/
def dense (T : MatrixTemplate α (Fin a → Fin q)) : List (Op α) :=
  (cells a q).reverse.flatMap fun ij ↦ compile (T.entry ij.1 ij.2)

/-- The target binary output consists of all rational pairs in forward cell order. -/
def matrixBits (A : Matrix (Fin a → Fin q) (Fin a → Fin q) RatPair) : List Bool :=
  (cells a q).flatMap fun ij ↦ (A ij.1 ij.2).word

end SpectralSoundness.Reduction.Postfix

end
