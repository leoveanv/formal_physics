/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Evaluation.Stack
public import SpectralSoundness.Generator.Interpret
public import SpectralSoundness.Physical.LocalAccuracy
public import SpectralSoundness.Physical.Evaluation

/-!
# Binary interface for accessing the compact Hamiltonian

A table can compress a long sequence of zero checks. The request supplies
neither the original rows nor padding to compensate for this compression.
It contains only the requested precision, a check index and the emitted
tables. Access does not iterate over the omitted scalar occurrences.

A numerical reply is the dense rational projector approximation followed
by the dense rational reflection approximation on the same ordered ports.
Each entry uses the self-delimiting rational-pair encoding. A separate
geometry pass reports every price on one integer grid before any reader
is chosen.
-/

@[expose] public section

namespace SpectralSoundness.Access

open Generator Complexity Reduction

/-- The actual clock of the supplied bit machine on a raw argument. -/
def charge (S : PolyTime) (x : List Bool) : ℕ := S.C * (x.length + 1) ^ S.d

/-- Executing the actual instruction list; exhaustion is not a successful output. -/
def call (S : PolyTime) (x : List Bool) : Option (List Bool) :=
  runBitRam S.prog x (charge S x)

/-- A zero-based occurrence number and precision in front of the compact bits. -/
def request (p i : ℕ) (t : InputTables) : List Bool :=
  LiteralQuery.unary i ++ LiteralQuery.unary p ++ t.encode

/-- List the shape, then for each occurrence its arity, ports in order, and numerator.
The denominator is shared; no comparison of real numbers is part of this format. -/
def metadata (o : Output) (den : ℕ) (num : Fin o.count → ℕ) : List Bool :=
  gammaEncode o.sites ++ gammaEncode o.dim ++ gammaEncode o.count ++ gammaEncode den ++
    (List.ofFn fun i : Fin o.count ↦
      encodeFrame gammaEncode (List.ofFn fun j ↦ (o.checks.layout.wires i j).val) ++
        gammaEncode (num i)).flatten

/-- The exact local shape from the interpreted ensemble at the requested index. -/
abbrev Local (o : Output) (i : Fin o.count) :=
  Fin (o.checks.arity i).val → Fin o.dim

/-- Two consecutive dense rational matrices, in the same order as scalar replies. -/
def matrices {a q : ℕ} (A B : Matrix (Fin a → Fin q) (Fin a → Fin q) RatPair) : List Bool :=
  Postfix.matrixBits A ++ Postfix.matrixBits B

/-- Ordered queries are individually prefixed by their bit length. -/
def queries (qs : List LiteralQuery) : List Bool :=
  LiteralQuery.unary qs.length ++ qs.flatMap fun q ↦
    LiteralQuery.unary q.encode.length ++ q.encode

/-- Each query calls the promised reader under its own clock. Each response
is delimited by its actual length, without interpreting a failed call as zero. -/
def responses (S : PolyTime) (qs : List LiteralQuery) : Option (List Bool) := do
  let values ← qs.mapM fun q ↦ call S q.encode
  return LiteralQuery.unary values.length ++ values.flatMap fun v ↦ LiteralQuery.unary v.length ++ v

/-- The interpreter sees the answers and request but not the reader's code. -/
def supplied (answers input : List Bool) : List Bool :=
  LiteralQuery.unary answers.length ++ answers ++ input

end SpectralSoundness.Access

end
