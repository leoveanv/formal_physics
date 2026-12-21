/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Demands
public import SpectralSoundness.Generator.Access

/-!
# The data of a successful numerical request

A reader fixes an answer on every request. Its code and the semantic
instance index accuracy estimates in a proof; neither is an input to
the answer consumer. That consumer sees only the retained request and
the delimited binary responses. The target consists of the two matrices
from the actual positional arithmetic program with their respective guards.

* `Served.tape` supplies only the framed responses and original request.
* `Served.index` and `Served.result` specify the occurrence and both required answers.
-/

@[expose] public section

namespace SpectralSoundness.Access

open Generator Compute Input Reduction

/-- An active query with a promised reader, used to index the family of
inputs on which the uniform answer consumer must be correct. -/
structure Served (k Δ j : ℕ) where
  /-- Index, requested precision and indexing instance. -/
  selection : Selection k Δ j
  /-- One original reader for all entries of the instance. -/
  reader : selection.active.language.Reader k

namespace Served

variable {k Δ j : ℕ} (a : Served k Δ j)

/-- Each response is the actual output at the reader's clock. -/
def answer (q : LiteralQuery) : Bits := a.reader.machine.answer q.encode

/-- The responses have the same ordering as the two ordered lists of demands. -/
def replies : Bits := batch (a.selection.demands.map a.answer)

/-- The only argument tape made available to the uniform postprocessor. -/
def tape : Bits := supplied a.replies a.selection.tape

/-- Packaging changes the alphabet, not the number of ordered checks. -/
theorem addressCount_eq (b : Active k Δ) (hj : 0 < j) :
    addressCount b j = (packetOutput b.canonical hj).count := by
  dsimp only [addressCount, packetOutput, amplify, repeatedOutput]

/-- The number of the physical occurrence expressed at the dependent output type. -/
noncomputable def index (hj : 0 < j) : Fin (packetOutput a.selection.active.canonical hj).count :=
  a.selection.index.cast (addressCount_eq _ hj)

/-- Target dense records from the actual cached syntax, not the exact projector's
entries rounded by an external procedure. -/
noncomputable def result (hj : 0 < j) : Bits :=
  let K := a.selection.active.canonical
  let T := (symbolicRun K hj (a.index hj)).value
  let p := a.selection.precision
  let r := readLiteral K a.reader.toEvaluator (p + packetGuard k Δ j)
  let s := readLiteral K a.reader.toEvaluator (p + packetReflectionGuard k Δ j)
  matrices (T.run r).value (T.reflection.run s).value

end Served

end SpectralSoundness.Access

end
