/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Hamiltonian.QuditOperator
public import SpectralSoundness.Hamiltonian.IsOrthogonalProjector

/-!
# Exact meanings of local projector words

The generator rearranges addresses and copies literal words. It need not decide whether
arbitrary words encode projectors, or synthesize the matrix denoted by one. The input
promise gives a meaning to each positive-arity word used by the instance. Scalar rows
instead have a canonical one-bit representation.

* `LocalLiteralLanguage` separates mathematical denotation from the cost of evaluating
  entries. No numerical evaluation bound follows from denotation alone.
-/

@[expose] public section

namespace SpectralSoundness

/-- A fixed presentation of positive-arity projector literals. The domain predicate
is a promise on input occurrences, not an extra oracle supplied to the reduction. -/
structure LocalLiteralLanguage where
  /-- Admissibility of a word at the indicated arity. -/
  accepts : ℕ → List Bool → Prop
  /-- Exact orthogonal rejection projector of an admissible positive-arity word. -/
  denote (a : ℕ) (w : List Bool) (ha : 0 < a) (hw : accepts a w) :
    {P : QuditOperator 2 (Fin a) // IsOrthogonalProjector P}

end SpectralSoundness

end
