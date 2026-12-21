/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Reentrant

/-!
# Total subroutine calls and their composition

The machine carrier gives an actual successful run on every string.
Extract its value directly from that option using the supplied totality
proof. A subroutine may be called on any computed word, including one
formed by another subroutine. Composing and compiling the resulting
framed computation yields a single program on the original raw input.

* `invoke` obtains the actual clocked answer on computed arguments.
* `PolyTime.composition` combines two total programs in sequence.
-/

@[expose] public section

namespace SpectralSoundness

/-- The actual value printed by a total program under its own clock. -/
def PolyTime.answer (S : PolyTime) (x : List Bool) : List Bool :=
  (runBitRam S.prog x (S.C * (x.length + 1) ^ S.d)).get (by
    obtain ⟨y, h⟩ := S.total x
    rw [h]
    rfl)

/-- Reading the successful option discards no data. -/
theorem PolyTime.answer_eq (S : PolyTime) (x : List Bool) :
    runBitRam S.prog x (S.C * (x.length + 1) ^ S.d) = some (S.answer x) :=
  (Option.some_get _).symm

/-- A successful execution uniquely specifies its word. -/
theorem PolyTime.answer_of_run (S : PolyTime) {x y : List Bool}
    (h : runBitRam S.prog x (S.C * (x.length + 1) ^ S.d) = some y) :
    S.answer x = y :=
  Option.some.inj ((S.answer_eq x).symm.trans h)

namespace Compute.Feasible

/-- Call even a jumping program, returning control to the surrounding program. -/
theorem invoke {I : Type} {x y : I → Bits} (h : Feasible x y) (S : PolyTime) :
    Feasible x (fun i ↦ S.answer (y i)) :=
  h.trans (of_machine S fun i ↦ S.answer_eq (y i))

end Compute.Feasible

/-- Two total programs have a single total implementation of their serial composition. -/
theorem PolyTime.composition (S T : PolyTime) :
    ∃ U : PolyTime, ∀ x : List Bool,
      runBitRam U.prog x (U.C * (x.length + 1) ^ U.d) = some (T.answer (S.answer x)) :=
  (((Compute.Feasible.id (fun x : List Bool ↦ x)).invoke S).invoke T).compile

end SpectralSoundness

end
