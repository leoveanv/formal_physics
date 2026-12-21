/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Data.List.Basic

/-!
# A uniform program interface for bit-string transformations

Three logical stacks hold finite bit strings. Their tops are the left ends
of lists. Looking beyond a stack returns zero. Push, drop and a test cost
one each, including the final test of a loop. The transition relation
certifies a terminating execution within an upper bound. It does not assert
that a program terminates on every initial state.

A word occupies one frame on the first stack. Each bit is preceded by one
and a final zero ends the frame. The two other stacks and the underlying
suffix are arbitrary and have to be preserved. In particular a subroutine
cannot use initialized scratch space that its caller has not supplied.

* `Deck` carries the stacks; `Cmd` and `Run` give the program and its costed semantics.
* `Feasible` requires one framed computation uniformly over the instance family.
-/

@[expose] public section

namespace SpectralSoundness.Compute

/-- A binary word in reading order. -/
abbrev Bits := List Bool

/-- The three data stacks of the register compiler. -/
inductive Slot where
  | main
  | left
  | right
  deriving DecidableEq

/-- Stacks have independent suffixes; no distinguished empty scratch area is needed. -/
structure Deck where
  /-- Main operand stack. -/
  main : Bits
  /-- First temporary stack. -/
  left : Bits
  /-- Second temporary stack. -/
  right : Bits

/-- Contents at a statically specified position. -/
def Deck.get (s : Deck) : Slot → Bits
  | .main => s.main
  | .left => s.left
  | .right => s.right

/-- Replace only the named stack. -/
def Deck.put (s : Deck) (i : Slot) (x : Bits) : Deck :=
  match i with
  | .main => { s with main := x }
  | .left => { s with left := x }
  | .right => { s with right := x }

/-- The empty stack reads as an infinite extension by zeros. -/
def Deck.test (s : Deck) (i : Slot) : Bool := (s.get i).headD false

/-- Push a bit at the top. -/
def Deck.push (s : Deck) (i : Slot) (b : Bool) : Deck := s.put i (b :: s.get i)

/-- Popping an empty stack leaves it empty. -/
def Deck.pop (s : Deck) (i : Slot) : Deck := s.put i (s.get i).tail

/-- A finite program on three stacks. All iteration is explicit. -/
inductive Cmd where
  | skip
  | push (i : Slot) (b : Bool)
  | pop (i : Slot)
  | seq (p q : Cmd)
  | branch (i : Slot) (yes no : Cmd)
  | loop (i : Slot) (body : Cmd)

/-- Successful execution within a specified number of tests and elementary actions. -/
inductive Run : Cmd → Deck → Deck → ℕ → Prop where
  | skip (s) : Run .skip s s 0
  | push (s i b) : Run (.push i b) s (s.push i b) 1
  | pop (s i) : Run (.pop i) s (s.pop i) 1
  | seq {p q s t u k l} : Run p s t k → Run q t u l → Run (.seq p q) s u (k + l)
  | branch {i p q s t k} :
      Run (if s.test i then p else q) s t k → Run (.branch i p q) s t (1 + k)
  | done {i p s} : s.test i = false → Run (.loop i p) s s 1
  | next {i p s t u k l} : s.test i = true → Run p s t k → Run (.loop i p) t u l →
      Run (.loop i p) s u (1 + k + l)
  | weaken {p s t k l} : Run p s t k → k ≤ l → Run p s t l

/-- Self-delimiting frame of a word. Payload zeros have explicit markers. -/
def frame : Bits → Bits
  | [] => [false]
  | b :: bs => true :: b :: frame bs

/-- Pair of words. Only the first needs an inner delimiter. -/
def pack (x y : Bits) : Bits := frame x ++ y

/-- A single operand above untouched stacks. -/
def onTop (x : Bits) (s : Deck) : Deck := { s with main := frame x ++ s.main }

/-- A legal call transforms a frame and preserves every other bit. The charge
is a polynomial in the actual input length, not in the parameter indexing it. -/
def Feasible {I : Type} (x y : I → Bits) : Prop :=
  ∃ (p : Cmd) (K d : ℕ), ∀ (i : I) (s : Deck),
    Run p (onTop (x i) s) (onTop (y i) s) (K * ((x i).length + 1) ^ d)

end SpectralSoundness.Compute

end
