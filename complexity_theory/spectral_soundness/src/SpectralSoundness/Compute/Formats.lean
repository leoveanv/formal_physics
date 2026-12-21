/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Sparse
public import SpectralSoundness.Compute.Compile
public import SpectralSoundness.Compute.Trace

/-!
# Shared word and table representation

Counts are unary and delimited by a zero. A variable word carries
its unary length. A counted stream of variable words is the external
request and response convention. Internally a table instead carries
one self-delimiting frame per word.

* `sized` frames one external record; `batch` collects the records in order.
* `words` uses the working format for a list of arbitrary payloads.
-/

@[expose] public section

namespace SpectralSoundness.Compute

/-- External length field followed by exactly the stated number of payload bits. -/
def sized (x : Bits) : Bits := tally x.length ++ false :: x

/-- A terminated count and a sequence of length-prefixed unaligned payloads. -/
def batch (xs : List Bits) : Bits := tally xs.length ++ false :: xs.flatMap sized

/-- A table of bit strings, one frame per string. -/
def words (xs : List Bits) : Bits := series id xs

/-- A unary count does not identify two different lengths. -/
theorem tally_injective : Function.Injective tally :=
  fun _ _ h ↦ by simpa only [tally_length] using congrArg List.length h

namespace Feasible

variable {I : Type} {x y : I → Bits} {a b : I → ℕ}

/-- Emit the exact length field and the payload from the same operand. -/
theorem sized_word (h : Feasible x y) : Feasible x (fun i ↦ sized (y i)) :=
  h.length.append (h.cons false)

/-- The bits of a tally directly bound its numerical value. -/
theorem tally_bound (h : Feasible x (fun i ↦ tally (a i))) : Small (width x) a :=
  h.growth.of_le fun _ ↦ le_of_eq (tally_length _).symm

/-- The measured length of binary digits is the binary size. -/
theorem bits_bound (h : Feasible x (fun i ↦ (a i).bits)) :
    Small (width x) (fun i ↦ (a i).size) :=
  h.growth.of_le fun _ ↦ le_of_eq (Nat.size_eq_bits_len _).symm

/-- Compare two unary counters. -/
theorem tally_eq (f : Feasible x (fun i ↦ tally (a i))) (g : Feasible x (fun i ↦ tally (b i))) :
    Feasible x (fun i ↦ [decide (a i = b i)]) :=
  test_eq tally_injective f g

/-- Relabel the operand bits according to a fixed unary truth table. -/
theorem bit_map {f : I → Bool} (flag : Feasible x (fun i ↦ [f i])) (g : Bool → Bits) :
    Feasible x (fun i ↦ g (f i)) :=
  (flag.ite (const _ (g true)) (const _ (g false))).congr fun i ↦ by cases f i <;> rfl

end Feasible

end SpectralSoundness.Compute

end
