/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.History.Catalog

/-!
# Ordered unary-history occurrences

The work register is followed by the T physical clock bits. The four
families are format, propagation, initialization and terminal checks.
The family index, rather than a matrix or a list of ports, distinguishes
occurrences. Initialization number i is tested at time i, in the idle
prefix. Site indices below are zero based.

The declarations describe the list before padding. Every printed address
is already a valid index in that register, so the final extension adds
no ports to the list.

* `Timeline` and `Occurrence` specify the circuit and its local checks.
* `label` and `ports` determine their data; `Sparse` limits actual work-wire use.
-/

@[expose] public section

namespace SpectralSoundness.History

open Verifier

/-- A work circuit with enough time indices for the separate input tests.
The idle and incidence properties are proved separately for the routed circuit. -/
structure Timeline (D T L : ℕ) where
  /-- There is a last clock bit at which to read the output. -/
  positive : 0 < T
  /-- Initialization checks use a subset of the nonterminal times. -/
  fits : L ≤ T
  /-- One work operation at every propagation step. -/
  gates : Fin T → Step D
  /-- Distinct work wires required to start at zero. -/
  init : Fin L ↪ Fin D
  /-- The actual location after the final routing swaps. -/
  output : Fin D

/-- Indices for the four families, retaining all occurrences. -/
abbrev Occurrence (T L : ℕ) := Fin (T - 1) ⊕ Fin T ⊕ Fin L ⊕ Unit

namespace Timeline

variable {D T L : ℕ} (C : Timeline D T L)

/-- Include the actual wire addresses in the work register before the clock. -/
def workPorts (g : Step D) : List ℕ :=
  List.ofFn fun i ↦ (g.ports i).val

/-- The order on the clock part agrees with the center-first pattern of the gate. -/
def edgePorts (D T j : ℕ) : List ℕ :=
  [D + j] ++ (if 0 < j then [D + (j - 1)] else []) ++
    (if j + 1 < T then [D + (j + 1)] else [])

/-- The changing bit is read only at propagation. At an initialization cut j,
the neighboring clock bits are j minus one when present, then j. -/
def inputPorts (D j w : ℕ) : List ℕ :=
  [w] ++ (if 0 < j then [D + (j - 1)] else []) ++ [D + j]

/-- The literal names do not depend on unused work addresses. -/
def label : Occurrence T L → Label
  | .inl _ => .format
  | .inr (.inl j) => .propagate (C.gates j).gate (decide (0 < j.val)) (decide (j.val + 1 < T))
  | .inr (.inr (.inl i)) => .initializeAt (decide (0 < i.val))
  | .inr (.inr (.inr _)) => .terminal

/-- The port lists before embedding and padding. No virtual sentinel is printed. -/
def ports : Occurrence T L → List ℕ
  | .inl j => [D + j.val, D + (j.val + 1)]
  | .inr (.inl j) => workPorts (C.gates j) ++ edgePorts D T j.val
  | .inr (.inr (.inl i)) => inputPorts D i.val (C.init i).val
  | .inr (.inr (.inr _)) => [C.output.val, D + (T - 1)]

/-- Work incidence counts gate positions, including physical swaps but not final
or initialization tests, which are charged separately. -/
def Sparse : Prop :=
  ∀ w : Fin D, (Finset.univ.filter fun i : Fin T ↦ w.val ∈ workPorts (C.gates i)).card ≤ 3

/-- Every input test takes place before any nontrivial work operation. -/
def Idle : Prop := ∀ j : Fin T, j.val < L → (C.gates j).gate = .idle

/-- The clock index at which each distinct initialization check is performed. -/
def times (T L : ℕ) (fits : L ≤ T) : Fin L ↪ Fin (T + 1) :=
  Fin.castLEEmb (Nat.le_succ_of_le fits)

/-- Slicing the full amplitudes at each clock word retains all illegal words. -/
def slices (v : Work (D + T) → ℂ) : Slices T D := fun z w ↦ v (Fin.append w z)

end Timeline

end SpectralSoundness.History

end
