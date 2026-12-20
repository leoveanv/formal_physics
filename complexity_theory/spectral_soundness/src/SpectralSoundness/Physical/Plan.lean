/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Packets.Regroup
public import SpectralSoundness.Hamiltonian.IsOrthogonalProjector
public import SpectralSoundness.Hamiltonian.QuditOperator

/-!
# The data needed to specify the packet projectors

The local operators depend on the input rows, their coloring, the number of slots
per source and destination, and the field coordinates. They never depend on deleted
checks, an input energy, or a proposed witness. We separate these finite data from
the proof that the particular walk construction supplies them.

* `Row` records one positive-arity input projector with its ordered padded addresses.
* `Plan` records the slot table, alphabet and row assignments. Its two sum conditions
  give the same number of slots per role in a cloud and in a physical site. They
  say nothing about mixing, missing labels, or the costs of decoding.
-/

@[expose] public section

namespace SpectralSoundness.Physical

/-- An occurrence with distinct ordered input ports. Equal rows can have different indices. -/
structure Row (N : ℕ) where
  /-- The number of input ports, before any sharing takes place. -/
  arity : ℕ
  /-- Scalar occurrences have already been treated. -/
  positive : 0 < arity
  /-- Position of each port on the padded square. -/
  ports : Fin arity ↪ Fin N
  /-- The original local rejection matrix, in port order. -/
  reject : {P : QuditOperator 2 (Fin arity) // IsOrthogonalProjector P}

/-- Finite data for a single packet block. The coloring and support bounds are
checked separately. B is the packet count, g the number of logical row colors. -/
structure Plan (N G B g : ℕ) (F I : Type) where
  /-- Slot multiplicity from the logical source x to the physical site w, per role. -/
  count : Fin N → Fin N → ℕ
  /-- Each source has B slots to receive its B labeled packets. -/
  rowSum : ∀ x, ∑ w, count x w = B
  /-- Every physical site has the same width, including sites of padded sources. -/
  colSum : ∀ w, ∑ x, count x w = B
  /-- Enumerate every field symbol exactly once. -/
  index : F ≃ Fin B
  /-- The two legal field symbols at a qubit readout. -/
  qubit : Fin 2 ↪ F
  /-- Distinct polynomial nodes used also as the role slopes. -/
  slope : Fin (2 * G - 1) ↪ F
  /-- The original occurrences with nonempty support. -/
  row : I → Row N
  /-- Which vertex check performs each logical test. -/
  color : I → Fin g

namespace Plan

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I)

/-- Distinct occurrences with the same color must use disjoint sets of logical wires. -/
def Proper : Prop :=
  ∀ i j, i ≠ j → p.color i = p.color j →
    Disjoint (Set.range (p.row i).ports) (Set.range (p.row j).ports)

/-- Dimension of one physical site in one block, before aligned repetition.
Each role stores B packets of one label and B field symbols. -/
def dimension (_p : Plan N G B g F I) : ℕ := (B * B ^ B) ^ ((2 * G - 1) * B)

/-- All packets of one wire, ordered first by role, then by site and local offset. -/
abbrev Cloud (x : Fin N) := Fin (2 * G - 1) → Packets.CloudSlots p.count x → F × (F → F)

/-- Basis change between the physical sites and the logical wire clouds.
It applies to all words, with no validity or symmetry requirement. -/
def regroup : (Fin N → Fin p.dimension) ≃ ((x : Fin N) → p.Cloud x) :=
  Packets.regroupEquiv p.count p.colSum p.index (2 * G - 1)

end Plan

end SpectralSoundness.Physical

end
