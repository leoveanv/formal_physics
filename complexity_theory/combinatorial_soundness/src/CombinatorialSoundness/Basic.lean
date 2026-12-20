/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Init

/-!
# CombinatorialSoundness: Core Package Namespace

Root namespace module for the `CombinatorialSoundness` Lean 4 library, which formalizes a
self-contained, unconditional swap-sampler construction proving combinatorial gap
amplification for local Hamiltonians.

## Role in the Argument

This module establishes the package namespace and ensures `Mathlib.Init` is loaded at the
root of the library hierarchy. The full mathematical construction is organized under
submodules covering:

- local Hamiltonian models, projector ensembles, ground energy, and combinatorial energy;
- a clocked bit-RAM complexity carrier and compact Hamiltonian specification/decoding;
- an internal 2D Fourier proof of the degree-8 affine-square expander spectral bound;
- the swap-sampler host graph, reversible binary-field share code, witness recovery, and
  polynomial-time compact check generator;
- the top-level combinatorial gap-amplification theorem achieving exact completeness and
  unconditional combinatorial soundness using only Lean's standard foundational axioms.

The quantitative combinatorial gap-amplification target guarantee was formulated by Bafna,
Nguyen, and Zhang; this library proves it through an independent swap-sampler construction
without external unproved premises or spectral-soundness claims.

## Main Declarations

- `CombinatorialSoundness`: top-level library namespace.
-/

public section

namespace CombinatorialSoundness

end CombinatorialSoundness

end
