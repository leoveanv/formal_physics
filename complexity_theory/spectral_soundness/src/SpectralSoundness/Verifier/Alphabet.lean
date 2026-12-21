/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Hamiltonian.EmbedOperator
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Elementary verifier gates

The alphabet is fixed independently of verifier size. The first port is the
first control of a controlled gate. The target is last. Matrices use output
assignments for rows and input assignments for columns. An idle step has
no work ports, so its work matrix has a single entry.

All six non-idle gates have exact algebraic entries. The phase gate has
diagonal entries one and the eighth root with positive real and imaginary parts.
-/

@[expose] public section

namespace SpectralSoundness.Verifier

/-- Gate symbols, including an explicit identity on the empty work register. -/
inductive Gate where
  | idle
  | hadamard
  | phase
  | flip
  | controlled
  | toffoli
  | swap
  deriving DecidableEq

namespace Gate

/-- Identifier used in the classical program printing the verifier. -/
def code : Gate → ℕ
  | idle => 0
  | hadamard => 1
  | phase => 2
  | flip => 3
  | controlled => 4
  | toffoli => 5
  | swap => 6

/-- Ordered work-port count. A wire cannot occupy two ports of a gate. -/
def arity : Gate → ℕ
  | idle => 0
  | hadamard | phase | flip => 1
  | controlled | swap => 2
  | toffoli => 3

/-- Matrix carrying each input basis assignment to the specified output. -/
def classicalGate {m : ℕ} (f : (Fin m → Fin 2) → Fin m → Fin 2) :
    QuditOperator 2 (Fin m) :=
  Matrix.of fun z w ↦ if z = f w then 1 else 0

/-- Flip the target precisely when the control bit is one. -/
def controlledAction (z : Fin 2 → Fin 2) (i : Fin 2) : Fin 2 :=
  if i = 1 then z 1 + z 0 else z i

/-- The two-control gate changes only the third port. -/
def toffoliAction (z : Fin 3 → Fin 2) (i : Fin 3) : Fin 2 :=
  if i = 2 then z 2 + z 0 * z 1 else z i

/-- A fresh routing step exchanges both ports, without resetting either one. -/
def swapAction (z : Fin 2 → Fin 2) (i : Fin 2) : Fin 2 :=
  if i = 0 then z 1 else z 0

/-- The positive inverse square root in the one-qubit gates. -/
noncomputable def scale : ℂ := (Real.sqrt 2 : ℂ)⁻¹

/-- The elementary matrix, before insertion into the larger work register. -/
noncomputable def matrix : (g : Gate) → QuditOperator 2 (Fin g.arity)
  | idle => 1
  | hadamard => Matrix.of fun (z w : Fin 1 → Fin 2) ↦
      if z 0 = 1 ∧ w 0 = 1 then -scale else scale
  | phase => Matrix.of fun (z w : Fin 1 → Fin 2) ↦
      if z = w then (if z 0 = 0 then 1 else (1 + Complex.I) * scale) else 0
  | flip => classicalGate fun z i ↦ z i + 1
  | controlled => classicalGate controlledAction
  | toffoli => classicalGate toffoliAction
  | swap => classicalGate swapAction

end Gate

/-- One elementary step with its ordered injection into a finite work register. -/
structure Step (d : ℕ) where
  /-- Symbol from the fixed alphabet. -/
  gate : Gate
  /-- Ordered distinct operand locations. -/
  ports : Fin gate.arity ↪ Fin d

/-- The operator of a step acts by the identity outside its declared ports. -/
noncomputable def Step.matrix {d : ℕ} (g : Step d) : QuditOperator 2 (Fin d) :=
  embedOperator g.ports g.gate.matrix

end SpectralSoundness.Verifier

end
