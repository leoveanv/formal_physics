/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Projection
public import SpectralSoundness.Physical.Logical
public import SpectralSoundness.Packets.Activation
public import SpectralSoundness.State.Validity

/-!
# Comparing a successful decoding branch to a local test

Keep placement information as a reference label. The available event and the strong
event that each selected packet hits its designated slot are predicates on label
data alone. Restricting amplitudes to either event does not read a payload.

* `available` uses each port's own first roles with one common seed.
* `exposed` asks for the specified slot hit in each selected role.
* `readSuccess` performs only the reversible readout and invalid-symbol reset.
  On the observed wires the component projection must happen before this operation.
* `successCost` evaluates the original logical test with all records retained.
  It is an unnormalized cost on whatever branch the caller supplies.
-/

public section

namespace SpectralSoundness.Physical.Plan

open State Packets

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I)

/-- A full word in source coordinates, before any symmetry or distinctness check. -/
abbrev Word := (x : Fin N) → p.Cloud x

variable (keep : Fin N → Finset (Fin N)) (i : I)

/-- One designated slot per operand. Its address can be used at every role,
since the layout is independent of the role. -/
abbrev Targets := ∀ a : Fin (p.row i).arity, ↥(p.componentSlots keep ((p.row i).ports a))

/-- The selected component of each operand has pairwise distinct labels within
each role. Other components and other wires need not be well formed. -/
@[expose] def legalFor (c : p.Word) : Prop :=
  ∀ a j, Function.Injective
    (p.componentPlacement keep ((p.row i).ports a) (c ((p.row i).ports a)) j)

variable [Field F] [DecidableEq F]

/-- All label sets at once, chosen without inspecting the common seed. -/
@[expose] def labelSets (c : p.Word) (x : Fin N) : Fin (2 * G - 1) → Finset F :=
  p.componentLabels keep x (c x)

/-- Every observed wire supplies the threshold number of requested packets. -/
@[expose] def available (seed : F × F) (c : p.Word) : Prop :=
  row_active p.slope (p.row i).ports (p.labelSets keep c) seed

/-- All the selected packets hit the designated slots. Availability is included:
on a short prefix merely placing those present would not justify recovery. -/
@[expose] def exposed (seed : F × F) (target : p.Targets keep i) (c : p.Word) : Prop :=
  p.available keep i seed c ∧
  ∀ a, ∀ j ∈ rowRoles p.slope (p.row i).ports (p.labelSets keep c) seed a,
    (c ((p.row i).ports a) j (target a).val).1 = requestedLabel p.slope seed j

variable {E : Type}

/-- Retain a branch without dividing by its probability, including an impossible event. -/
@[expose] noncomputable def restrictWord (event : p.Word → Prop)
    (ψ : Matrix p.Word E ℂ) : Matrix p.Word E ℂ := by
  classical
  exact Matrix.of fun c e ↦ if event c then ψ c e else 0

variable [Fintype F] (hG : 2 ≤ G)

open Classical in
/-- Apply the successful readout on each wire, with all sector information in the
reference. Off the valid label subspace the auxiliary records keep the input. -/
@[expose] noncomputable def readSuccess (seed : F × F) (ψ : Matrix p.Word E ℂ) :
    Matrix (Fin N → Fin 2) ((∀ x, p.SuccessReference keep x) × E) ℂ :=
  State.decode (fun x ↦ basisInclusion (p.successBasis keep x hG seed)) ψ

/-- The row's absolute rejection on the successful readout, with no division by
sector weight and no independence assumption on the wires. -/
@[expose] noncomputable def successCost [Fintype E] (seed : F × F) (ψ : Matrix p.Word E ℂ) :
    ℝ := p.logicalCost i (p.readSuccess keep hG seed ψ)

/-- Keeping the records makes the successful readout mass preserving on the full
input, even though its intended use is on a projected branch. -/
theorem mass_readSuccess [Fintype E] (seed : F × F) (ψ : Matrix p.Word E ℂ) :
    mass (p.readSuccess keep hG seed ψ) = mass ψ := by
  classical
  exact State.mass_decode (fun x ↦ basisInclusion_conjTranspose_mul_self
    (p.successBasis keep x hG seed)) ψ

end SpectralSoundness.Physical.Plan

end
