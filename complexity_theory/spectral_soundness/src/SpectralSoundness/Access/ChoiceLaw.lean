/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Unique
public import SpectralSoundness.Access.MaskTable
import SpectralSoundness.Access.Offers
import SpectralSoundness.Access.Transport

/-!
# Invariance of a factor decision

* `choice_rule` transports the actual activated mask to fixed
  coordinates, or proves that its inactive case is forced.
* `choice_congr` compares different input sizes, positions and
  occurrence families. Only the finite mask shapes, field conventions
  and selected payloads must agree.

Legality is used on both sides to identify the unique matching packet.
The caller tests this separately before any decisions are requested.
-/

public section

namespace SpectralSoundness.Access

open Compute Packets Physical

variable {N G B g m : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Every legal routing action satisfies the local rule on the flattened positions. -/
theorem choice_rule (p : Plan N G B g F (Fin m)) (hG : 2 ≤ G) (w : Fin N)
    (c : Fin g) (i : p.ColorRow w c) (seed : F × F) (l : Labels G B F)
    (x y : Payload G B F) (good : p.Legal w (labelsAt p w l)) :
    rule p.slope hG p.qubit (rowMask p w i.val) l seed x y (choice p hG w c i seed l x y).bits := by
  let L := labelsAt p w l
  let R := p.vertexRoles w L good i.val seed
  have roles : R = maskRoles p.slope (rowMask p w i.val) l seed :=
    roles_eq p w l good i.val seed
  have active : p.vertex_active w L good i.val seed ↔ ∀ u, (R u).card = G :=
    row_active_iff ..
  unfold rule choice
  rw [← roles, Plan.colorRowAction]
  simp only [dite_eq_left good]
  by_cases ha : p.vertex_active w L good i.val seed
  · have size := active.mp ha
    refine Or.inr ⟨size, _, position_spec p w l good i.val seed, ?_⟩
    rw [dite_eq_left ha]
    exact code_transport (ar := fun i ↦ (p.row i).arity) i.val (address p w) p.slope
      hG p.qubit R size (p.vertexAddress w L good i.val seed) x y
  · exact Or.inl ⟨active.not.mp ha, by rw [dite_eq_right ha]; rfl⟩

omit [Fintype F] in
private theorem same_rule {d e : ℕ} {z : Fin (2 * G - 1) ↪ F} {hG : 2 ≤ G}
    {q : Fin 2 ↪ F} {seed : F × F} {l : Labels G B F} {x y : Payload G B F}
    {u : Mask d B} {v : Mask e B} {b b' : Bits}
    (eq : maskBits u = maskBits v)
    (first : rule z hG q u l seed x y b) (second : rule z hG q v l seed x y b') : b = b' := by
  obtain ⟨rfl, h⟩ := masks_same u v eq
  subst v
  exact rule_unique first second

/-- Two occurrences with the same local masks select identical basis words
or the same constant. Their actual occurrence numbers may differ. -/
theorem choice_congr {N' m' : ℕ} (p : Plan N G B g F (Fin m))
    (p' : Plan N' G B g F (Fin m')) (hG : 2 ≤ G) (w : Fin N) (w' : Fin N')
    (c c' : Fin g) (i : p.ColorRow w c) (i' : p'.ColorRow w' c')
    (seed : F × F) (l : Labels G B F) (x y : Payload G B F)
    (good : p.Legal w (labelsAt p w l)) (good' : p'.Legal w' (labelsAt p' w' l))
    (z : p.slope = p'.slope) (q : p.qubit = p'.qubit)
    (eq : maskBits (rowMask p w i.val) = maskBits (rowMask p' w' i'.val)) :
    (choice p hG w c i seed l x y).bits = (choice p' hG w' c' i' seed l x y).bits := by
  have first := choice_rule p hG w c i seed l x y good
  rw [z, q] at first
  exact same_rule eq first (choice_rule p' hG w' c' i' seed l x y good')

end SpectralSoundness.Access

end
