/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Active

/-!
# Computing the degree-eight part of a walk entry

A cell request carries two row-major indices, even when either names an unused
padding site. Quotient and remainder by the computed side recover the two modular
coordinates. Translations add one; shears add the other coordinate, both modulo
the side. Testing the same action with exchanged endpoints counts its inverse.

* `base_cells` produces the binary sum of all eight tests. The support scan can
  then add distinct co-support neighbors and holding loops separately.
-/

public section

namespace SpectralSoundness.Access

open Compute Generator Input Reduction

variable {k Δ : ℕ} {I : Type} {x : I → Bits}

-- The second coordinate is strictly below the side, including on the padded rows.
private theorem decode_vertex (a : I → Active k Δ) (u : (i : I) → Fin (a i).sites)
    (hs : Feasible x (fun i ↦ (activeSide (a i).canonical).bits))
    (hu : Feasible x (fun i ↦ (u i).val.bits)) :
    Feasible x (fun i ↦ ((squareIndex (a i).canonical).symm (u i)).1.val.bits) ∧
      Feasible x (fun i ↦ ((squareIndex (a i).canonical).symm (u i)).2.val.bits) := by
  let v := fun i ↦ (squareIndex (a i).canonical).symm (u i)
  have address (i : I) :
      (u i).val = activeSide (a i).canonical * (v i).1.val + (v i).2.val := by
    rw [← squareIndex_val]
    exact (congrArg Fin.val ((squareIndex (a i).canonical).apply_symm_apply (u i))).symm
  have bound (i : I) : (v i).2.val < activeSide (a i).canonical :=
    (v i).2.val_lt.trans_le (Nat.sub_add_cancel (two_le_activeSide _)).le
  constructor
  · refine (hu.div hs).congr fun i ↦ ?_
    rw [address, Nat.mul_add_div (Nat.zero_lt_of_lt (bound i)),
      Nat.div_eq_of_lt (bound i), Nat.add_zero]
  · refine (hu.mod hs).congr fun i ↦ ?_
    rw [address, Nat.mul_add_mod, Nat.mod_eq_of_lt (bound i)]

-- Canonical representatives determine equality even though the modulus varies by request.
private theorem vertex_hit {m : I → ℕ} {u v : (i : I) → Walk.Vertex (m i)}
    (ux : Feasible x (fun i ↦ (u i).1.val.bits)) (uy : Feasible x (fun i ↦ (u i).2.val.bits))
    (vx : Feasible x (fun i ↦ (v i).1.val.bits)) (vy : Feasible x (fun i ↦ (v i).2.val.bits)) :
    Feasible x (fun i ↦ Nat.bits (if u i = v i then 1 else 0)) := by
  have zero := Feasible.const x (0 : ℕ).bits
  have same := (uy.bits_eq vy).select (.const x (1 : ℕ).bits) zero
  refine ((ux.bits_eq vx).select same zero).congr fun i ↦ ?_
  simp only [(ZMod.val_injective (m i + 2)).eq_iff, apply_ite Nat.bits, Prod.ext_iff, ite_and]

-- On a square of side m + 2, the modular actions reduce to addition and remainder on Fin.
private theorem square_count {m : I → ℕ} {u v : (i : I) → Walk.Vertex (m i)}
    (hs : Feasible x (fun i ↦ (m i + 2).bits))
    (ux : Feasible x (fun i ↦ (u i).1.val.bits)) (uy : Feasible x (fun i ↦ (u i).2.val.bits))
    (vx : Feasible x (fun i ↦ (v i).1.val.bits)) (vy : Feasible x (fun i ↦ (v i).2.val.bits)) :
    Feasible x (fun i ↦ (Walk.squareMultiplicity (u i) (v i)).bits) := by
  have one := (Feasible.const x (1 : ℕ).bits).mod hs
  unfold Walk.squareMultiplicity Walk.pairMultiplicity
  -- Keep the two orientations separate, including at a fixed point of a shear.
  refine Feasible.add (.add (.add ?_ ?_) ?_) ?_
  · exact .add (vertex_hit ((ux.add one).mod hs) uy vx vy)
      (vertex_hit ((vx.add one).mod hs) vy ux uy)
  · exact .add (vertex_hit ux ((uy.add one).mod hs) vx vy)
      (vertex_hit vx ((vy.add one).mod hs) ux uy)
  · exact .add (vertex_hit ((ux.add uy).mod hs) uy vx vy)
      (vertex_hit ((vx.add vy).mod hs) vy ux uy)
  · exact .add (vertex_hit ux ((uy.add ux).mod hs) vx vy)
      (vertex_hit vx ((vy.add vx).mod hs) ux uy)

/-- Given the side computation on the compact tape, return the exact multiplicity of
the requested square edge, counting all coincident labels. -/
theorem base_cells
    (hs : Feasible (Active.tape (k := k) (Δ := Δ))
      (fun a ↦ tally (activeSide a.canonical))) :
    Feasible (cellInput (size := Active.sites) (Active.tape (k := k) (Δ := Δ)))
      (cellOutput (size := Active.sites) (fun a ↦ Matrix.of fun u v ↦
        Walk.squareMultiplicity ((squareIndex a.canonical).symm u)
          ((squareIndex a.canonical).symm v))) := by
  let a := fun c : Cell (Active.sites (k := k) (Δ := Δ)) ↦ c.1
  have req := Feasible.id (cellInput (size := Active.sites) (Active.tape (k := k) (Δ := Δ)))
  unfold cellInput at req
  have side := (req.fst.trans (hs.reindex a)).binary
  obtain ⟨ux, uy⟩ := decode_vertex a (fun c ↦ c.2.1) side req.snd.fst.binary
  obtain ⟨vx, vy⟩ := decode_vertex a (fun c ↦ c.2.2) side req.snd.snd.binary
  refine square_count ?_ ux uy vx vy
  exact side.congr fun i ↦ by rw [Nat.sub_add_cancel (two_le_activeSide _)]

end SpectralSoundness.Access

end
