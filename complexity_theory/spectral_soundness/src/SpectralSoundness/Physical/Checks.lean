/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Vertex
public import SpectralSoundness.Physical.Symmetry
public import SpectralSoundness.Walk.Ensemble

/-!
# The local reject projector at each priced occurrence

The vertex tag zero tests whole packets, including distinctness. The remaining tags
are the input colors. Each such color tests all available row copies inside one
label-controlled operator. A supported pair, including a loop, uses a single
symmetry test on the union of its endpoints.

* `localCheck` supplies the exact local matrices on their declared sites.
* `globalCheck` embeds the same row for use with arbitrary physical states.
* The three reduction equations distinguish the two vertex cases from a pair.
-/

public section

namespace SpectralSoundness.Physical.Plan

open Walk

variable {N G B g q : ℕ} {F I : Type} {Q : Matrix (Fin N) (Fin N) ℝ}

/-- Identify a one-site word with its only symbol, keeping the site address visible
in the type of the local operator. -/
@[expose] def singletonBasis (w : Fin N) (q : ℕ) :
    (↥({w} : Finset (Fin N)) → Fin q) ≃ Fin q where
  toFun x := x ⟨w, Finset.mem_singleton_self w⟩
  invFun a := fun _ ↦ a
  left_inv x := by
    funext y
    exact congrArg x (Subtype.ext (Finset.mem_singleton.mp y.property).symm)
  right_inv _ := rfl

variable [Field F] [Fintype F] [DecidableEq F] [Fintype I]
  (p : Plan N G B g F I) (hG : 2 ≤ G) (hp : p.Proper)

/-- Place a full color test on its one-site support without changing its matrix. -/
@[expose] noncomputable def colorCheck (w : Fin N) (c : Fin g) :
    QuditOperator p.dimension ↥({w} : Finset (Fin N)) :=
  (p.vertexReject hG w c).submatrix (singletonBasis w p.dimension) (singletonBasis w p.dimension)

include hp in
/-- The basis relabeling preserves both projector laws. The only required compatibility
between logical tests is the disjointness supplied by the coloring. -/
theorem colorCheck_projector (w : Fin N) (c : Fin g) :
    IsOrthogonalProjector (p.colorCheck hG w c) := by
  have ha := p.isOrthogonalProjector_vertexReject hG w c hp
  refine ⟨ha.1.submatrix _, ?_⟩
  unfold colorCheck
  rw [Matrix.submatrix_mul_equiv, ha.2]

/-- Every named sampling outcome carries one local projector. In particular there is
no division by the number of activated seeds, or by the number of selected roles. -/
@[expose] noncomputable def localCheck (r : PacketRow Q (g + 1)) :
    RowProjector p.dimension r :=
  match r with
  | .inl (w, c) =>
    Fin.cases (motive := fun _ ↦
      {A : QuditOperator p.dimension ↥({w} : Finset (Fin N)) // IsOrthogonalProjector A})
      ⟨p.symmetryReject {w}, p.isOrthogonalProjector_symmetryReject _⟩
      (fun a ↦ ⟨p.colorCheck hG w a, p.colorCheck_projector hG hp w a⟩) c
  | .inr pair =>
    ⟨p.symmetryReject {pair.1.1, pair.1.2}, p.isOrthogonalProjector_symmetryReject _⟩

/-- The physical operator on the full site register, with the original sampling price
kept outside this definition. -/
@[expose] noncomputable def globalCheck (r : PacketRow Q (g + 1)) :
    QuditOperator p.dimension (Fin N) :=
  (embedProjector (rowInclusion r) (p.localCheck hG hp r)).1

/-- Tag zero inspects only the packets at a single site. -/
theorem globalCheck_zero (w : Fin N) :
    p.globalCheck hG hp (Q := Q) (.inl (w, 0)) =
      embedOperator (Function.Embedding.subtype (· ∈ ({w} : Finset (Fin N))))
        (p.symmetryReject {w}) := rfl

/-- Each successor tag performs one simultaneous color check. -/
theorem globalCheck_succ (w : Fin N) (c : Fin g) :
    p.globalCheck hG hp (Q := Q) (.inl (w, c.succ)) =
      embedOperator (Function.Embedding.subtype (· ∈ ({w} : Finset (Fin N))))
        (p.colorCheck hG w c) := rfl

/-- A pair has both of its distinct endpoints as support. For a loop, the set collapses
to the singleton and the price remains that of the loop occurrence. -/
theorem globalCheck_pair (a : SupportedPair Q) :
    p.globalCheck hG hp (.inr a) =
      embedOperator (Function.Embedding.subtype (· ∈ ({a.1.1, a.1.2} : Finset (Fin N))))
        (p.symmetryReject {a.1.1, a.1.2}) := rfl

end SpectralSoundness.Physical.Plan

end
