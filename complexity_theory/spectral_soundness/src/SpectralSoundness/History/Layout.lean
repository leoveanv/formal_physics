/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.History.Language
public import SpectralSoundness.Hamiltonian.InputHamiltonian
public import SpectralSoundness.Hamiltonian.EnergyBounds

/-!
# The explicit bounded-overlap Hamiltonian list

Each index is a format check, a propagation step, an initialization or
the final measurement. The layout is the ordered list of actual ports
followed by no additional wires. The ambient register may include idle
padding. Each declared port belongs to at most eight rows, including the
current one. The union over its at most six ports therefore counts at
most forty-two other occurrences.

The local alphabet was verified independently of the timeline. Every
row is a positive-arity occurrence; its encoded name denotes precisely
the matrix at the declared ports.

* `order` and `placement` enumerate checks and their ordered wires.
* `instanceAt` packages the list; `input_term` identifies each local operator.
-/

@[expose] public section

namespace SpectralSoundness.History.Timeline

open Hamiltonian Finset

variable {D T L n : ℕ} (C : Timeline D T L)

/-- There are T minus one format tests, T edges, L initializations and a final test. -/
def count (T L : ℕ) : ℕ := (T - 1) + (T + (L + 1))

/-- The order on the tape, without quotienting by supports or literal values. -/
def order (T L : ℕ) : Fin (count T L) ≃ Occurrence T L :=
  finSumFinEquiv.symm.trans ((Equiv.refl _).sumCongr
    (finSumFinEquiv.symm.trans ((Equiv.refl _).sumCongr
      (finSumFinEquiv.symm.trans ((Equiv.refl _).sumCongr finOneEquiv)))))

/-- Ordered placement on the unpadded register. -/
def placement (i : Occurrence T L) : Fin (C.label i).arity ↪ Fin (D + T) where
  toFun j :=
    let p := j.cast (C.ports_length i).symm
    ⟨(C.ports i).get p, C.ports_bound i _ (List.get_mem ..)⟩
  inj' := by
    intro x y he
    have := (C.ports_nodup i).get_inj_iff.mp
      (show (C.ports i).get (x.cast (C.ports_length i).symm) =
        (C.ports i).get (y.cast (C.ports_length i).symm) from congrArg Fin.val he)
    exact Fin.ext (congrArg (@Fin.val (C.ports i).length) this)

/-- The physical port number at the j-th declared position. -/
theorem placement_at (i : Occurrence T L) (j : Fin (C.label i).arity) :
    (C.placement i j).val = (C.ports i)[j.val]'(by rw [ports_length]; exact j.isLt) := rfl

/-- Printing the placement recovers all ports in order. -/
theorem placement_list (i : Occurrence T L) :
    (List.ofFn fun j ↦ (C.placement i j).val) = C.ports i := by
  apply List.ext_getElem
  · rw [List.length_ofFn, ports_length]
  intro j hj _
  rw [List.getElem_ofFn]
  rfl

/-- Embed the unpadded address into the enlarged register. -/
def wires (pad : D + T ≤ n) (i : Fin (count T L)) :=
  (C.placement (order T L i)).trans (Fin.castLEEmb pad)

private theorem member (pad : D + T ≤ n) (i : Fin (count T L)) (w : Fin n)
    (h : w ∈ univ.map (C.wires pad i)) : w.val ∈ C.ports (order T L i) := by
  obtain ⟨j, _, rfl⟩ := mem_map.mp h
  exact List.get_mem _ _

/-- A wire at capacity eight has seven other incident rows. -/
theorem degree (sp : C.Sparse) (pad : D + T ≤ n) (i : Fin (count T L)) :
    #{j ∈ univ.erase i | ¬Disjoint (univ.map (C.wires pad i)) (univ.map (C.wires pad j))} ≤
      42 := by
  let incident := fun w : Fin n ↦
    (univ.filter fun r : Occurrence T L ↦ w.val ∈ C.ports r).erase (order T L i)
  let support := univ.map (C.wires pad i)
  have bound (w : Fin n) (hw : w ∈ support) : (incident w).card ≤ 7 := by
    have self : order T L i ∈ (univ.filter fun r : Occurrence T L ↦ w.val ∈ C.ports r) :=
      mem_filter.mpr ⟨mem_univ _, C.member pad i w hw⟩
    rw [show (incident w).card = _ from card_erase_of_mem self]
    have := C.incidence sp w.val
    omega
  have cap : support.card ≤ 6 := by
    unfold support
    rw [card_map, card_univ, Fintype.card_fin]
    exact (C.label _).bounds.2
  refine le_trans ?_ ((card_biUnion_le_card_mul support incident 7 bound).trans
    (Nat.mul_le_mul_right 7 cap))
  apply card_le_card_of_injOn (order T L) _ (order T L).injective.injOn
  intro j hj
  obtain ⟨hne, meet⟩ := mem_filter.mp hj
  obtain ⟨w, wi, wj⟩ := not_disjoint_iff.mp meet
  exact mem_biUnion.mpr ⟨w, wi, mem_erase.mpr
    ⟨(order T L).injective.ne (mem_erase.mp hne).1,
      mem_filter.mpr ⟨mem_univ _, C.member pad j w wj⟩⟩⟩

/-- The same list can be placed at any sufficient ambient size.
Only the number in the header changes. -/
noncomputable def instanceAt (sp : C.Sparse) (pad : D + T ≤ n) :
    InputHamiltonianSpec language 6 42 n where
  M := count T L
  M_pos := by unfold count; omega
  arity i := ⟨(C.label (order T L i)).arity, Nat.lt_succ_of_le (C.label _).bounds.2⟩
  layout := ⟨C.wires pad, C.degree sp pad⟩
  word i := (C.label (order T L i)).literal
  valid i := by
    rw [ite_eq_right (C.label (order T L i)).bounds.1.ne']
    exact accepted _

/-- Every check has a real port, including propagations in the idle prefix. -/
theorem positive_arity (sp : C.Sparse) (pad : D + T ≤ n) (i : Fin (count T L)) :
    0 < ((C.instanceAt sp pad).arity i).val := (C.label (order T L i)).bounds.1

/-- The unpadded operator at a family index. -/
noncomputable def term (i : Occurrence T L) : QuditOperator 2 (Fin (D + T)) :=
  embedOperator (C.placement i) (C.label i).matrix

/-- The actual input projector is a spectator extension of the specified row. -/
theorem input_term (sp : C.Sparse) (pad : D + T ≤ n) (i : Fin (count T L)) :
    (inputProjector (C.instanceAt sp pad) i).val =
      embedOperator (Fin.castLEEmb pad) (C.term (order T L i)) := by
  rw [term, embedOperator_trans]
  simp only [inputProjector, dite_eq_right (C.positive_arity sp pad i).ne']
  change embedOperator (C.wires pad i)
    (language.denote (C.label (order T L i)).arity (C.label (order T L i)).literal
      (C.label _).bounds.1 (accepted _)).val = _
  rw [denote_literal]
  rfl

end SpectralSoundness.History.Timeline

end
