/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Hamiltonian.InputHamiltonianSpec

/-!
# Giving scalar checks private ports

A list of projectors can have scalar occurrences even when its positive-arity language
has no word for the identity or zero. Tag the old words and add two unary words.
Reserve the last M wires of the enlarged register in row order, using only the wire
at offset i for a scalar row i. A nonempty row keeps its ordered ports in the prefix.

* `promotedLanguage` interprets a tagged copy of any input language and the two new words.
* `promotedRow` carries a positive arity and a valid word at that arity.
* `promotedRow_overlap_iff` shows that even the graph on distinct occurrences is unchanged.
* `promoteScalars` packages the enlarged input for the energy comparison in `Promotion`.
-/

@[expose] public section

namespace SpectralSoundness.Input

/-- Prefix false to reuse the original denotation. Prefix true to a scalar bit to denote
the corresponding unary projector, without requiring such a literal in the old language. -/
noncomputable def promotedLanguage (Γ : LocalLiteralLanguage) : LocalLiteralLanguage where
  accepts a w := match w with
    | [] => False
    | false :: t => Γ.accepts a t
    | true :: t => a = 1 ∧ (t = [false] ∨ t = [true])
  denote a w ha hw := by
    cases w with
    | nil => exact False.elim hw
    | cons b t =>
      cases b with
      | false => exact Γ.denote a t ha hw
      | true =>
        exact if t = [true] then ⟨1, Matrix.isHermitian_one, one_mul _⟩
          else ⟨0, Matrix.isHermitian_zero, zero_mul _⟩

/-- A row of positive arity. Keeping the ports and the literal with the arity lets us
change the number of ports only in the scalar branch. -/
structure PositiveRow (Γ : LocalLiteralLanguage) (k n : ℕ) where
  /-- Locality in the original range. -/
  arity : Fin (k + 1)
  /-- The row has a first port, even when its matrix vanishes. -/
  pos : 0 < arity.val
  /-- The order matters for interpreting the local matrix. -/
  wires : Fin arity.val ↪ Fin n
  /-- A word for the local matrix at the declared arity. -/
  word : List Bool
  /-- No further scalar decoding is needed. -/
  valid : Γ.accepts arity.val word

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n)
    (hk : 2 ≤ k)

/-- Give row i the wire n + i if it was scalar, and otherwise preserve each port in place. -/
def promotedRow (i : Fin H.M) : PositiveRow (promotedLanguage Γ) k (n + H.M) :=
  if h : (H.arity i).val = 0 then
    { arity := ⟨1, by omega⟩
      pos := Nat.zero_lt_one
      wires := ⟨fun _ ↦ Fin.natAdd n i, fun _ _ _ ↦ Subsingleton.elim _ _⟩
      word := true :: H.word i
      valid := ⟨rfl, by simpa only [ite_eq_left h] using H.valid i⟩ }
  else
    { arity := H.arity i
      pos := Nat.pos_of_ne_zero h
      wires := (H.layout.wires i).trans (Fin.castAddEmb H.M)
      word := false :: H.word i
      valid := by
        change Γ.accepts (H.arity i).val (H.word i)
        simpa only [ite_eq_right h] using H.valid i }

-- The two sources of an incident port lie in disjoint intervals of the enlarged register.
private theorem mem_promotedRow (i : Fin H.M) (x : Fin (n + H.M)) :
    x ∈ Finset.univ.map (promotedRow H hk i).wires ↔
      (∃ p, Fin.castAdd H.M (H.layout.wires i p) = x) ∨
        (H.arity i).val = 0 ∧ Fin.natAdd n i = x := by
  by_cases h : (H.arity i).val = 0
  · have hempty : IsEmpty (Fin (H.arity i).val) := by rw [h]; infer_instance
    rw [promotedRow, dite_eq_left h]
    simp only [Finset.univ_unique, Finset.map_singleton, Finset.mem_singleton,
      IsEmpty.exists_iff, false_or, h, true_and]
    exact eq_comm
  · rw [promotedRow, dite_eq_right h]
    simp [h]

-- An original wire is strictly below n, while the new ones start at n.
private theorem old_ne_fresh {m : ℕ} (x : Fin n) (i : Fin m) :
    Fin.castAdd m x ≠ Fin.natAdd n i := by
  intro he
  have : x.val = n + i.val := congrArg Fin.val he
  omega

/-- Two distinct rows overlap after promotion exactly when they already shared a wire.
In particular, the new declared supports do not create edges even between scalar rows. -/
theorem promotedRow_overlap_iff (i j : Fin H.M) (hne : j ≠ i) :
    ¬ Disjoint (Finset.univ.map (promotedRow H hk i).wires)
        (Finset.univ.map (promotedRow H hk j).wires) ↔
      ¬ Disjoint (Finset.univ.map (H.layout.wires i)) (Finset.univ.map (H.layout.wires j)) := by
  simp only [Finset.not_disjoint_iff, mem_promotedRow]
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, (⟨p, rfl⟩ | ⟨_, rfl⟩), (⟨q, h⟩ | ⟨_, h⟩)⟩
    · exact ⟨_, ⟨p, rfl⟩, q, Fin.castAdd_inj.mp h⟩
    · exact (old_ne_fresh _ _ h.symm).elim
    · exact (old_ne_fresh _ _ h).elim
    · exact (hne ((Fin.natAdd_inj n).mp h)).elim
  · rintro ⟨_, ⟨p, rfl⟩, q, h⟩
    exact ⟨_, .inl ⟨p, rfl⟩, .inl ⟨q, congrArg (Fin.castAdd H.M) h⟩⟩

/-- The same overlap budget applies to the promoted list, including when Δ is zero. -/
theorem promotedRow_degree_le (i : Fin H.M) :
    ((Finset.univ.erase i).filter fun j ↦
      ¬ Disjoint (Finset.univ.map (promotedRow H hk i).wires)
        (Finset.univ.map (promotedRow H hk j).wires)).card ≤ Δ := by
  refine le_trans (Finset.card_le_card ?_) (H.layout.degree_le i)
  intro j hj
  obtain ⟨hj, h⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hj, (promotedRow_overlap_iff H hk i j
    (Finset.mem_erase.mp hj).1).mp h⟩

/-- Semantic preprocessing into a list without empty ports. No row, including a scalar zero,
is dropped or moved to another index. -/
def promoteScalars : InputHamiltonianSpec (promotedLanguage Γ) k Δ (n + H.M) where
  M := H.M
  M_pos := H.M_pos
  arity i := (promotedRow H hk i).arity
  layout := ⟨fun i ↦ (promotedRow H hk i).wires, promotedRow_degree_le H hk⟩
  word i := (promotedRow H hk i).word
  valid i := by
    rw [ite_eq_right (promotedRow H hk i).pos.ne']
    exact (promotedRow H hk i).valid

/-- Occurrence weights retain the same denominator. -/
@[simp] theorem promoteScalars_M : (promoteScalars H hk).M = H.M := rfl

/-- Every promoted occurrence has a nonempty declared support. -/
theorem promoteScalars_arity_pos (i : Fin (promoteScalars H hk).M) :
    0 < ((promoteScalars H hk).arity i).val :=
  (promotedRow H hk i).pos

/-- A nonempty occurrence keeps its arity, word payload and entire ordered port list. -/
theorem promoteScalars_of_pos (i : Fin H.M) (hi : 0 < (H.arity i).val) :
    (promoteScalars H hk).arity i = H.arity i ∧
    (promoteScalars H hk).word i = false :: H.word i ∧
    List.ofFn ((promoteScalars H hk).layout.wires i).toFun =
      List.ofFn ((H.layout.wires i).trans (Fin.castAddEmb H.M)).toFun := by
  dsimp only [promoteScalars]
  rw [promotedRow, dite_eq_right hi.ne']
  exact ⟨rfl, rfl, rfl⟩

/-- A scalar occurrence becomes unary on its assigned wire and keeps its bit. -/
theorem promoteScalars_of_zero (i : Fin H.M) (hi : (H.arity i).val = 0) :
    ((promoteScalars H hk).arity i).val = 1 ∧
    (promoteScalars H hk).word i = true :: H.word i ∧
    List.ofFn ((promoteScalars H hk).layout.wires i).toFun = [Fin.natAdd n i] := by
  dsimp only [promoteScalars]
  rw [promotedRow, dite_eq_left hi]
  exact ⟨rfl, rfl, rfl⟩

/-- Wire n + j belongs only to row j, and remains idle if that row was nonempty. -/
theorem promoteScalars_mem_fresh_iff (i j : Fin H.M) :
    Fin.natAdd n j ∈ Finset.univ.map ((promoteScalars H hk).layout.wires i) ↔
      (H.arity i).val = 0 ∧ i = j := by
  refine (mem_promotedRow H hk i (Fin.natAdd n j)).trans ?_
  simp [old_ne_fresh, Fin.natAdd_inj]

end SpectralSoundness.Input

end
