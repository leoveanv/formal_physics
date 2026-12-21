/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.History.Projectors
public import SpectralSoundness.History.Incidence
public import SpectralSoundness.History.Entries
public import SpectralSoundness.Verifier.Gates
public import SpectralSoundness.Reduction.LocalLiteralLanguage

/-!
# Exact finite presentation of the unary-history tests

A literal is the unary identifier of a check in the catalog. Search the
finite list and also verify the arity. The validated lookup is the only
source of a matrix. No default projector is assigned to a failed lookup.
Distinct codes separate even the two check names with the same local
diagonal matrix.

* `catalog` and `find` implement the finite list of local labels.
* `accepts_iff` and `denote_literal` relate the language to their actual matrices.
-/

@[expose] public section

namespace SpectralSoundness.History

open Verifier Reduction

namespace Label

private theorem gate_range (g : Gate) : g.code < 7 := by cases g <;> decide

/-- All propagation labels fit below the four dedicated boundary names. -/
theorem index_lt (a : Label) : a.index < 32 := by
  match a with
  | .format | .initializeAt false | .initializeAt true | .terminal => decide
  | .propagate g l r =>
    have := gate_range g
    cases l <;> cases r <;> simp only [index, Bool.toNat_true, Bool.toNat_false] <;> omega

private theorem propagation_lt (g : Gate) (l r : Bool) : (propagate g l r).index < 28 := by
  have := gate_range g
  cases l <;> cases r <;> simp only [index, Bool.toNat_true, Bool.toNat_false] <;> omega

/-- Quotient and remainder by four distinguish the gate and the two presence bits. -/
theorem index_injective : Function.Injective index := by
  have diagonal (a : Label) (v : ℕ) (hv : 28 ≤ v) (eq : a.index = v) :
      a = .format ∨ a = .initializeAt false ∨ a = .initializeAt true ∨ a = .terminal := by
    match a with
    | .format | .initializeAt false | .initializeAt true | .terminal => simp
    | .propagate g l r => exact ((propagation_lt g l r).not_ge (eq.symm ▸ hv)).elim
  have high (a b : Label) (eq : a.index = b.index) (ha : 28 ≤ a.index) : a = b := by
    have hb : 28 ≤ b.index := eq ▸ ha
    obtain rfl | rfl | rfl | rfl := diagonal a _ ha rfl <;>
      obtain rfl | rfl | rfl | rfl := diagonal b _ hb rfl <;>
      first | rfl | contradiction
  intro a b eq
  by_cases ha : 28 ≤ a.index
  · exact high a b eq ha
  have hb : ¬28 ≤ b.index := eq ▸ ha
  have low (z : Label) (hz : ¬28 ≤ z.index) : ∃ g l r, z = propagate g l r := by
    match z with
    | .propagate g l r => exact ⟨g, l, r, rfl⟩
    | .format | .initializeAt false | .initializeAt true | .terminal => contradiction
  obtain ⟨g, l, r, rfl⟩ := low a ha
  obtain ⟨h, p, q, rfl⟩ := low b hb
  simp only [index] at eq
  have lb (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  have := lb l
  have := lb r
  have := lb p
  have := lb q
  have same := Gate.code_injective (show g.code = h.code by omega)
  have bin : Function.Injective Bool.toNat := by decide
  rw [same, bin (show l.toNat = p.toNat by omega), bin (show r.toNat = q.toNat by omega)]

instance : Finite Label :=
  Finite.of_injective (fun a : Label ↦ (⟨a.index, a.index_lt⟩ : Fin 32))
    (fun _ _ h ↦ index_injective (congrArg Fin.val h))

/-- The termination marker keeps the chosen word unambiguous. -/
theorem literal_injective : Function.Injective literal := by
  intro a b h
  have len := congrArg List.length h
  simp only [literal, LiteralQuery.unary, List.length_append, List.length_replicate] at len
  exact index_injective (Nat.add_right_cancel len)

/-- All labels, independently of any circuit. Enumeration order is immaterial. -/
noncomputable def catalog : List Label :=
  let _ := Fintype.ofFinite Label
  Finset.univ.toList

/-- Every gate and boundary pattern occurs in the catalog. -/
theorem mem_catalog (a : Label) : a ∈ catalog := by
  let _ := Fintype.ofFinite Label
  simp [catalog]

/-- Search for a matching literal and number of declared ports. -/
noncomputable def find (a : ℕ) (w : List Bool) : Option Label :=
  catalog.find? fun l ↦ decide (l.arity = a ∧ l.literal = w)

/-- Characterize a successful lookup on every word and arity. -/
theorem find_eq {a : ℕ} {w : List Bool} {l : Label} :
    find a w = some l ↔ l.arity = a ∧ l.literal = w := by
  constructor
  · intro h
    unfold find at h
    have test := List.find?_some h
    exact of_decide_eq_true test
  rintro ⟨rfl, rfl⟩
  have ok : (find l.arity l.literal).isSome := List.find?_isSome.mpr
    ⟨l, mem_catalog _, decide_eq_true ⟨rfl, rfl⟩⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ok
  have test : z.arity = l.arity ∧ z.literal = l.literal := by
    unfold find at hz
    have t := List.find?_some hz
    exact of_decide_eq_true t
  exact hz.trans (congrArg some (literal_injective test.2))

/-- Every selected check is an actual orthogonal projector. -/
theorem projector (l : Label) : IsOrthogonalProjector l.matrix :=
  projector_of_gates Gate.coisometry l

end Label

/-- Transport the certified matrix only along the checked arity equality. -/
noncomputable def decoded (n : ℕ) (l : Label) (e : l.arity = n) :
    {A : QuditOperator 2 (Fin n) // IsOrthogonalProjector A} :=
  e ▸ (⟨l.matrix, l.projector⟩ :
    {A : QuditOperator 2 (Fin l.arity) // IsOrthogonalProjector A})

private theorem decoded_eq (l z : Label) (h : z = l) (e : z.arity = l.arity) :
    (decoded l.arity z e).val = l.matrix := by
  subst z
  rfl

/-- The exact, fixed literal language used by the circuit reduction. -/
noncomputable def language : LocalLiteralLanguage where
  accepts a w := (Label.find a w).isSome
  denote a w _ h := by
    let l := (Label.find a w).get h
    have eq : l.arity = a := (Label.find_eq.mp (Option.some_get h).symm).1
    exact decoded a l eq

/-- The accepted inputs are precisely the check names at their actual arities. -/
theorem accepts_iff {a : ℕ} {w : List Bool} :
    language.accepts a w ↔ ∃ l : Label, l.arity = a ∧ l.literal = w := by
  change (Label.find a w).isSome = true ↔ _
  rw [Option.isSome_iff_exists]
  exact exists_congr fun _ ↦ Label.find_eq

/-- Every check name is a valid word at its own arity. -/
theorem accepted (l : Label) : language.accepts l.arity l.literal :=
  accepts_iff.mpr ⟨l, rfl, rfl⟩

/-- The denotation reads the intended matrix, independently of both proof arguments. -/
theorem denote_literal (l : Label) (ha : 0 < l.arity) (h : language.accepts l.arity l.literal) :
    (language.denote l.arity l.literal ha h).val = l.matrix := by
  have hi : (Label.find l.arity l.literal).isSome := h
  have lookup : (Label.find l.arity l.literal).get hi = l :=
    Option.some.inj ((Option.some_get hi).trans (Label.find_eq.mpr ⟨rfl, rfl⟩))
  exact decoded_eq l _ lookup (Label.find_eq.mp (Option.some_get hi).symm).1

end SpectralSoundness.History

end
