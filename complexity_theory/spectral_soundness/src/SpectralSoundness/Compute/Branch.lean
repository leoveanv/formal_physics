/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Basic

/-!
# Branching on a frame

The empty test reads the first marker without consuming it. The bit
test is used on a known nonempty word; it strips the first data bit
before entering a branch. A branch only has to be correct on the
instances for which that branch is selected. Neither choice is advice:
the finite program tests the appropriate bit itself.

* `by_empty` tests whether the current word is empty.
* `by_flag` uses an explicit Boolean selector.
-/

public section

namespace SpectralSoundness.Compute.Feasible

variable {I : Type} {x y : I → Bits}

-- The sum is an upper bound even though the machine takes just one branch.
private theorem pair_clock {f g : I → ℕ} (a : Small (width x) f) (b : Small (width x) g) :
    Small (width x) (fun i ↦ 3 + (f i + g i)) :=
  (Small.const _ 3).add (a.add b)

/-- Dispatch on the frame marker and keep the original argument on both branches. -/
theorem by_empty
    (nil : Feasible (fun i : {i // x i = []} ↦ x i.val) (fun i ↦ y i.val))
    (cons : Feasible (fun i : {i // x i ≠ []} ↦ x i.val) (fun i ↦ y i.val)) :
    Feasible x y := by
  obtain ⟨p, K, d, hp⟩ := nil
  obtain ⟨q, L, e, hq⟩ := cons
  have cap := Small.self (width x)
  refine of_run (p := .branch .main q p)
    (pair_clock (cap.clock K d) (cap.clock L e)) ?_
  intro i s
  refine (Run.branch (k := K * (width x i + 1) ^ d + L * (width x i + 1) ^ e) ?_).weaken
    (by omega)
  cases eq : x i with
  | nil =>
    have h := hp ⟨i, eq⟩ s
    simp only [eq] at h
    exact h.weaken (by rw [width, eq]; exact Nat.le_add_right ..)
  | cons a t =>
    have h := hq ⟨i, eq ▸ List.cons_ne_nil a t⟩ s
    simp only [eq] at h
    exact h.weaken (by rw [width, eq]; exact Nat.le_add_left ..)

/-- Consume a leading Boolean flag and dispatch on it. The two continuation
programs are uniform over their respective families. -/
theorem by_flag (b : I → Bool)
    (yes : Feasible (fun i : {i // b i = true} ↦ x i.val) (fun i ↦ y i.val))
    (no : Feasible (fun i : {i // b i = false} ↦ x i.val) (fun i ↦ y i.val)) :
    Feasible (fun i ↦ b i :: x i) y := by
  obtain ⟨p, K, d, hp⟩ := yes
  obtain ⟨q, L, e, hq⟩ := no
  have cap : Small (width (fun i ↦ b i :: x i)) (width x) :=
    (Small.self _).of_le fun _ ↦ Nat.le_succ _
  let cmd := Cmd.seq (.pop .main)
    (.branch .main (.seq (.pop .main) p) (.seq (.pop .main) q))
  refine of_run (p := cmd) (pair_clock (cap.clock K d) (cap.clock L e)) ?_
  intro i s
  let k := K * ((x i).length + 1) ^ d + L * ((x i).length + 1) ^ e
  have test : Run (.branch .main (.seq (.pop .main) p) (.seq (.pop .main) q))
      ((onTop (x i) s).push .main (b i)) (onTop (y i) s) (1 + (1 + k)) := by
    apply Run.branch
    cases h : b i with
    | true => exact (Run.pop _ .main).seq ((hp ⟨i, h⟩ s).weaken (Nat.le_add_right ..))
    | false => exact (Run.pop _ .main).seq ((hq ⟨i, h⟩ s).weaken (Nat.le_add_left ..))
  refine ((Run.pop (onTop (b i :: x i) s) .main).seq test).weaken ?_
  dsimp only [k, width]
  omega

end SpectralSoundness.Compute.Feasible

end
