/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Basic

/-!
# Bounded iteration on encoded configurations

A step consumes one configuration. Its reply is a bit followed by another
word. True requests the next step on that word; false returns the word as
the answer. The program itself reads the bit. The proof may track a time
index to bound all intermediate lengths and count steps, but gives neither
index nor bound to the step as advice.

The final step is executed even at time zero. All charges are relative to
the initial string, so successive calls cannot silently compound their
polynomial degrees.

* `Visit` indexes all reachable steps, including the terminal one.
* `reply` distinguishes continuation from output; `iterate` pays for the entire loop.
-/

@[expose] public section

namespace SpectralSoundness.Compute

/-- All configurations through the terminal call, indexed by input instance. -/
abbrev Visit {I : Type} (time : I → ℕ) := (i : I) × Fin (time i + 1)

/-- The reply at a visit carries a continuation bit and a single framed payload
when used as an operand of the machine. -/
def reply {I : Type} (time : I → ℕ) (cfg : I → ℕ → Bits) (y : I → Bits)
    (v : Visit time) : Bits :=
  decide (v.2.val < time v.1) ::
    (if v.2.val < time v.1 then cfg v.1 (v.2.val + 1) else y v.1)

namespace Feasible

private def iterateBody (p : Cmd) : Cmd :=
  .seq (.pop .main) (.seq p (.pop .main))

private def iterateCmd (p : Cmd) : Cmd :=
  .seq (.push .main true) (.seq (.loop .main (iterateBody p)) (.pop .main))

-- The leftmost bit has no marker while control is at the loop head.
private theorem trace (p : Cmd) (t b : ℕ) (a : ℕ → Bits) (y : Bits) (s : Deck)
    (one : ∀ j ≤ t, Run p (onTop (a j) s)
      (onTop (decide (j < t) :: (if j < t then a (j + 1) else y)) s) b)
    (j : ℕ) (hj : j ≤ t) :
    Run (.loop .main (iterateBody p)) ((onTop (a j) s).push .main true)
      ((onTop y s).push .main false) ((t - j + 1) * (b + 3) + 1) := by
  induction hj using Nat.decreasingInduction with
  | self =>
    have last := one t le_rfl
    simp only [lt_self_iff_false, decide_false, ite_false] at last
    have body : Run (iterateBody p) ((onTop (a t) s).push .main true)
        ((onTop y s).push .main false) (1 + (b + 1)) :=
      (Run.pop _ .main).seq (last.seq (Run.pop _ .main))
    refine (Run.next rfl body (Run.done rfl)).weaken ?_
    rw [Nat.sub_self, Nat.zero_add, Nat.one_mul]
    omega
  | of_succ j lt rest =>
    have next := one j lt.le
    simp only [decide_eq_true lt, ite_eq_left lt] at next
    have body : Run (iterateBody p) ((onTop (a j) s).push .main true)
        ((onTop (a (j + 1)) s).push .main true) (1 + (b + 1)) :=
      (Run.pop _ .main).seq (next.seq (Run.pop _ .main))
    refine (Run.next rfl body rest).weaken ?_
    rw [show t - j + 1 = t - (j + 1) + 1 + 1 by omega, Nat.succ_mul (t - (j + 1) + 1)]
    omega

/-- Iteration needs a feasible initial encoding, a single feasible step on all
reachable configurations, and polynomial envelopes on visit count and sizes.
No correctness or runtime premise is placed on unreachable states. -/
theorem iterate {I : Type} {x y : I → Bits} (time : I → ℕ) (cfg : I → ℕ → Bits)
    (init : Feasible x (fun i ↦ cfg i 0))
    (steps : Small (width x) time)
    (sizes : Small (fun v : Visit time ↦ (x v.1).length) (fun v ↦ (cfg v.1 v.2.val).length))
    (step : Feasible (fun v : Visit time ↦ cfg v.1 v.2.val) (reply time cfg y)) :
    Feasible x y := by
  obtain ⟨start, L, e, hs⟩ := init
  obtain ⟨p, K, d, hp⟩ := step
  obtain ⟨C, r, hc⟩ := sizes.clock K d
  let price := fun i ↦ C * ((x i).length + 1) ^ r
  have calls : Small (width x) price := (Small.self _).clock C r
  have overhead := (steps.add (.const _ 1)).mul (calls.add (.const _ 3))
  refine of_run (p := .seq start (iterateCmd p))
    (((Small.self _).clock L e).add
      ((Small.const _ 1).add ((overhead.add (.const _ 1)).add (.const _ 1)))) ?_
  intro i s
  have one (j : ℕ) (hj : j ≤ time i) :
      Run p (onTop (cfg i j) s) (onTop (decide (j < time i) ::
        (if j < time i then cfg i (j + 1) else y i)) s) (price i) := by
    let v : Visit time := ⟨i, ⟨j, Nat.lt_succ_of_le hj⟩⟩
    exact (hp v s).weaken (hc v)
  have loop := trace p (time i) (price i) (cfg i) (y i) s one 0 (Nat.zero_le _)
  rw [Nat.sub_zero] at loop
  exact (hs i s).seq ((Run.push _ .main true).seq (loop.seq (.pop _ .main)))

end Feasible

end SpectralSoundness.Compute

end
