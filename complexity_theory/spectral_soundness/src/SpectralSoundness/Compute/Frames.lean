/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Machine

/-!
# Moving framed words on three stacks

A single scan consumes a frame and writes its reversal to zero, one or both
other stacks. Each destination receives a fresh delimiter before the scan.
At each loop test the unread source and the reversed prefix are again frames,
so the scan never looks below a delimiter. A pass costs at most eight actions
per bit and four for setup and termination.

* `erase_top` discards a frame; `copy_top` sends it to both auxiliaries and
  retrieves each copy in its original order.
* `swap_top` parks two words separately and retrieves them in arrival order.
* `under_top` keeps a word on an auxiliary during a call that preserves
  arbitrary suffixes. The call contributes its own budget only once.
-/

public section

namespace SpectralSoundness.Compute

-- Each route fixes the wiring of the scan at program construction time.
private inductive Route where
  | discard
  | duplicate
  | save_left
  | save_right
  | load_left
  | load_right

private def Route.source : Route → Slot
  | .load_left => .left
  | .load_right => .right
  | _ => .main

private def Route.emit (r : Route) (b : Bool) : Cmd :=
  match r with
  | .discard => .skip
  | .duplicate => .seq (.push .left b) (.push .right b)
  | .save_left => .push .left b
  | .save_right => .push .right b
  | .load_left | .load_right => .push .main b

-- The two prefixes are raw stack bits. All older bits are supplied by the same deck.
private def Route.view (r : Route) (s : Deck) (src dst : Bits) : Deck :=
  match r with
  | .discard => ⟨src ++ s.main, s.left, s.right⟩
  | .duplicate => ⟨src ++ s.main, dst ++ s.left, dst ++ s.right⟩
  | .save_left => ⟨src ++ s.main, dst ++ s.left, s.right⟩
  | .save_right => ⟨src ++ s.main, s.left, dst ++ s.right⟩
  | .load_left => ⟨dst ++ s.main, src ++ s.left, s.right⟩
  | .load_right => ⟨dst ++ s.main, s.left, src ++ s.right⟩

private theorem Route.test (r : Route) (s : Deck) (b : Bool) (x y : Bits) :
    (r.view s (b :: x) y).test r.source = b := by
  cases r <;> rfl

private theorem Route.pop (r : Route) (s : Deck) (b : Bool) (x y : Bits) :
    Run (.pop r.source) (r.view s (b :: x) y) (r.view s x y) 1 := by
  cases r <;> exact .pop _ _

-- The two writes of the duplicating route set a common upper bound for every route.
private theorem Route.write (r : Route) (s : Deck) (b : Bool) (x y : Bits) :
    Run (r.emit b) (r.view s x y) (r.view s x (b :: y)) 2 := by
  cases r with
  | discard => exact .weaken (.skip _) (by decide)
  | duplicate => exact .seq (.push _ .left b) (.push _ .right b)
  | save_left | save_right | load_left | load_right =>
    exact .weaken (.push _ _ _) (by decide)

private theorem Route.payload (r : Route) (s : Deck) (b : Bool) (x y : Bits) :
    Run (.branch r.source (r.emit true) (r.emit false))
      (r.view s (b :: x) y) (r.view s (b :: x) (b :: y)) 3 := by
  apply Run.branch (k := 2)
  rw [r.test]
  cases b <;> exact r.write s _ _ _

-- Leave the source payload in place during the branch, then mark the new destination bit.
private def Route.body (r : Route) : Cmd :=
  .seq (.pop r.source) (.seq (.branch r.source (r.emit true) (r.emit false))
    (.seq (.pop r.source) (r.emit true)))

private theorem Route.body_run (r : Route) (s : Deck) (b : Bool) (x y : Bits) :
    Run r.body (r.view s (true :: b :: x) y) (r.view s x (true :: b :: y)) 7 :=
  .seq (r.pop s true (b :: x) y) (.seq (r.payload s b x y)
    (.seq (r.pop s b x (b :: y)) (r.write s true x (b :: y))))

-- The accumulator is a complete frame even at the last test, before the final source pop.
private theorem Route.loop_run (r : Route) (s : Deck) (x y : Bits) :
    Run (.loop r.source r.body) (r.view s (frame x) (frame y))
      (r.view s [false] (frame (x.reverse ++ y))) (8 * x.length + 1) := by
  induction x generalizing y with
  | nil => exact .done (r.test s false [] (frame y))
  | cons b x ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact .weaken (.next (r.test s true (b :: frame x) (frame y))
      (r.body_run s b (frame x) (frame y)) (ih (b :: y))) (by omega)

private def Route.program (r : Route) : Cmd :=
  .seq (r.emit false) (.seq (.loop r.source r.body) (.pop r.source))

private theorem Route.run (r : Route) (x : Bits) (s : Deck) :
    Run r.program (r.view s (frame x) []) (r.view s [] (frame x.reverse))
      (8 * x.length + 4) := by
  have h := r.loop_run s x []
  rw [List.append_nil] at h
  exact .weaken (.seq (r.write s false (frame x) [])
    (.seq h (r.pop s false [] (frame x.reverse)))) (by omega)

-- On the return trip, reversal restores the original order at the same price.
private theorem Route.restore (r : Route) (x : Bits) (s : Deck) :
    Run r.program (r.view s (frame x.reverse) []) (r.view s [] (frame x))
      (8 * x.length + 4) := by
  simpa only [List.reverse_reverse, List.length_reverse] using r.run x.reverse s

private def parked_left (x : Bits) (s : Deck) : Deck :=
  { s with left := frame x.reverse ++ s.left }

private def parked_right (x : Bits) (s : Deck) : Deck :=
  { s with right := frame x.reverse ++ s.right }

open Route

/-- Drop exactly one frame, including its delimiter, without inspecting the suffix. -/
theorem erase_top : ∃ p : Cmd, ∀ (x : Bits) (s : Deck),
    Run p (onTop x s) s (100 * (x.length + 1)) := by
  refine ⟨discard.program, fun x s ↦ ?_⟩
  exact (discard.run x s).weaken (by omega)

/-- Duplicate the top word using both auxiliary stacks, returning both to their callers. -/
theorem copy_top : ∃ p : Cmd, ∀ (x : Bits) (s : Deck),
    Run p (onTop x s) (onTop x (onTop x s)) (100 * (x.length + 1)) := by
  refine ⟨.seq duplicate.program (.seq load_left.program load_right.program), fun x s ↦ ?_⟩
  have first := load_left.restore x (parked_right x s)
  have second := load_right.restore x (onTop x s)
  exact ((duplicate.run x s).seq (first.seq second)).weaken (by omega)

/-- Exchange two adjacent frames without changing the order of either word's bits. -/
theorem swap_top : ∃ p : Cmd, ∀ (x y : Bits) (s : Deck),
    Run p (onTop x (onTop y s)) (onTop y (onTop x s)) (100 * (x.length + y.length + 1)) := by
  refine ⟨.seq save_left.program (.seq save_right.program
    (.seq load_left.program load_right.program)), fun x y s ↦ ?_⟩
  have store := save_right.run y (parked_left x s)
  have first := load_left.restore x (parked_right y s)
  have second := load_right.restore y (onTop x s)
  exact ((save_left.run x (onTop y s)).seq (store.seq (first.seq second))).weaken (by omega)

/-- Lift a suffix-preserving call below a protected frame, charging only for its round trip. -/
theorem under_top (p : Cmd) :
    ∃ q : Cmd, ∀ (x y z : Bits) (s : Deck) (k : ℕ),
      (∀ a : Deck, Run p (onTop y a) (onTop z a) k) →
        Run q (onTop x (onTop y s)) (onTop x (onTop z s)) (100 * (x.length + 1) + k) := by
  refine ⟨.seq save_left.program (.seq p load_left.program), fun x y z s k h ↦ ?_⟩
  have call := h (parked_left x s)
  have restore := load_left.restore x (onTop z s)
  exact ((save_left.run x (onTop y s)).seq (call.seq restore)).weaken (by omega)

end SpectralSoundness.Compute

end
