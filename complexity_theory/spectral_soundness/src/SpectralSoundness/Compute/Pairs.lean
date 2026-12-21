/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Machine

/-!
# Linear-time operations on framed words

These programs let a stack computation unpack and recombine words without
reading the caller's older frames or requiring empty scratch stacks.

* `split_top` and `join_top` convert between a packed pair and two frames.
* `append_top` merges two frames, retaining just the second delimiter.
* `reverse_top` reverses one frame by cycling it through the three stacks.

Each pass moves the unread word onto a reversed accumulator. In a packed pair,
skipping one outer marker exposes the inner delimiter as a loop guard. The
first word can then be moved like an ordinary frame by discarding two extra
markers per bit. Inserting those markers reverses the conversion.

A pass costs at most eight actions per bit including the loop test, plus a
constant for delimiters. Even the three-pass reversal fits the common bound
of 100 times the first word's length plus 100, independently of any suffix.
-/

public section

namespace SpectralSoundness.Compute

-- The branch copies the payload before its slot is popped.
private def relay (i j : Slot) : Cmd :=
  .branch i (.push j true) (.push j false)

private theorem run_relay (i j : Slot) (s : Deck) :
    Run (relay i j) s (s.push j (s.test i)) 2 := by
  refine Run.branch (k := 1) ?_
  cases s.test i <;> exact .push _ _ _

-- Drop a marker and its payload; the destination gets the payload first.
private def shift (i j : Slot) : Cmd :=
  .seq (.pop i) (.seq (relay i j) (.seq (.push j true) (.pop i)))

private theorem run_shift (i j : Slot) (s : Deck) :
    Run (shift i j) s ((((s.pop i).push j ((s.pop i).test i)).push j true).pop i) 5 :=
  .seq (.pop _ _) (.seq (run_relay i j _) (.seq (.push _ _ _) (.pop _ _)))

-- All three layouts stop at a zero marker, which belongs to the consumed word.
private def scan (i : Slot) (body : Cmd) : Cmd :=
  .seq (.loop i body) (.pop i)

-- The first argument of layout is the unread word, the second the accumulator.
-- Each iteration prepends one bit to the accumulator, independently of its suffix.
private theorem run_scan (i : Slot) (body : Cmd) (layout : Bits → Bits → Deck)
    (test : ∀ a z, (layout a z).test i = (!a.isEmpty))
    (step : ∀ b a z, Run body (layout (b :: a) z) (layout a (b :: z)) 7)
    (x y : Bits) :
    Run (scan i body) (layout x y) ((layout [] (x.reverse ++ y)).pop i)
      (8 * x.length + 2) := by
  suffices h : Run (.loop i body) (layout x y) (layout [] (x.reverse ++ y))
      (8 * x.length + 1) from Run.seq (l := 1) h (.pop _ _)
  induction x generalizing y with
  | nil => exact .done (test [] y)
  | cons b x ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact (Run.next (test (b :: x) y) (step b x y) (ih (b :: y))).weaken (by
      rw [List.length_cons]
      omega)

-- Ordinary frames may be transferred between any two distinct stacks.
private def layer (i : Slot) (x : Bits) (s : Deck) : Deck :=
  s.put i (frame x ++ s.get i)

private theorem run_prepend (i j : Slot) (hne : i ≠ j) (x y : Bits) (s : Deck) :
    Run (scan i (shift i j)) (layer i x (layer j y s)) (layer j (x.reverse ++ y) s)
      (8 * x.length + 2) := by
  let layout := fun a z ↦ layer i a (layer j z s)
  have test : ∀ a z, (layout a z).test i = (!a.isEmpty) := by
    intro a z
    cases i <;> cases a <;> rfl
  have step : ∀ b a z, Run (shift i j) (layout (b :: a) z) (layout a (b :: z)) 7 := by
    intro b a z
    cases i <;> cases j <;> first | contradiction | exact (run_shift _ _ _).weaken (by decide)
  have h := run_scan i (shift i j) layout test step x y
  cases i <;> exact h

-- A fresh delimiter makes the empty accumulator above any scratch suffix.
private def move (i j : Slot) : Cmd :=
  .seq (.push j false) (scan i (shift i j))

private theorem run_move (i j : Slot) (hne : i ≠ j) (x : Bits) (s : Deck) :
    Run (move i j) (layer i x s) (layer j x.reverse s) (1 + (8 * x.length + 2)) := by
  have h := run_prepend i j hne x [] s
  rw [List.append_nil] at h
  refine Run.seq (.push _ _ _) ?_
  cases i <;> cases j <;> first | contradiction | exact h

-- Skipping the first outer marker exposes groups 1,1,b,1 and a zero terminator.
-- The inner delimiter now ends the loop just before the second word's frame.
private def nested (x y : Bits) (s : Deck) : Deck :=
  (onTop (pack x y) s).pop .main

-- The two pops discard the extra markers on either side of the ordinary shift.
private def strip : Cmd :=
  .seq (.pop .main) (.seq (shift .main .left) (.pop .main))

private def extract : Cmd :=
  .seq (.push .left false) (.seq (.pop .main) (scan .main strip))

private theorem run_extract (x y : Bits) (s : Deck) :
    Run extract (onTop (pack x y) s) (layer .left x.reverse (onTop y s))
      (1 + (1 + (8 * x.length + 2))) := by
  let layout := fun a z ↦ nested a y (layer .left z s)
  have test : ∀ a z, (layout a z).test .main = (!a.isEmpty) := by
    intro a z
    cases a <;> rfl
  have step : ∀ b a z, Run strip (layout (b :: a) z) (layout a (b :: z)) 7 := by
    intro b a z
    exact .seq (.pop _ _) (.seq (run_shift _ _ _) (.pop _ _))
  have h := run_scan .main strip layout test step x []
  rw [List.append_nil] at h
  exact .seq (.push _ _ _) (.seq (.pop _ _) h)

-- Restoring both markers inserts a nested bit ahead of the current accumulator.
private def wrap : Cmd :=
  .seq (.push .main true) (.seq (shift .left .main) (.push .main true))

private def assemble : Cmd :=
  .seq (.push .main false) (.seq (scan .left wrap) (.push .main true))

private theorem run_assemble (x y : Bits) (s : Deck) :
    Run assemble (layer .left x (onTop y s)) (onTop (pack x.reverse y) s)
      (1 + (8 * x.length + 2 + 1)) := by
  let layout := fun a z ↦ layer .left a (nested z y s)
  have test : ∀ a z, (layout a z).test .left = (!a.isEmpty) := by
    intro a z
    cases a <;> rfl
  have step : ∀ b a z, Run wrap (layout (b :: a) z) (layout a (b :: z)) 7 := by
    intro b a z
    cases z <;> exact .seq (.push _ _ _) (.seq (run_shift _ _ _) (.push _ _ _))
  have h := run_scan .left wrap layout test step x []
  rw [List.append_nil] at h
  refine Run.seq (.push _ _ _) (Run.seq h ?_)
  cases x.reverse <;> exact .push _ _ _

/-- Split a packed word into consecutive frames without scanning the second word. -/
theorem split_top : ∃ p : Cmd, ∀ (x y : Bits) (s : Deck),
    Run p (onTop (pack x y) s) (onTop x (onTop y s)) (100 * (x.length + 1)) := by
  refine ⟨.seq extract (move .left .main), fun x y s ↦ ?_⟩
  have back := run_move .left .main (by decide) x.reverse (onTop y s)
  rw [List.reverse_reverse, List.length_reverse] at back
  exact ((run_extract x y s).seq back).weaken (by omega)

/-- Pack consecutive frames by nesting the first word above the untouched second word. -/
theorem join_top : ∃ p : Cmd, ∀ (x y : Bits) (s : Deck),
    Run p (onTop x (onTop y s)) (onTop (pack x y) s) (100 * (x.length + 1)) := by
  refine ⟨.seq (move .main .left) assemble, fun x y s ↦ ?_⟩
  have back := run_assemble x.reverse y s
  rw [List.reverse_reverse, List.length_reverse] at back
  exact ((run_move .main .left (by decide) x (onTop y s)).seq back).weaken (by omega)

/-- Concatenate the top words by using the second frame as the return accumulator. -/
theorem append_top : ∃ p : Cmd, ∀ (x y : Bits) (s : Deck),
    Run p (onTop x (onTop y s)) (onTop (x ++ y) s) (100 * (x.length + 1)) := by
  refine ⟨.seq (move .main .left) (scan .left (shift .left .main)), fun x y s ↦ ?_⟩
  have back := run_prepend .left .main (by decide) x.reverse y s
  rw [List.reverse_reverse, List.length_reverse] at back
  exact ((run_move .main .left (by decide) x (onTop y s)).seq back).weaken (by omega)

/-- Three transfers reverse the top word and restore both temporary stacks. -/
theorem reverse_top : ∃ p : Cmd, ∀ (x : Bits) (s : Deck),
    Run p (onTop x s) (onTop x.reverse s) (100 * (x.length + 1)) := by
  refine ⟨.seq (move .main .left) (.seq (move .left .right) (move .right .main)),
    fun x s ↦ ?_⟩
  have first := run_move .main .left (by decide) x s
  have middle := run_move .left .right (by decide) x.reverse s
  have last := run_move .right .main (by decide) x s
  rw [List.reverse_reverse, List.length_reverse] at middle
  exact (first.seq (middle.seq last)).weaken (by omega)

end SpectralSoundness.Compute

end
