import Smb.Level.Surface.GripRoute
import Smb.Level.Surface.GripHead
import Smb.Level.Surface.GripTail3
import Smb.Level.Surface.GripTail4
import Smb.Level.Surface.GripTail6
import Smb.Level.Surface.GripTail8

/-!
# From pixel 3152.5 to the pole: a frame of normal control in `last`, at any size and at any time

`last_frame`: he moves on as in `near` (`SightMove`), or he takes hold of the pole (`Gripped`). `last_whole`: with `Whole`, which he then keeps, or `Grasped`.
`last_on`: the same as `AtPole` in `LaidLast.lean` asks for it.

The cuts (`GripStart`, `GripEnds`) are those of `SightKit` and `SightEnd`, but: he may take hold of the pole in front of the push, and no push comes behind it (`shoveG`); the flag's routine may set `$0E` to 5,
from 4 only (`offJ`). A hammer may hit him on the pole, as `last` does not say that there are none. (The header of `GripKit` is older: it has the pole behind the push, and all hits in normal control only.)
The checks: `GripBand0` to `3`, one for each band of his place behind his movement, and `GripTail3`, `4`, `6`, `8`, one for each `$0E` at the enemies.
-/
namespace Smb.Level.Surface.Grip
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Stride

theorem grip_parts : Halt.Parts last cells st (0xAEF6, ends) sightWait head (withMore [0x755] (lockEnds (foes [0x70B] []))) tail :=
  parts grip_head (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl | rfl | rfl)
    · exact grip_tail3
    · exact grip_tail6
    · exact grip_tail8
    · exact grip_tail4)

variable {c : Plan.Core}

/-- **A frame of normal control in `last`**, short of pixel 3190, whenever it is, with the scroll lock open. -/
theorem last_frame (E : Entry last.Between c) (g : Hale c.p.ram)
    (e8 : c.p.ram 0x0E = 8) (z7 : c.p.ram 0x747 = 0) (z0 : c.p.ram 0x70B = 0) (free : c.p.ram 0x723 = 0) (task : c.p.ram 0x746 = 0) (short : pace c.p.ram < 816640)
    (low : 2683 ≤ Scroll.screen c.p.ram) (high : Scroll.screen c.p.ram ≤ 3940) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry last.Between c' ∧
      (SightStill c.p.ram c'.p.ram ∧ c'.p.ram 0x0E = 8 ∨ SightMove c.p.ram c'.p.ram ∧ c'.p.ram 0x0E ≠ 4 ∧ c'.p.ram 0x0E ≠ 5 ∨ Gripped c.p.ram c'.p.ram) :=
  parts_frame grip_parts E g e8 z7 z0 free task short low high

/-- **The same for whoever is `Whole`**: he moves on (`Goes`: `Whole` stays, if he is left of pixel `p` behind the frame), or he takes hold of the pole (`Grasped`). -/
theorem last_whole {p : Nat} (hp : p ≤ 3200) (E : Entry last.Between c)
    (W : Wide.Whole p c.p.ram) (e8 : c.p.ram 0x0E = 8) (z7 : c.p.ram 0x747 = 0) (z0 : c.p.ram 0x70B = 0) (free : c.p.ram 0x723 = 0) (task : c.p.ram 0x746 = 0)
    (short : placeR c.p.ram < 816640) (low : 2683 ≤ Scroll.screen c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry last.Between c' ∧
      (c'.p.ram 0x0E ≠ 4 ∧ c'.p.ram 0x0E ≠ 5 ∧ Goes p c.p.ram c'.p.ram ∨ Grasped c.p.ram c'.p.ram) :=
  parts_whole grip_parts hp E W e8 z7 z0 free task short low

/-- **`last_whole` as `AtPole` in `LaidLast.lean` asks for it**: if he is still in normal control behind the frame, he is `Whole` and the screen has not gone back. -/
theorem last_on (E : Entry last.Between c) (W : Wide.Whole 3162 c.p.ram) (e8 : c.p.ram 0x0E = 8) (z7 : c.p.ram 0x747 = 0) (z0 : c.p.ram 0x70B = 0) (free : c.p.ram 0x723 = 0)
    (task : c.p.ram 0x746 = 0) (left : placeR c.p.ram < 3162 * 256) (low : 2683 ≤ Scroll.screen c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry last.Between c' ∧
      (c'.p.ram 0x0E = 8 → placeR c'.p.ram < 3162 * 256 → Wide.Whole 3162 c'.p.ram ∧ Scroll.screen c.p.ram ≤ Scroll.screen c'.p.ram) := by
  obtain ⟨s, x⟩ := last_whole (by decide) E W e8 z7 z0 free task (by omega) low
  refine ⟨s, fun m c' t => ?_⟩
  obtain ⟨m1, E', h⟩ := x m c' t
  refine ⟨m1, E', fun k left' => ?_⟩
  rw [screen_left, screen_left]
  rcases h with ⟨_, _, h⟩ | h
  · cases h with
    | still _ w _ e => exact ⟨w, by rw [e]; exact Nat.le_refl _⟩
    | move _ w _ _ e => exact ⟨w left', e⟩
  · have := h.engine
    rw [k] at this; exact absurd this (by decide)

#print axioms last_on
#print axioms last_frame
#print axioms last_whole
end Smb.Level.Surface.Grip
