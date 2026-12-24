import Smb.Level.Surface.GrabKit
import Smb.Level.Play.EndingCuts

/-!
# The first half of a frame in which someone may take the pole: its cuts

It goes from any `$0E` of 8 to `$C`, wherever he is and whatever his size. Behind `grabJ`, `on` keeps what the slide needs.
-/
namespace Smb.Level.Surface.Grab
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-! ## The first half -/

/-- Before the grab the scroll lock stays, too. -/
def ground : Follow := { held := [0x723], loose := [(0x0E, freeV)] }
def on : Follow := { held := 0x57 :: 0x756 :: gripped }
/-- The lookups of his side keep the column 6 and the pole's tiles apart, up to the pole's code; `$B5` is known from `seesJ` on. -/
def side : String := "track b5\nsplitab dd95 de47 10 12 23 24 25 26\nsplitcb 3 dd95 de47 10 12 23 24 25 26\nsplitab debd dec3 10 12 23 24 25 26\nsplitcb 6 debd dec3 6 7\n" ++
  "splitcb 6 dd95 de47 6 7\nsplitcb b5 dc64 de47 1 2 82\nsplitcb b5 b15a b181 1 2 82\n"
/-- Where the collision begins: he is on the screen, or not (and then nothing collides). Here and not at its `lda $B5` (`$DC86`), which someone dying does not come to. -/
def seenC : List Cells := [[(0xB5, .set [1])], [(0xB5, .set [0])], [(0xB5, fromTo 2 0x81)], [(0xB5, fromTo 0x82 0xFF)]]
def goneC : List Cells := seenC.drop 1
theorem seen_all : (allBytes.all fun u => !(gAt last.G 0xB5).mem u || seenC.any fun l => l.all fun d => d.2.mem u) = true := by native_decide
theorem seenC_only : (seenC.all fun l => l.all fun d => d.1 == 0xB5) = true := by native_decide
def seesJ : Joint last := (forkJoint last last_limits 0xDC64 seenC fun r m => by
  have h := List.all_eq_true.1 seen_all _ (Play.mem_allBytes (r 0xB5))
  simp only [m.glob 0xB5, Bool.not_true, Bool.false_or, List.any_eq_true, List.all_eq_true] at h
  obtain ⟨l, hl, h⟩ := h
  have e := List.all_eq_true.1 seenC_only l hl
  simp only [List.all_eq_true, beq_iff_eq] at e
  exact ⟨l, hl, fun d hd => by rw [e d hd]; exact h d hd⟩).atLevel 0xF5
/-- Below the screen, `PlayerHole`, behind the collision, sets the scroll lock. Whoever is there does not hold the pole: `$B5` is not 1. -/
def holeJ : Joint last := factJoint last last_limits 0xB181 goneC
def headH : String := lastHints ++ pole ++ side
def headJ : List (Station last) :=
  [(.must, pauseJoint last last_limits, ground), (.gate, markJointAt last last_limits 0x8175, ground), (.opt, scrollJoint last last_limits last_scroll, ground),
    (.opt, seesJ, ground), (.opt, sinkJoint last last_limits last_puts, ground), (.opt, grabJ, on), (.opt, holeJ, loose)]
def stG (vs : List UInt8) : Cells := [(0x0E, .set vs), (0x746, .set [0])]
/-- The check of the first half from some of the values of `$0E`. -/
def headOk (vs : List UInt8) : Bool := last.tripOk headH (some (0xAEF6, grabEnd)) none ground (cuts2 headJ) [gateBox (stG vs)] []


end Smb.Level.Surface.Grab
