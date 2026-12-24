import Smb.Level.Surface.FairCuts
import Smb.Level.Surface.UnitSteerClock

/-!
# The first half of a frame, for his height and vertical speed: what is followed

Three stretches, each checked by itself: from the pause test (`$80F0`) to the call of the game (`$8175`), where only the timers matter; from there through his routine to the return
of his collision with the blocks (`$B15D`), where the work is; and from there to the enemies (`$AEF6`). Normal control only: an interrupted Mario is not followed.
The slots of the enemies are followed as in `lateHead`, so that `Herd` goes along.
-/
namespace Smb.Level.Surface.Falling
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

def fairR : String := lastHints ++ pole ++ slide
/-- `$DC64` changes `$1D` unless he is in the air already (3 stays 3 only for the solver if its values are kept apart); the sign of `$9F` is known from there on. His size
(`$EB`) and the caller of the coin on top of a block (`$1F0`) are kept apart, or a probe reads past the buffer and a return goes nowhere. -/
def runS : String := "\ntrack 9f\nsplitcb 1d dc64 dc86 1 2 3\nsplitcb 9f dc64 dcf5 1 80\nreads dee8 0-1 b e 86 6d6 757 75d 340\nsplitcb eb dc64 dd5c 7 e\npsplity e3e8\nsplitcb 1f0 be1f be40 50\n"
def runR : String := fairR ++ runS

/-- The timers that matter (the freeze and the stomps), and whether his size changes. -/
def calm : List UInt16 := [0x747, 0x791, 0x70B]
def clock : List UInt16 := 0x0E :: calm
/-- His place and horizontal speed: only the push out of a wall changes them behind his movement. And the edges of the screen, his box, his size and the game's time. -/
def going : List UInt16 := 0x57 :: Play.his ++ [0x71A, 0x71C, 0x4AC, 0x4AD, 0x4AE, 0x4AF, 0x756, 0x7F8, 0x7F9, 0x7FA]
/-- The frame counter: it goes up before his routine and stays behind it. -/
def count9 : List UInt16 := [9]
/-- Up to his routine. -/
def idle : Follow := { held := vert ++ 0x1D :: clock ++ going ++ headKept.held }
/-- Behind it. -/
def flying : Follow := { held := vert ++ clock ++ going ++ headKept.held ++ count9, loose := [(0x1D, .set [1, 2])] }
/-- On the pole. -/
def gripping : Follow := { held := 0x0E :: headKept.held }
/-- Behind the collision: he may go into a pipe or get to the castle's door. -/
def gliding : Follow := { held := vert ++ 0x1D :: calm ++ going ++ headKept.held ++ count9, loose := [(0x0E, .set [6])] }
/-- He takes hold of the pole (`$DE47` to `$DE77`): `$0E` = 4. -/
def poleW : List (UInt16 × UInt16) := [(0, 0), (0x0E, 0x0E), (0x33, 0x33), (0xFC, 0xFC), (0x10F, 0x10F), (0x1E0, 0x1F5), (0x70F, 0x70F), (0x713, 0x713), (0x723, 0x723)]
def poleFam : List Family := [⟨poleW, [⟨[(0x0E, .set [3, 8])], [[(0x0E, .set [4])]]⟩]⟩]
theorem pole_ok : late.familiesOk headHints .top 0xDE47 0xDE77 0xF5 poleFam = true := by native_decide
def poleJ : Joint late := stretchJoint late pole_ok poleW [(0x0E, .set [3, 8])] [[(0x0E, .set [4])]] (by native_decide) (by decide) (fun _ => True) fun _ _ _ h =>
  ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, h⟩

/-! ## To the call of the game -/

/-- The pause test, and the timers' loop. -/
def gateJs : List (Station late) := [(.must, pauseJoint late late_limits, idle), (.gate, Steer.tickJ, idle)]
/-- Where the game's routines are called from. -/
def midC : Cells := [(0x1FC, .set [0x10, 0x11, 0x14, 0x15]), (0x340, .set [0]), (0x773, .set [0, 6])]
def midBox (l : Cells) : Box := { extEntry 0x8175 0xFB with cells := sorted (l ++ midC) }
def wayOk : Bool := late.tripOk headHints (some (0x8175, [midBox [(0x747, .set [0])]])) none idle (cuts2 gateJs) [gateBox [(0x747, .set [0])]] []

/-! ## His routine and the collision -/

/-- The test of the feet (`$DCF8`), that of the sides (`$DD60`) and a coin (`$DE05`; `$BE33` on top of a block) are marked, so that each is gone through once.
Behind the coin the digits' routine is jumped to, at the level `$F5` of the collision. -/
def collides : List (Station late) :=
  [(.opt, signJ, flying), (.opt, ceilingJ, flying), (.opt, (markJointAt late late_limits 0xBE33).atLevel 0xF5, flying), (.opt, blockJ, flying), (.opt, brickJ, flying), (.opt, latePowerJ, flying),
    (.opt, markJointAt late late_limits 0xDCF8, flying), (.opt, landJ, flying), (.opt, markJointAt late late_limits 0xDD60, flying),
    (.opt, pushJ, flying), (.opt, (markJointAt late late_limits 0xDE05).atLevel 0xF5, flying), (.opt, poleJ, gripping)]

/-- He may be in one of the ways `$0E` says. -/
def stateC : Cells := [(0x1D, .set [0, 1, 2])]
/-- Normal control. -/
def playC : Cells := (0x0E, .set [8]) :: (0x747, .set [0]) :: (0x70B, .set [0]) :: stateC

/-- The return address of his routine. -/
def homeC : Cells := [(0x1F8, .set [0xF5]), (0x1F9, .set [0xAE])]
/-- Behind the collision. -/
def backBox : Box := { extEntry 0xB15D 0xF7 with cells := sorted (homeC ++ bodyC) }
/-- Behind his movement. -/
def behindC : Cells := (0x0E, .set [8]) :: (0x747, .set [0]) :: (0x70B, .set [0]) :: (homeC ++ bodyC)
def behindBox : Box := { extEntry 0xB15A 0xF7 with cells := sorted behindC }
def goOk : Bool := late.tripOk fairR (some (0xB15A, [behindBox])) none idle (cuts2 [(.must, goJ, flying)]) [midBox playC] []
/-- **The slow check**: the collision. -/
def runOk : Bool := late.tripOk runR (some (0xB15D, [backBox])) none flying (cuts2 collides) [behindBox] []

/-! ## Behind the collision -/

def endBox (l : Cells) : Box := { extEntry 0xAEF6 0xF9 with cells := sorted (l ++ bodyC) }
def glideOk : Bool := late.tripOk fairR (some (0xAEF6, [endBox []])) none gliding [] [{ backBox with cells := sorted ((0x0E, .set [3, 4, 8]) :: homeC ++ bodyC) }] []

end Smb.Level.Surface.Falling
