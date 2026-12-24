import Smb.Level.Surface.HaltKit

/-!
# The first half of a frame from normal control in `last`: its cuts

Those of `Area.Kit.runs`, with two changes: behind the movement he does not climb (`moveS`; `near` has that in its bounds), and in front of the push at a wall he may touch the pole (`poleJ`).
-/
namespace Smb.Level.Surface.Halt
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Stride

/-- What the pole writes up to `sta $0E`: the direction he faces, the scroll lock, the enemies' flags, the music, his height and the score's row. -/
def poleW : List (UInt16 × UInt16) := [(0, 0), (0x0E, 0x13), (0x33, 0x33), (0xFC, 0xFC), (0x10F, 0x10F), (0x1F4, 0x1F5), (0x70F, 0x70F), (0x713, 0x713), (0x723, 0x723)]
/-- From `$DE47`, `lda #1`, `sta $33`, to behind `$DE75`, `sta $0E`: he touches the pole. -/
def poleFam : List Family := [⟨poleW, [⟨[], [[(0x0E, .set [4])]]⟩]⟩]
theorem pole_ok : last.familiesOk headHints .top 0xDE47 0xDE77 0xF5 poleFam = true := by native_decide
def poleJ : Joint last := stretchJoint last pole_ok poleW [] [[(0x0E, .set [4])]] (by native_decide) (by decide) (fun _ => True)
  fun _ _ _ _ => ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, fun _ h => absurd h List.not_mem_nil⟩
/-- Behind it; the other checks of the frame may find the pole again, or a hole. -/
def gripped : Follow := { held := loading.held ++ [0x747, 0x70B, 0x756, 0x6DE], loose := [(0x0E, .set [4, 6])] }
/-- The movement: behind it he does not climb. In `near` the bounds of the area say so; `last` has the pole. -/
def moveS : Joint last := altJoint lastKit.moveJ [[(0x1D, .set [0, 1, 2])]]
/-- `runs` without the push at a wall. -/
def foreS : List (Station last) :=
  [(.must, pauseJoint last lastKit.lim, waiting), (.gate, lastKit.incJ, waiting), (.each, moveS, moving [0x756]), (.opt, lastKit.aim, moving [0x756]), (.opt, lastKit.sink, moving [0x756])]
def pushS : Station last := (.opt, pushJoint last lastKit.lim lastKit.push, pushed [0x756])
/-- `runs`, and the pole in front of the push, which is the last thing in a frame. -/
def headS : List (Station last) := foreS ++ [(.opt, poleJ, gripped), pushS]

end Smb.Level.Surface.Halt
