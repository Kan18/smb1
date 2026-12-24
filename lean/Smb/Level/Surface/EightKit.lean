import Smb.Level.Surface.HaltKit
import Smb.Level.Surface.LateKit

/-!
# The second half of a frame from the grab, from a pipe or from a hole, with `$CE`

What is followed is `$0E`, `$747` and `$CE`. Nothing is asked of his size, of `$747` or of `$70B`: he may be hurt, grow small or die, or slide on to the foot of the pole; the cut at
the end of the slide says that he held the pole before it. `EightTail3`, `EightTail4` and `EightTail6` are the three checks.
-/
namespace Smb.Level.Surface.Eighth
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Smb.Level.Surface.Halt

/-- `$B8A8`, `lda #5`, `sta $0E`: only from `$0E` = 4. -/
def footFam : List Family := [⟨[(0x0E, 0x0E)], [⟨[(0x0E, .set [4])], [[(0x0E, .set [5])]]⟩]⟩]
theorem foot_ok : last.familiesOk headHints .top 0xB8A8 0xB8AC 0xF7 footFam = true := by native_decide
def footJ : Joint last := stretchJoint last foot_ok [(0x0E, 0x0E)] [(0x0E, .set [4])] [[(0x0E, .set [5])]] (by native_decide) (by decide) (fun _ => True)
  fun _ _ _ h => ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, h⟩

def three : List UInt16 := [0x0E, 0x747, 0xCE]
theorem three_load : last.loadKeeps three = true := by native_decide
def pageJ : Joint last := loadJointIn last last_limits (fun _ => True)
  (fun r _ => ⟨_, last_loads, pageCells_mem (UInt8.le_iff_toNat_le.2 (Nat.le_of_lt_succ (r 0x725).toNat_lt))⟩) (Area.loads last_loader) three three_load
def mode3 : Follow := { held := three }
def anyHit : Joint last := hitJoint last last_limits [9, 0xA, 0xB, 0xC] lastKit.hitL
def tailG : List (Station last) := [(.opt, anyHit, mode3), (.opt, anyHit, mode3), (.opt, footJ, mode3), (.must, pageJ, mode3)]
def elseB (e : UInt8) : Box := { extEntry 0xAEF6 0xF9 with cells := (0x0E, .set [e]) :: bodyC }
/-- The check for one value of `$0E` at the enemies. -/
def TailG (e : UInt8) : Prop := last.tripOk (tailHints ++ slide) none none mode3 (cuts2 tailG) [elseB e] [] = true

end Smb.Level.Surface.Eighth
