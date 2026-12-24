import Smb.Level.Room.SideArea

/-!
# The way into the side pipe: the checks of a frame's first half
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

/-- The hints of a head: as in the descent, and he stands on the floor. -/
def sideHints : String := descentHead ++ "track 6fc\ntrack a\ntrack c\npin 1d 1d\npin b5 b5\n"

/-- The count before a frame that is not the last, in two parts, since the solver does not keep larger sets. -/
def stLow : Cells := [(0x6DE, .set ((List.range 0x9F).map fun i => (i + 2).toUInt8))]
def stHigh : Cells := [(0x6DE, .set (0 :: (List.range 0x80).map fun i => (i + 0x80).toUInt8))]

theorem aside_low : (gAt aside.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true := by native_decide
theorem aside_ext : aside.ext.size = 0 := by native_decide
theorem aside_late : (List.range 0x800).all (fun a => (gAt aside.G a.toUInt16).sub (gAt (lateG aside.world aside.level aside.ev) a.toUInt16)) = true := by
  native_decide
theorem aside_out : aside.world = 0 ∧ aside.level = 0 ∧ aside.ev = [] := by native_decide
theorem aside_spec : aside.spec = oneOne := Area.spec_oneOne aside_out.1 aside_out.2.1 aside_out.2.2
theorem aside_down : sideDown.all (Area.downOk aside) = true := by native_decide

theorem aside_start : aside.startOk walking.held = true := by native_decide
theorem aside_gate : aside.gateOk sideHints walking.held = true := by native_decide
theorem aside_headLow : aside.tripOk sideHints (some (0xAEF6, lastGoing)) none walking (cuts2 sideHead) [gateBox stLow] [] = true := by native_decide
theorem aside_headHigh : aside.tripOk sideHints (some (0xAEF6, lastGoing)) none walking (cuts2 sideHead) [gateBox stHigh] [] = true := by native_decide
theorem aside_lastHead : aside.tripOk sideHints (some (0xB218, sideDown)) none walking (cuts2 sideLast) [gateBox stLastGo] [] = true := by
  native_decide

end Smb.Level.Room
