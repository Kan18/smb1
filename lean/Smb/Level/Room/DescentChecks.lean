import Smb.Level.Room.DescentLast

/-!
# The way down the bonus pipe: the checks of a frame's first half, and of the end of the last frame
-/
namespace Smb.Level.Room
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

def descentLoader : String := loaderHints ++ pipeLoaderHints
/-- The hints of a head: the pause flag, the count and the entrance flag are kept apart. -/
def descentHead : String := walkHints ++ pipeHints ++ "\ntrack 776\ntrack 6de\ntrack 752\nsplitcr 776 80f0 8178\n"

/-- In the last frame the count is not followed. -/
def closing : Follow := { held := untouched }

/-- The count at the start of a frame that is not the last. -/
def stGoing : Cells := [(0x6DE, .set ((List.range 47).map fun i => (i + 2).toUInt8))]
def stLastGo : Cells := [(0x6DE, .set [1])]

/-- At the enemies. -/
def lastGoing : List Box := [{ extEntry 0xAEF6 0xF9 with cells := [(0x1FA, .set [0x77]), (0x1FB, .set [0x81]), (0x1FC, .set [0x10, 0x11, 0x14, 0x15]),
  (0x340, .set [0]), (0x773, .set [0, 6])] }]

/-- At `$B218`, with the count at 0. -/
def lastDown : List Box := [{ extEntry 0xB218 0xF7 with a := .set [0], cells := [(0x1F8, .set [0xF5]), (0x1F9, .set [0xAE]), (0x1FA, .set [0x77]),
  (0x1FB, .set [0x81]), (0x340, .set [0]), (0x752, .set [1]), (0x773, .set [0]), (0x776, .set [0, 0x80])] }]

theorem descent_limits : descent.limitsOk = true := by native_decide
theorem descent_count : descent.puts countCells = true := by native_decide
theorem descent_counts : (gAt descent.G 0x6DE).sub countSet = true := by native_decide
theorem descent_scroll : descent.free Scroll.moved = true := by native_decide
theorem descent_keeps : descent.loadKeeps (0x6DE :: untouched) = true := by native_decide
/-- The loader may be at any column of the level. -/
theorem descent_loads : descent.loadFits 0xFF = true := by native_decide
theorem descent_low : (gAt descent.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true := by native_decide
theorem descent_late : (List.range 0x800).all (fun a => (gAt descent.G a.toUInt16).sub (gAt (lateG descent.world descent.level descent.ev) a.toUInt16)) = true := by
  native_decide
theorem descent_out : descent.world = 0 ∧ descent.level = 0 ∧ descent.ev = [] := by native_decide
theorem descent_spec : descent.spec = oneOne := Area.spec_oneOne descent_out.1 descent_out.2.1 descent_out.2.2

set_option maxRecDepth 100000 in
theorem descent_loader : descent.routineOk descentLoader 0xAF92 0xF9 = true := by native_decide

def descentLoadJ : Joint descent :=
  loadJointIn descent descent_limits (fun _ => True)
    (fun r _ => ⟨_, descent_loads, pageCells_mem (UInt8.le_iff_toNat_le.2 (Nat.le_of_lt_succ (r 0x725).toNat_lt))⟩) (Area.loads descent_loader) (0x6DE :: untouched) descent_keeps

/-- A frame that is not the last, up to the enemies. The game may be paused; if it is not, the count goes down. -/
def goingHead : List (Station descent) :=
  [(.must, pauseJoint descent descent_limits, going), (.gate, markJointAt descent descent_limits 0x8175, going),
    (.opt, scrollJoint descent descent_limits descent_scroll, going), (.must, countJoint descent descent_limits descent_count descent_counts, going)]
/-- The enemies, and the level loader if it is due. -/
def goingTail : List (Station descent) := [(.must, descentLoadJ, going)]

/-- The last frame, up to `$B218`. -/
def lastHead : List (Station descent) :=
  [(.must, pauseJoint descent descent_limits, going), (.gate, markJointAt descent descent_limits 0x8175, closing),
    (.opt, scrollJoint descent descent_limits descent_scroll, closing)]

theorem descent_start : descent.startOk going.held = true := by native_decide
theorem descent_gate : descent.gateOk descentHead going.held = true := by native_decide
theorem descent_head : descent.tripOk descentHead (some (0xAEF6, lastGoing)) none going (cuts2 goingHead) [gateBox stGoing] [] = true := by native_decide
theorem descent_lastHead : descent.tripOk descentHead (some (0xB218, lastDown)) none going (cuts2 lastHead) [gateBox stLastGo] [] = true := by
  native_decide
theorem descent_down : lastDown.all (Area.downOk descent) = true := by native_decide

end Smb.Level.Room
