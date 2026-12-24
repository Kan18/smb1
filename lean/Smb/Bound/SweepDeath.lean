import Smb.Bound.SweepReloadLeg
import Smb.Level.Pipe.Cap

/-!
# The frame of the death and the first load: the checks

`ownG` is the condition of 1-1's main area once the bonus pipe can be on the screen (`cap`), with `$0E` = 6.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe Smb.Level.Play

def fatal : Area := muted cap [6]

/-- What is known at `$80E4` besides the area's condition. -/
def deathCells : Cells := [(0x1FD, .set [0xA5]), (0x1FE, .set [0x57]), (0x1FF, .set [0x80]), (0x0E, .set [6]), (0x71A, below 5),
  (0x757, .set [0]), (0x340, .set [0]), (0x773, .set [0]), (0x760, .set [0]), (0x75F, .set [0]), (0x75C, .set [0])]

/-- The mask at `$80E7` in the frame of the death. -/
def deathNode (extra : Cells) : Node := heard fatal.G (paint fatal.G (extra ++ deathCells))

def scratch : Cells := forget (span 0 8 ++ span 0x1E0 0x1D ++ span 0x6E4 24 ++ [0x725] ++ span 0x780 0x22)

/-- After the loss of a life: mode 1, task 0. -/
def reloadG : Global := paint (deathNode []).g (scratch ++ [(0x770, .set [1]), (0x772, .set [0]), (0x0E, .set [0]), (0x757, .set [1]),
  (0x75B, .set [0]), (0x750, .set [0x25]), (0x754, .set [1]), (0x756, .set [0]), (0x1F4, .set [5]), (0x1F5, .set [0x9C]),
  (0x75A, below 128), (0x722, .set [0]), (0x747, .set [0]), (0xFC, .set [0x80]), (0x776, .set [0, 0x80])])

/-- After the loss of the last life: mode 3, task 0. -/
def overG : Global := paint (deathNode []).g (scratch ++ [(0x770, .set [3]), (0x772, .set [0]), (0xFC, .set [0x80]), (0x776, .set [0, 0x80])])

def reloads (m : Mark) : Bool := (entry m.node.g).sub (entry reloadG)
def overs (m : Mark) : Bool := (entry m.node.g).sub (entry overG)
/-- The game was paused in this frame, or was paused already. -/
def awaits (m : Mark) : Bool := eqByte m.node.g 0x772 3

def deathOk (extra : Cells) (post : Mark → Bool) : Bool := (parts (deathNode extra)).all (sweeps post dying 60000)

theorem death_checked : deathOk [] (fun m => reloads m || overs m || awaits m) = true := by native_decide

/-- One player with `v` spare lives. -/
def lives (v : UInt8) : Cells := [(0x77A, .set [0]), (0x75A, .set [v])]

theorem life_checked : ([1, 2] : List UInt8).all (fun v => deathOk (lives v) fun m => (reloads m && eqByte m.node.g 0x75A (v - 1)) || awaits m) = true := by
  native_decide

theorem last_checked : deathOk (lives 0) (fun m => overs m || awaits m) = true := by native_decide

/-! ## The first load -/

/-- Behind the upload. -/
def loaded : Node := between 0x80C6 regP (paint reloadG ((0x778, .set [0x10, 0x11, 0x14, 0x15]) :: forget [0, 1, 0x1F8, 0x1F9, 0x1FA, 0x1FB, 0x1FC]))

theorem load_checked : sweeps (pays Reload.rows 154) firstOrd 60000 loaded = true := by native_decide

/-! ## Small facts about the area -/

theorem fatal_hear : hearOk fatal (walkHints ++ pipeHints) = true := by native_decide
theorem fatal_size : ([[], lives 0, lives 1, lives 2].all fun e => decide ((paint fatal.G (e ++ deathCells)).size ≤ 0x800)) = true := by native_decide

theorem fatal_start : cap.startOk [0x0E, 0x71A, 0x757, 0x77A, 0x75A] = true := by native_decide

def fatalMode : Smb.Sum.Follow := { held := [0x0E, 0x71A, 0x757, 0x1FD] }

theorem fatal_begin : cap.startOk (watched [(0x0E, .set [6])] fatalMode) = true := by native_decide

set_option maxRecDepth 100000 in
/-- The frame of the death under the area's condition, for what the masks do not say: the buffers, and what a pause keeps. -/
theorem fatal_frame : cap.frameOk (walkHints ++ pipeHints) [(0x0E, .set [6])] fatalMode [] = true := by native_decide

/-- In every row of the loader's relation the area is the first one. -/
def firstArea (A : Area) : Bool := (List.range A.rels.size).any fun n =>
  A.rels[n]!.rows.all fun r => r.any fun c => c.1 == 0x760 && c.2.sub (.set [0])

theorem fatal_area : firstArea cap = true := by native_decide

end Smb.Bound.Sweep
