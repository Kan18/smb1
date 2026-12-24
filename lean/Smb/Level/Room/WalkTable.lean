import Smb.Level.Room.WalkStep
import Smb.Level.Room.Open

/-!
# The bonus room: his part of a frame

`room_walked` is `moved_collided` in `openRoom`: its two checks are run here. The room has the level's event `oneOne`.
-/
namespace Smb.Level.Room
open Smb Smb.Plan Smb.Goal Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Model.Game Smb.Movement
open Smb.Bound.LaunchMotion Smb.Bound.SurfaceTiming Smb.Bound.RoomPaths
open Smb.Model.Game.BonusCoinLink (tR bufMapOf)
open Smb.Goal.BonusFaithDP (RoomBuf)

/-- The cells that the collision may write in the room: his own, the score and the VRAM buffer, the block buffer, the bumped block's. -/
def hitRanges : List (UInt16 × UInt16) :=
  [(0x0, 0x8), (0xE, 0xE), (0x1D, 0x1D), (0x26, 0x27), (0x30, 0x32), (0x57, 0x57), (0x60, 0x61), (0x6D, 0x6D), (0x76, 0x77),
   (0x80, 0x82), (0x86, 0x86), (0x8F, 0x90), (0x99, 0x9B), (0x9F, 0x9F), (0xA8, 0xA9), (0xB2, 0xB4), (0xBE, 0xBF), (0xC8, 0xCA),
   (0xCE, 0xCE), (0xD7, 0xD8), (0xE1, 0xE3), (0xEB, 0xEB), (0xFE, 0xFF), (0x133, 0x139), (0x1E7, 0x1F7), (0x300, 0x33F), (0x341, 0x34B),
   (0x3C4, 0x3C4), (0x3E4, 0x3EB), (0x3EE, 0x3EE), (0x433, 0x433), (0x43C, 0x43D), (0x484, 0x484), (0x490, 0x490), (0x500, 0x69F),
   (0x6B7, 0x6B7), (0x6DE, 0x6DE), (0x748, 0x748), (0x75A, 0x75A), (0x75E, 0x75E), (0x773, 0x773), (0x784, 0x785), (0x7DD, 0x7F4)]

theorem open_limits : openRoom.limitsOk = true := by native_decide
set_option maxRecDepth 100000 in
theorem open_move : openRoom.moveOk frameHints = true := by native_decide
set_option maxRecDepth 100000 in
theorem open_collide : openRoom.collideOk frameHints hitRanges = true := by native_decide

/-- **His part of a frame of play in the bonus room**, from `$B0E9` to `$B15D`: small Mario makes the step `tStepF`. -/
theorem room_walked {c : Plan.Core} (h : At 0xB0E9 0xF7 c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h8 : c.p.ram 0x0E = 8)
    (hs : FrameOk 0xF7 c.p.ram) (m : openRoom.Mem c.p.ram) (ctl : Controls c.p.ram) (sm : Small c.p.ram)
    (empty : c.p.ram 0x340 = 0) (room : RoomBuf (bufMapOf c.p.ram)) {t : T} (timed : tR c.p.ram = terrainTimers t)
    (free : Free (bufMapOf c.p.ram) (input c.p.ram) t) :
    Thru oneOne V c fun d => At 0xB15D 0xF7 d ∧ d.p.regs.p &&& 0x3C = 0x24 ∧ openRoom.Mem d.p.ram ∧
      (∀ i, i < 0x800 → inRanges moveRanges i = false → inRanges hitRanges i = false → d.p.ram i = c.p.ram i) ∧
      Walked c.p.ram (input c.p.ram) t d.p.ram := by
  have r := moved_collided open_limits open_move open_collide h hf h8 hs m ctl sm empty room timed free
  rwa [openRoom_spec] at r

#print axioms room_walked
end Smb.Level.Room
