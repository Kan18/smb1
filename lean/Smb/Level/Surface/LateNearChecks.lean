import Smb.Level.Surface.LateMiss
import Smb.Level.Surface.LateOwn

/-!
# A goomba's turn from `$C8E0` to the collision call, with Mario's cells kept

The pieces between the routines whose results `EnemyBox` and `EnemyPlace` give: the offscreen bits (`$C8E5`), the place on the screen (`$C8E8`), the
box (`$C8EE`). Behind the box come `EnemyToBGCollisionDet` and `EnemiesCollision` (`$C8F1` to `$C8F7`): they leave the boxes and Mario alone. The
drawing routine (`$C8EB`) may erase the slot, and the rest of the turn runs all the same.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- All but `w`, the scratch cells and the stack below the calls. -/
def cellsBut (w : List UInt16) : List UInt16 := ((List.range 0x800).map Nat.toUInt16).filter fun a => 8 ≤ a && !(0x1E0 ≤ a && a ≤ 0x1F7) && !w.contains a
/-- Mario's cells (`keeps`, with his box and the screen's edges), his place on the screen, and his animation's timer. -/
def hisCells : List UInt16 := [0x3AD, 0x3B8, 0x781] ++ keeps
def goneC (k : Foe) : Cells := [(k.on, .set [0]), (k.kind, .set [0]), (k.state, .set [0])]
def attrCell (k : Foe) : UInt16 := 0x3C5 + k.val.toUInt16
def boxCells (k : Foe) : List UInt16 := [unseen k, boxLeft k, boxLeft k + 1, boxRight k, boxRight k + 1]

def plainOk (hints : String) (k : Foe) (pc e : UInt16) (kept : List UInt16) (pre : Cells) (posts : List Cells) : Bool :=
  late.familiesOk hints (.set [k.x]) pc e 0xF7 (famOf kept [tailCase (missTail k) pre posts])

theorem near_attr : ([0, 1] : List Foe).all (fun k => plainOk "" k 0xC8E0 0xC8E5 (cellsBut [attrCell k]) [] [[]]) = true := by native_decide
theorem near_bits : ([0, 1] : List Foe).all (fun k => plainOk (turnR [k.val]) k 0xC8E5 0xC8E8 (cellsBut [0x3D1]) [] [[]]) = true := by native_decide
theorem near_place : ([0, 1] : List Foe).all (fun k => plainOk "" k 0xC8E8 0xC8EB (cellsBut [0x3AE, 0x3B9]) [] [[]]) = true := by native_decide
theorem near_box : ([0, 1] : List Foe).all (fun k => plainOk (turnR [k.val]) k 0xC8EE 0xC8F1 (cellsBut (boxCells k)) [] [[]]) = true := by native_decide

def drawKept (k : Foe) : List UInt16 := hisCells ++ turnStack ++ looks ++ wholeOf (1 - k) ++ placeOf k ++ [8, 0x3AE, 0x3D1]
theorem near_draw : ([0, 1] : List Foe).all (fun k => plainOk (turnR [k.val]) k 0xC8EB 0xC8EE (drawKept k) (liveC k) [goneC k, liveC k]) = true := by native_decide

/-- What is kept of the other slot: all of slot 1 in slot 0's turn; but for its class, slot 0 can change in slot 1's. -/
def otherKept (k : Foe) : List UInt16 := if k = 0 then wholeOf 1 else lookOf 0 ++ placeOf 0
def meetKept (k : Foe) : List UInt16 := hisCells ++ turnStack ++ looks ++ placeOf k ++ otherKept k ++ [8, unseen k, boxLeft k, boxRight k]
def after (k : Foe) (C : Cells) : List Cells := [offC k ++ C, deadC k ++ C, liveC k ++ C]
theorem near_meet0 : [goneC 0, liveC 0].all (fun q => plainOk (turnR [0]) 0 0xC8F1 0xC8F7 (meetKept 0) (q ++ []) (after 0 [])) = true := by native_decide
theorem near_meet1 : [goneC 1, liveC 1].all (fun q => [deadC 0, offC 0, flagC 0].all fun C =>
    plainOk (turnR [0, 1] ++ meetR) 1 0xC8F1 0xC8F7 (meetKept 1) (q ++ C) (after 1 C)) = true := by native_decide
theorem near_meet1_live : [goneC 1, liveC 1].all (fun q => plainOk (turnR [0, 1] ++ meetR ++ allR) 1 0xC8F1 0xC8F7 (meetKept 1) (q ++ liveC 0) (after 1 (liveC 0))) = true := by
  native_decide

/-- What the proof of the turn asks of the lists. -/
def carried (_ : Foe) : List UInt16 := hisCells ++ turnStack ++ looks ++ wholeOf 0 ++ wholeOf 1 ++ [8]
def within (l m : List UInt16) : Bool := l.all m.contains
theorem near_lists : ([0, 1] : List Foe).all (fun k => within (carried k) (cellsBut [attrCell k]) && within (carried k) (cellsBut [0x3D1]) &&
    within (0x3D1 :: carried k) (cellsBut [0x3AE, 0x3B9]) && within (carried k) (cellsBut (boxCells k)) && within (hisCells ++ turnStack ++ looks ++ wholeOf 0 ++ wholeOf 1 ++ [8]) (missKept k) &&
    [cellsBut [attrCell k], cellsBut [0x3D1], cellsBut [0x3AE, 0x3B9], cellsBut (boxCells k), drawKept k, meetKept k].all (·.all (· < 0x800))) = true := by
  native_decide

end Smb.Level.Surface
