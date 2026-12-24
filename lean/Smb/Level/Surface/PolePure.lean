import Smb.Level.Surface.PoleGrab
import Smb.Exec.PoleBase

/-!
# The collision at the foot of the flagpole, as a function of five cells

With the map `Base` every tile the collision reads is `poleMap` of a cell given by his pixel `x` and height `y`. So what it does to him is a function of `x`, `y`,
the speeds `$57` = `v` and `$9F` = `vy`, `$45` = `md`, and his size (`hd`, `sd`: how far below `y` the head and the upper side probes are). `Pole*` below is that
function; the theorems about it hold for every value of the cells (`bv_decide`). `Smb.Level.Surface.PoleMeets` ties it to `bgcApply`.
-/
namespace Smb.Level.Surface
open Smb Smb.Model.Play Smb.Routine
set_option maxRecDepth 12000

def tileAt (x y dx dy : UInt8) : UInt8 := poleMap (cellAt x y dx dy)

/-- The tile under his feet: the left one, or if there is none the right one. -/
def poleFoot (x y : UInt8) : UInt8 := bif tileAt x y 3 0x20 == 0 then tileAt x y 0x0C 0x20 else tileAt x y 3 0x20
def poleBump (x y vy hd : UInt8) : Bool := tileAt x y 8 hd != 0 && decide (0x80 ≤ vy) && decide (4 ≤ y &&& 0x0F)
/-- `$9F` behind the check of his head. -/
def poleHead (x y vy hd : UInt8) : UInt8 := bif poleBump x y vy hd then 1 else vy
def poleSolid (x y vy hd : UInt8) : Bool := poleFoot x y != 0 && decide (poleHead x y vy hd < 0x80)
def poleLands (x y vy hd : UInt8) : Bool := poleSolid x y vy hd && decide (y &&& 0x0F < 5)
def poleStops (x y vy hd : UInt8) : Bool := poleSolid x y vy hd && decide (5 ≤ y &&& 0x0F)
def poleY (x y vy hd : UInt8) : UInt8 := bif poleLands x y vy hd then y &&& 0xF0 else y
/-- The wall his sides find: 2 on his left, 1 on his right, 0 none, or the pole. -/
def poleSide (x y sd : UInt8) : UInt8 :=
  bif upperHit (tileAt x y 2 sd) then 2 else bif tileAt x y 2 0x18 != 0 then (bif climbable (tileAt x y 2 0x18) then 0 else 2)
  else bif upperHit (tileAt x y 0x0D sd) then 1 else bif tileAt x y 0x0D 0x18 != 0 then (bif climbable (tileAt x y 0x0D 0x18) then 0 else 1) else 0
def poleWall (x y vy md hd sd : UInt8) : UInt8 := bif poleStops x y vy hd then md else poleSide x (poleY x y vy hd) sd
/-- He is pushed out of the wall, and stopped. -/
def polePush (x y v vy md hd sd : UInt8) : Bool :=
  (poleStops x y vy hd || poleSide x (poleY x y vy hd) sd != 0) &&
    (bif poleWall x y vy md hd sd == 1 then v &&& 0x80 == 0 else (v - 1) &&& 0x80 != 0)
def poleX (x y v vy md hd sd : UInt8) : UInt8 :=
  bif polePush x y v vy md hd sd then (bif poleWall x y vy md hd sd == 1 then x - 1 else x + 1) else x

/-! ## `Smb.Exec.PoleBase.base`, on bytes -/

def push8 (right : Bool) (v : UInt8) : Bool := bif right then decide (v < 128) else (v == 0 || decide (128 < v))
/-- Which push `base` makes: 0 none, 1 out of a wall on his right, 2 on his left. -/
def base8 (x : UInt8) (low feet up : Bool) (v : UInt8) (right : Bool) : UInt8 :=
  bif feet && !(up && !(0x58 ≤ x && x ≤ 0x67)) && 0x54 ≤ x && x ≤ 0x6C then (bif push8 right v then (bif right then 1 else 2) else 0)
  else bif low && 0x5E ≤ x && x ≤ 0x6D then (bif push8 false v then 2 else 0)
  else bif low && 0x53 ≤ x && x ≤ 0x62 then (bif push8 true v then 1 else 0)
  else 0
def push3 (k : UInt8) : Int × Bool := if k = 0 then (0, false) else if k = 1 then (-1, true) else (1, true)

open Smb.Exec.PoleBase in
theorem base_bytes : ((List.range 64).all fun n => (List.range 256).all fun v => bools.all fun l => bools.all fun f => bools.all fun u => bools.all fun r =>
    base ((3136 + n : Nat) : Int) l f u v.toUInt8 r == push3 (base8 (0x40 + n.toUInt8) l f u v.toUInt8 r) &&
      risesOn ((3136 + n : Nat) : Int) u == (u && !(0x58 ≤ 0x40 + n.toUInt8 && 0x40 + n.toUInt8 ≤ 0x67)) &&
      beside (((3136 + n : Nat) : Int) * 16) == (0x40 + n.toUInt8 < 0x54 || 0x6D ≤ 0x40 + n.toUInt8)) = true := by native_decide

/-! ## What it does -/

theorem pole_tiles (a : UInt16) : poleMap a = 0 ∨ poleMap a = 0x25 ∨ poleMap a = 0x54 ∨ poleMap a = 0x61 := by unfold poleMap; bv_decide

/-- `$A5` or more: the push is `base`'s. -/
theorem pole_push {x y v vy md hd sd : UInt8} (x1 : 0x40 ≤ x) (x2 : x < 0x80) (y1 : 0xA5 ≤ y) (y2 : y ≤ 0xB4) (box : (hd = 4 ∧ sd = 8) ∨ (hd = 0x12 ∧ sd = 0x18))
    (dn : 0xB0 ≤ y → vy < 0x80) :
    poleX x y v vy md hd sd = (let k := base8 x (decide (0xA8 ≤ y)) (decide (y < 0xB0)) (decide (0x80 ≤ vy)) v (md == 1)
      if k = 0 then x else if k = 1 then x - 1 else x + 1) ∧
    polePush x y v vy md hd sd = (base8 x (decide (0xA8 ≤ y)) (decide (y < 0xB0)) (decide (0x80 ≤ vy)) v (md == 1) != 0) := by
  unfold poleX polePush poleWall poleSide poleY poleStops poleLands poleSolid poleHead poleBump poleFoot tileAt poleMap cellAt upperHit climbable climbExt base8 push8
  simp only [bne] at *
  bv_decide

/-- Heights: down to `$B0` he does not land, there he does. -/
theorem pole_row {x y vy hd : UInt8} (x1 : 0x40 ≤ x) (x2 : x < 0x80) (y1 : 0xA5 ≤ y) (y2 : y ≤ 0xB4) (h : hd = 4 ∨ hd = 0x12) (dn : 0xB0 ≤ y → vy < 0x80) :
    poleLands x y vy hd = decide (0xB0 ≤ y) := by
  unfold poleLands poleSolid poleHead poleBump poleFoot tileAt poleMap cellAt; simp only [bne]; bv_decide

/-- His head. -/
theorem pole_head {x y vy hd : UInt8} (x1 : 0x40 ≤ x) (x2 : x < 0x80) (y1 : 0xA5 ≤ y) (y2 : y < 0xB0) (h : hd = 4 ∨ hd = 0x12) :
    poleBump x y vy hd = (decide (0x80 ≤ vy) && decide (0x58 ≤ x) && decide (x ≤ 0x67)) := by
  unfold poleBump tileAt poleMap cellAt; simp only [bne]; bv_decide

/-- `$A0` to `$A4`: he lands, or he is still on the way up, or he ends beside the block. -/
theorem pole_top {x y v vy md hd sd : UInt8} (x1 : 0x40 ≤ x) (x2 : x < 0x80) (y1 : 0xA0 ≤ y) (y2 : y ≤ 0xA4) (box : (hd = 4 ∧ sd = 8) ∨ (hd = 0x12 ∧ sd = 0x18)) :
    poleLands x y vy hd = true ∨ 0x80 ≤ poleHead x y vy hd ∨ poleX x y v vy md hd sd < 0x54 ∨ 0x6D ≤ poleX x y v vy md hd sd := by
  unfold poleX polePush poleWall poleSide poleY poleStops poleLands poleSolid poleHead poleBump poleFoot tileAt poleMap cellAt upperHit climbable climbExt
  simp only [bne] at *
  bv_decide

/-- He stays on the screens the map covers. -/
theorem pole_x (x y v vy md hd sd : UInt8) : poleX x y v vy md hd sd = x ∨ (polePush x y v vy md hd sd = true ∧
    (poleX x y v vy md hd sd = x - 1 ∨ poleX x y v vy md hd sd = x + 1)) := by
  unfold poleX; cases polePush x y v vy md hd sd <;> cases poleWall x y vy md hd sd == 1 <;> simp

end Smb.Level.Surface
