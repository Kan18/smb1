import Smb.Bound.SweepRiseOrder

/-!
# What the load of the bonus room leaves alone: the executable checks

The masks of `SweepRoomMasks` forget the cells of `carried` and the digits of the game timer. Here every handler run from one of
these masks is swept once more, with a test on each instruction: it writes none of these cells. Only the run that gives control
takes one unit off the game timer (`$B78B` to `$B795`); that stretch is swept for each of the 999 counts.
-/
namespace Smb.Bound.Sweep
open Smb.Abs

def spared : List UInt16 := (carried.map (·.1)).filter (fun a => a != 0x75B && a != 0x769) ++ [0x7F8, 0x7F9, 0x7FA]
def spares (n : Node) : Bool := writesIn (fun a => !spared.contains a) n

/-- A sweep up to the tail, with a test on every instruction. The area clear may be on the way. -/
def keeping (ord : Order) (keep : Node → Bool) : Scan := { ordered ord with good := fun n => gate n && keep n }

/-- A sweep up to the first of some instructions, with a test on every instruction. -/
def halting (ord : Order) (stops : List UInt16) (keep : Node → Bool) : Scan := { ordered ord with
  stop := fun n => stops.contains n.reg.pc
  good := fun n => gate n && n.reg.pc != 0x90CC && n.reg.pc != 0x8178 && keep n }

/-- The timers behind the regular ones do not run: these are 0. -/
def idle : Cells := (span 0x7A2 5).map fun a => (a, .set [0])
def idled (g : Global) : Node := between 0x808F plainP (paint g idle)

/-! ## The stretch that takes one off the game timer -/

def modifiers : Cells := (span 0x134 6).map fun a => (a, .set [0])
def tens : VS := .set ((List.range 10).map Nat.toUInt8)
def digits (n : Nat) : Cells := [(0x7F8, .set [(n / 100).toUInt8]), (0x7F9, .set [(n / 10 % 10).toUInt8]), (0x7FA, .set [(n % 10).toUInt8])]
/-- What the stretch needs besides the digits. -/
def takeCells : Cells := [(0x770, .set [1]), (0x75F, .set [0]), (0x75C, .set [0]), (0x0E, .set [8])] ++ modifiers
/-- What it writes. -/
def takes (a : UInt16) : Bool := (0x133 ≤ a && a ≤ 0x139) || (0x7F5 ≤ a && a ≤ 0x7FA) || a == 0x1F6 || a == 0x1F7

def takeNode (n : Nat) : Node := { between 0xB78B regP (paint (Array.replicate 0x800 .top) (takeCells ++ digits n)) with
  reg := { pc := 0xB78B, s := 0xF7, a := .top, x := .top, y := .top, p := regP, cells := [] } }

/-- One count. -/
def takeOk (n : Nat) : Bool := quiet (takeNode n).g &&
  passes (halting steady [0xB795] (writesIn takes)) 4000 (takeNode n) fun m =>
    quiet m.node.g && m.node.reg.s == 0xF7 && m.node.reg.p.sub regP && (takeCells ++ digits (n - 1)).all fun c => (gAt m.node.g c.1).sub c.2
def takesOk : Bool := (List.range 999).all fun n => takeOk (n + 1)

/-- The node at the start of the stretch. -/
def takeDoor (n : Node) : Bool := n.g.size == 0x800 && n.reg.s == 0xF7 && n.reg.p.sub regP && takeCells.all (fun c => (gAt n.g c.1).sub c.2) && excludes n.g 0x7F8 0

/-- The node behind it. -/
def taken (n : Node) : Node := { between 0xB795 regP (paint n.g (forget [0x133, 0x1F6, 0x1F7, 0x7F5, 0x7F6, 0x7F7] ++ modifiers ++
    [(0x7F8, tens), (0x7F9, tens), (0x7FA, tens)])) with reg := { pc := 0xB795, s := 0xF7, a := .top, x := .top, y := .top, p := regP, cells := [] } }

/-! ## The masks -/

def waits (n : Node) : Bool := (gAt n.g 0x0E).sub (.set [0, 7])

/-- A run in which the entrance goes on. Behind the sound engine it ends at the tail with `$0E` still 0 or 7, or one is taken off
and it ends with `$0E = 8`. -/
def entranceKeeps (n : Node) : Bool :=
  passes (halting steady [0x80E4] spares) 3000 (idled n.g) fun m =>
    quiet m.node.g && soundDoor fallDoor m.node && passes (halting playing [0xB78B, 0x8178] spares) 60000 (heard fallDoor.g m.node.g) fun m =>
      if m.node.reg.pc == 0x8178 then back m && waits m.node
      else quiet m.node.g && takeDoor m.node && passes (halting playing [0x8178] spares) 60000 (taken m.node) fun m => back m && eqByte m.node.g 0x0E 8

def rowKeeps (n : Node) : Bool := entryOk n && quiet n.g && waits n &&
  if eqByte n.g 0x772 3 then entranceKeeps n else passes (keeping steady spares) 60000 (idled n.g) fun m => back m && waits m.node

/-- The first run, behind the upload. -/
def firstOrder : Order := tuned (melody silent) roomOrd
def firstNode : Node := ⟨leaving.reg, paint leaving.g idle⟩
def firstKeeps : Bool := passes (keeping firstOrder spares) 60000 firstNode back

/-- The masks from number `i * 23` on, 23 of them. -/
def keepsPart (rows : List Ranked) (i : Nat) : Bool := ((rows.drop (i * 23)).take 23).all fun r => rowKeeps r.2

end Smb.Bound.Sweep
