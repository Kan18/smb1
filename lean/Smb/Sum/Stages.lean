import Smb.Sum.Check

/-!
# More cuts of a gameplay frame: the pause test, the timers, a change of size, an injury

For frames in which Mario grows, is hurt or dies. As with the cuts in `Smb.Sum.Check`, these are only claims; the proofs that
the instructions do this are in `Smb.Level.Play.Stages`.
-/
namespace Smb.Sum
open Smb Smb.Abs

/-- The values of a cell under a function. -/
def mapVS (g : Global) (b : Box) (a : UInt16) (f : UInt8 → UInt8) : VS := match known g b a with
  | .set l => .set (l.map f)
  | .top => .top

/-- The facts `l` with `v` for the cell `a`, in place of what was known of it. -/
def putC (l : Cells) (a : UInt16) (v : VS) : Cells := Cells.set (l.filter fun d => d.1 != a) a v

/-- The cells of a box lie in RAM. -/
def low (b : Box) : Bool := b.cells.all fun c => decide (c.1 < 0x800)

/-- `$80F0`, where the pause flag `$776` is read for the timers. Nothing happens; there is one box for each value. -/
def pauseCut (g : Global) : Cut where
  pc := 0x80F0
  pre b := match known g b 0x776 with | .set _ => true | .top => false
  after b := match known g b 0x776 with
    | .set l => l.map fun v => { b with cells := putC b.cells 0x776 (.set [v]) }
    | .top => []

/-- `$80F6` to `$811B` with `$747` at 2 or more: `$747` goes down, the frame counter `$09` goes up, the other timers stand. -/
def tickCut (g : Global) : Cut where
  pc := 0x80F6
  pre b := b.p.sub (.set flags) && low b && (match known g b 0x747 with | .set l => l.all (2 ≤ ·) | .top => false)
  after b := [{ b with
    pc := 0x811B, a := .top, p := .set flags,
    cells := putC (putC b.cells 0x747 (mapVS g b 0x747 (· - 1))) 0x09 (mapVS g b 0x09 (· + 1)) }]

/-- `$8119`: the frame counter goes up. -/
def incCut (g : Global) : Cut where
  pc := 0x8119
  pre b := b.p.sub (.set flags) && low b
  after b := [{ b with
    pc := 0x811B, p := .set flags, cells := putC b.cells 0x09 (mapVS g b 0x09 (· + 1)) }]

/-- `moveCut` for the other values `es` of `$0E` in which his routine runs as in normal control. -/
def moveCutAt (g : Global) (es : List UInt8) : Cut where
  pc := 0xB0E9
  pre b := b.s == 0xF7 && b.p.sub (.set flags) && (((0x0E, VS.set es) :: moveStack).all fun c => (known g b c.1).sub c.2) && low b
  after b := [{ b with
    pc := 0xB15A, a := .top, x := .top, y := .top, p := .set flags,
    cells := b.cells.filter fun c => !inRanges moveRanges c.1 }]

/-- The same stretch while his size changes: he stands still, but the screen can scroll. -/
def sizeCut (g : Global) (es : List UInt8) : Cut where
  pc := 0xB0E9
  pre b := b.s == 0xF7 && b.p.sub (.set flags) && (((0x0E, VS.set es) :: (0x70B, .set [1]) :: moveStack).all fun c => (known g b c.1).sub c.2) && low b
  after b := [{ b with
    pc := 0xB15A, a := .top, x := .top, y := .top, p := .set flags,
    cells := b.cells.filter fun c => !inRanges moveRanges c.1 }]

/-- `HandleChangeSize`, `$F0B0` to `$F0C6`: every fourth frame the count `$70D` goes up, and at 10 the change of size ends. -/
def animCut (g : Global) : Cut where
  pc := 0xF0B0
  pre b := b.p.sub (.set flags) && low b && (known g b 0x70B).sub (.set [1]) && (known g b 0x70D).sub (.set ((List.range 10).map Nat.toUInt8)) &&
    (match known g b 0x09 with | .set l => l.all (· &&& 3 == 0) | .top => false)
  after b :=
    let go (y : List UInt8) (z : UInt8) : Box := { b with
      pc := 0xF0C6, a := .top, y := .set y, p := .set flags, cells := putC (putC b.cells 0x70B (.set [z])) 0x70D (.set y) }
    [go ((List.range 9).map fun i => (i + 1).toUInt8) 1, go [0] 0]

/-- `SetPRout`, `$D948` to `$D955`: `$0E` gets one of the values `vs`, Mario's state is set, and all motion stops (`$747`).
It is $B, dying, only with `$756`, his size, at 0. -/
def hitCut (g : Global) (vs : List UInt8) : Cut where
  pc := 0xD948
  pre b := b.p.sub (.set flags) && low b && b.a.sub (.set vs) && b.y.sub (.set [0, 1]) &&
    (!b.a.mem 0xB || (known g b 0x756).sub (.set [0]))
  after b := vs.map fun v => { b with
    pc := 0xD955, a := .set [v], y := .set [0], p := .set flags,
    cells := putC (putC (putC (putC b.cells 0x0E (.set [v])) 0x1D (.set [0, 1])) 0x747 (.set [0xFF])) 0x775 (.set [0]) }

/-- Nothing happens at `pc`; the mode changes. -/
def markAt (pc : UInt16) : Cut where
  pc := pc
  pre _ := true
  after b := [b]

end Smb.Sum
