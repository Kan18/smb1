import Smb.Level.Surface.StrollLow

/-!
# A high grab, at any screen edge: where the slide begins

`HighAny`: behind the frame of a grab above `$A2`, with `$0E` = 4, at the height `y`. The screen's left edge is from `lo` to `hi`. Nothing is asked of his size.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Smb.Bound.Sweep (Aligned)
open Map (Known)
open Smb.Bound.SpeedLink (HC hc)

/-- **Behind the frame of a high grab.** -/
structure HighAny (lo hi : UInt16) (y : UInt8) (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  untouched : Untouched c.p.ram
  up : c.p.ram 0x759 = 0
  engine : c.p.ram 0x0E = 4
  /-- `$70B`, `$746`, `$747` are 0. -/
  calm : Known calm c.p.ram
  /-- The blocks at rest, the map from the pole to the castle, and the loader's count. -/
  world : World c.p.ram
  /-- Rows 0 to 7 of the columns 196 to 204; `world` has the rest of the map. -/
  sky : Known clearSky c.p.ram
  climbs : c.p.ram 0x1D = 3
  rest : c.p.ram 0x57 = 0 ∧ c.p.ram 0x705 = 0
  page : c.p.ram 0x6D = 0x0C
  place : c.p.ram 0x86 = 0x59
  face : c.p.ram 0x33 = 1
  one : c.p.ram 0xB5 = 1
  height : c.p.ram 0xCE = y
  span : 0x08 ≤ y ∧ y ≤ 0xA1
  hold : c.p.ram 0x490 = 0xFD ∨ c.p.ram 0x490 = 0xFF
  lock : c.p.ram 0x723 = 1
  area : c.p.ram 0x74E = 1
  /-- The sixth slot has the flag: `$14` is 1, 2 or 3, `$1B` is `$30`. -/
  slot : Known flagSlot c.p.ram
  /-- The flag may already have moved in the frame of the grab. -/
  flag : 0x30 ≤ c.p.ram 0xD4 ∧ c.p.ram 0xD4 ≤ 0x32
  run : c.p.ram 0x783 ≤ 0x18
  dir : c.p.ram 0x45 ∈ ([0, 1, 2, 3] : List UInt8)
  edge : (hc c.p.ram).R = (hc c.p.ram).L + 255
  screen : lo ≤ (hc c.p.ram).L ∧ (hc c.p.ram).L ≤ hi

end Smb.Level.Surface.Home
