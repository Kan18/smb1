import Smb.Bound.SweepSeal
import Smb.Sum.Check

/-!
# Reusing a checked frontier as a game area entrance

All checks below operate on RAM *masks*, not the states from the sample
movie. They are sufficient tests; failure requests a more precise mask.
`areaTest` has the same text parser as `Level.Play.Area.ofText` and can
be computed without loading any of the gameplay proof tables.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Sum

abbrev Layout := List (UInt16 × UInt8)

def exactly (s : Node) (cells : Layout) : Bool :=
  cells.all fun c => eqByte s.g c.1 c.2

def maskFits (s : Node) (g : Global) : Bool :=
  (List.range g.size).all fun n => (gAt s.g n.toUInt16).sub (gAt g n.toUInt16)

/-- The target relation is witnessed by a row covering the *whole*
mask. In particular, independent existential witnesses for different
columns are not enough. Check both buffers when requested by a tie. -/
def ties (s : Node) (t : Tie) : Bool :=
  (t.rows.any fun r => r.all fun c => (gAt s.g c.1).sub c.2) &&
    (!t.buf || (bufFresh s.g (s.view []) 0x300 52 && bufFresh s.g (s.view []) 0x340 33))

def tiesAll (s : Node) (ts : Array Tie) : Bool :=
  (List.range ts.size).all fun i => ties s ts[i]!

def frameMask (s : Node) : Bool :=
  s.reg.pc == 0x8082 && s.reg.s == 0xFC &&
  exactly s [(0x1FD,0xA5),(0x1FE,0x57),(0x1FF,0x80)] &&
  (gAt s.g 0x778).sub (.set ((List.range 128).map Nat.toUInt8))

def areaMask (s : Node) (g : Global) (ts : Array Tie) (w l : UInt8) : Bool :=
  frameMask s && exactly s [(0x770,1),(0x772,3),(0x75F,w),(0x75C,l)] &&
  (eqByte s.g 0x340 0 || eqByte s.g 0x773 6) &&
  maskFits s g && tiesAll s ts

structure AreaDoor where
  g : Global
  ts : Array Tie
  world : UInt8
  level : UInt8

def door (text : String) : AreaDoor :=
  let o := parseOpts ("entry 8000 FF\n" ++ text)
  ⟨(Config.parse o.2).globals,o.1.rels,o.1.level.1,o.1.level.2⟩

def AreaDoor.check (a : AreaDoor) (s : Node) : Bool :=
  areaMask s a.g a.ts a.world a.level

def areaTest (text : String) (s : Node) : Bool := (door text).check s

def whenControl (accept : Node → Bool) (s : Node) : Bool :=
  preControl s || accept s

end Smb.Bound.Sweep
