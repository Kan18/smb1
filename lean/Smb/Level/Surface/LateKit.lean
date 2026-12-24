import Smb.Level.Surface.Late
import Smb.Level.Surface.FoesTailData

/-!
# The classes of an enemy slot, and the hints and stretches of a frame in `late`

A slot is empty, holds the star flag, a defeated goomba (bit 5 of the state) or a live one with speed 8 or `$F8`. The kind of a defeated one can
be 0 or 1: `ChkToStunEnemies` is reached with the goomba's place on the screen in A when a bumped block kills it near the left edge.
The live speeds are known at the start of a frame, at its end and at `$BF02` only, so a frame is checked in stretches between these places:
the fireballs (`$AEF6` to `$AF01`), a slot's turn (`$AF05` to `$AF08`, split at `$C8E0` and `$C8FA` for a live goomba) and the loader.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

def lookOf (k : Foe) : List UInt16 := [k.on, k.kind]
def placeOf (k : Foe) : List UInt16 := [k.page, k.pixel, k.force]
def wholeOf (k : Foe) : List UInt16 := [k.on, k.kind, k.state, k.speed, k.page, k.pixel, k.force]

def offC (k : Foe) : Cells := [(k.on, .set [0])]
def flagC (k : Foe) : Cells := [(k.on, .set [1]), (k.kind, .set [0x31])]
def deadC (k : Foe) : Cells := [(k.on, .set [1]), (k.kind, .set [0, 1, 6]), (k.state, .set [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27])]
def liveC (k : Foe) : Cells := [(k.on, .set [1]), (k.kind, .set [6]), (k.state, .set [0, 1, 2, 3, 4]), (k.speed, .set [8, 0xF8])]
/-- The sixth slot with a power-up, the flagpole's flag or the star flag. -/
def itemC (v : UInt8) : Cells := [(0x14, .set [1, 2]), (0x1B, .set [v])]

/-- In the frame's body: the return address to `$8178`, the buffer before the loader, the buffer's number. -/
def bodyC : Cells := [(0x1FA, .set [0x77]), (0x1FB, .set [0x81]), (0x1FC, .set [0x10, 0x11, 0x14, 0x15]), (0x340, .set [0]), (0x773, .set [0, 6])]
/-- In slot `k`'s turn. -/
def turnC (k : Foe) : Cells := (8, .set [k.x]) :: bodyC

/-- What a stretch may write, given what it keeps. -/
def allBut (kept : List UInt16) : List (UInt16 × UInt16) :=
  ((List.range 0x800).map Nat.toUInt16).filterMap fun a => if kept.contains a then none else some (a, a)
def bodyStack : List UInt16 := [0x1FA, 0x1FB, 0x1FC, 0x1FD, 0x1FE, 0x1FF]
def turnStack : List UInt16 := [0x1F8, 0x1F9] ++ bodyStack
/-- What is kept of the slots 2 to 5. -/
def looks : List UInt16 := [2, 3, 4, 5].flatMap fun k : Foe => lookOf k
def looksBut (k : Foe) : List UInt16 := ([2, 3, 4, 5].filter (· != k)).flatMap fun k : Foe => lookOf k

/-- A case of a stretch in which the facts `tl` hold at both ends. -/
def tailCase (tl pre : Cells) (posts : List Cells) : Case := ⟨sorted (pre ++ tl), posts.map (· ++ tl)⟩
def famOf (kept : List UInt16) (cs : List Case) : List Family := [⟨allBut kept, cs⟩]

/-! ## The hints -/

def slotR (k : Nat) : String := s!"\nsplitcr {hex (0xF+k)} 8000 ffff\nsplitcr {hex (0x16+k)} 8000 ffff\n"
def callR (f : String) : String := s!"psplitx {f} f\nforkx {f} 1e\npsplitx {f} 1e\n"
/-- The slots `ks` are followed. -/
def turnR (ks : List Nat) : String := tailHints ++ slide ++ "\n" ++ foesTailText ++ "psplitx c047 16\npsplitx c047 f\n" ++ callR "dfc1" ++ callR "d853" ++
  "psplitx c905 f\npsplitx 84c3 f\npsplitx 84c3 16\npsplitx da33 f\npsplitx d795 f\npsplitx e01b f\n" ++
  String.join (ks.map fun k => slotR k ++ s!"splitcb {hex (0x1E + k)} 8000 ffff 20\nsplitcb {hex (0x58 + k)} 8000 ffff 9 11 f1\n")
/-- A fireball hits. -/
def hitR : String := String.join (["b689", "d6d9", "d73e", "d795", "f152", "e01b", "da11", "d7a1"].map fun f => s!"psplit {f} 1e 1f\n")
/-- The enemies meet, in slot 1's turn. -/
def meetR : String := "forkabs da33 1f\npsplit da33 1f\nforkabs dab4 1f\npsplit dab4 1f\n"
def allR : String := String.join (["f1af", "f1d7", "f1f6", "f152", "f171", "e243", "dfc1", "e15b", "da33", "dc41", "dc52", "e1ae", "e29c", "e325", "e01b",
  "da11", "db1c", "c998", "e327", "dab4", "e143", "e3f0", "f26d", "9be1", "e1b5", "e388", "e14f", "c363", "e18e", "da05", "d795"].map
    fun f => s!"psplit {f} 1e 1f\n") ++ "psplit dab4 10\npsplit da33 10\n"

end Smb.Level.Surface
