import Smb.Exec.Play.Ram

/-! Executable definitions (library `SmbExec`, compiled): moved here from `Smb.Model.Play.Gfx` without change. Definitions only. -/
namespace Smb.Model.Play

/-- The handler returns at once: injury blink on an odd frame. -/
def gfxBlink (r : Ram) : Bool := r 0x79E != 0 && r 0x09 &&& 1 != 0

/-- One animation step with `n` frames (`$F06F`-`$F08F`): only when the timer `$781` has run out. -/
def gfxAnim (n : UInt8) (r : Ram) : Ram :=
  bif r 0x781 == 0 then (r.set 0x781 (r 0x70C)).set 0x70D (bif r 0x70D + 1 < n then r 0x70D + 1 else 0) else r

/-- `PlayerGfxProcessing` (`$EFEC`) on the model cells. -/
def gfxProc (r : Ram) : Ram :=
  bif r 0x1D == 3 then (bif r 0x9F == 0 then r.set 0x70D 0 else gfxAnim 2 r)
  else bif r 0x1D == 2 then r
  else bif r 0x1D == 1 then
    (bif r 0x704 != 0 then
      (bif (r 0x782 ||| r 0x70D) != 0 || r 0x0A &&& 0x80 != 0 then gfxAnim 3 r else r)
    else r.set 0x70D 0)
  else bif r 0x714 != 0 then r.set 0x70D 0
  else bif (r 0x57 ||| r 0x0C) == 0 then r.set 0x70D 0
  else bif r 0x700 < 9 || (r 0x45 &&& r 0x33) != 0 then gfxAnim 3 r
  else r.set 0x70D 0

/-- The size-change animation (`$F0B0`-`$F0C3`). -/
def gfxSize (r : Ram) : Ram :=
  bif r 0x09 &&& 3 != 0 then r
  else bif r 0x70D + 1 < 10 then r.set 0x70D (r 0x70D + 1)
  else (r.set 0x70B 0).set 0x70D 0

/-- **`PlayerGfxHandler` on the model cells.** -/
def gfxApply (r : Ram) : Ram :=
  bif gfxBlink r then r
  else (bif r 0x0E == 0x0B then r else bif r 0x70B != 0 then gfxSize r else gfxProc r).set 0x755 (r 0x3AD)

/-- The cells `gfxApply` may change. -/
def gfxW : List UInt16 := [0x70B, 0x70D, 0x781, 0x755]

end Smb.Model.Play
