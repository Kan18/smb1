import Smb.Level.Surface.UnitShortKit

/-!
# `UnitShortKit` with the VRAM buffer behind the collision

The same cases, and `$340` and `$773` are as before behind the collision, which is what the rest of the frame asks for (`bodyC`).
-/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

def restC : Cells := [(0x0E, .set [3, 8]), (0x340, .set [0]), (0x773, .set [0, 6])]
def restFam (pg : UInt8) (x : VS) : List Family := [⟨shortW, [⟨shortPre pg x, [restC]⟩]⟩]
def restOk (pg : UInt8) (a n : Nat) : Bool := late.familiesOk shortR .top 0xB15A 0xB15D 0xF7 (restFam pg (spanX a n))

end Smb.Level.Surface.Steer
