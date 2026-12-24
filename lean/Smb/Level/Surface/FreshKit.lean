import Smb.Level.Surface.AirKit

/-!
# In the open between the stairs and the pole, a little higher up: the checks' data

`OpenAir` has `$CE` from `$97` to `$AF`, `ArcHills` has it up to `$7F`. This is the band between them, `$80` to `$96`, where his probes are in the rows 6 to 10. The checks are in `FreshOpenA` and
`FreshOpenB`.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-! ## The numbers of 1-1 -/

/-- Rows 6 to 10 of the columns 190, 191 and 192: for the pixels 3040 to 3071. -/
def gapLeft : List UInt16 := [6, 7, 8, 9, 10].flatMap fun r => [(0x5D0 + 16 * r + 14 : Nat).toUInt16, (0x5D0 + 16 * r + 15 : Nat).toUInt16, (0x500 + 16 * r : Nat).toUInt16]
/-- Rows 6 to 10 of the columns 192 to 196: for the pixels 3072 to 3135. -/
def gapRight : List UInt16 := [6, 7, 8, 9, 10].flatMap fun r => (List.range 5).map fun k => (0x500 + 16 * r + k : Nat).toUInt16
def gapLeftAt (x : VS) : Cells := [(0x6D, .set [0x0B]), (0x86, x)] ++ gapLeft.map (·, .set [0])
def gapRightAt (x : VS) : Cells := [(0x6D, .set [0x0C]), (0x86, x)] ++ gapRight.map (·, .set [0])

/-! ## The checks -/

def gapBands : List VS := [span 0x80 8, span 0x88 8, span 0x90 7]
def gapR : String := openR ++ String.join (((List.range 5).map fun k => 0x560 + k) ++ [0x63E, 0x63F] |>.map fun a => "track " ++ hexN a ++ "\n")
def gapOk (p : Cells) (ys : List VS) : Bool := late.casesOk gapR 0xB15A 0xB15D 0xF7 openW (openCases p ys)
end Smb.Level.Surface.Steer
