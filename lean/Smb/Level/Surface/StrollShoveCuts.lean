import Smb.Level.Surface.StrollClear

/-!
# The clear way to the castle with a push by the pole's block: table and cuts

`StrollClear` leaves out that he stands still on pixel `$C6D`, beside the block. With the screen's left edge at `$B7E` the right edge holds him just there: then the block pushes him
a pixel to the right, and in the next frame the edge takes him back. `shoveCases` is the collision for that: he stays where he is, or he is a pixel further, at rest either way.

The numbers of this level: `$0C` is the pole's page, `$6D` his pixel beside the block, `$B0` his height on the ground.
-/
namespace Smb.Level.Surface.Home
open Smb.Abs Smb.Sum Smb.Level.Play

def besideBlock : UInt8 := 0x6D
def pastBlock : UInt8 := 0x6E

def shovePre (ys : List UInt8) : Cells := feetPre [besideBlock] [0] [0, 2] ys
/-- Pushed or not. -/
def shovedAt : Cells := [(0x6D, .set [0x0C]), (0x86, .set [besideBlock, pastBlock]), (0x57, .set [0])]
/-- What a push writes besides. -/
def pushRanges : List (UInt16 × UInt16) := [(0x57, 0x57), (0x6D, 0x6D), (0x86, 0x86), (0x785, 0x785)]
def shoveAirRanges : List (UInt16 × UInt16) := pushRanges ++ stayRanges
def shoveRanges : List (UInt16 × UInt16) := pushRanges ++ footRanges
def shoveAirCases : List (Cells × Cells) := [(shovePre (ups 0 0x7F), openAir ++ shovedAt), (shovePre (ups 0x80 0xAF), openAir ++ shovedAt)]
def shoveGroundCases : List (Cells × Cells) := [(shovePre (ups 0xB0 0xB4), stoodAt 0xB0 ++ shovedAt)]

def shoveNew : Cells := feetNew ++ [(0x6D, .set [0x0C])]
def shoveCut : Cut where
  pc := 0xB15A
  pre b := feetCut.pre b
  after b := [pastBox b 0xB15D shoveRanges shoveNew]
def headCutsShove : List (Play.Kind × Cut × Follow) :=
  [(.must, pauseCut last.G, clearHead), (.gate, masterCut, clearHead), (.must, autoAlt (autoCut last.G) clearBands, clearPast), (.must, shoveCut, clearPast)]

theorem shove_air : last.casesOk feetHints 0xB15A 0xB15D 0xF5 shoveAirRanges shoveAirCases = true := by native_decide
theorem shove_ground : last.casesOk feetHints 0xB15A 0xB15D 0xF5 shoveRanges shoveGroundCases = true := by native_decide
set_option maxRecDepth 100000 in
theorem shove_head : last.tripOk clearHeadHints (some (0xAEF6, lastClear)) none clearHead headCutsShove [gateBox stClear] [] = true := by native_decide

end Smb.Level.Surface.Home
