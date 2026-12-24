import Smb.Level.Surface.CastleWalk
import Smb.Level.Surface.CastleLoad

/-!
# The walk behind the pole: scroll and collision

The other two stretches of his routine with `$0E = 5` and S = `$F5`: `$B14C` to `$B15A`, where the locked scroll does not move him, and the collision with the
background, `$B15A` to `$B15D`: he stands on the block below the pole up to pixel `$C6C`, falls behind it and lands at `$B0`. Bit 0 of `$490` stays set: no wall.
The floor in the columns 201 to 204 has to be known besides `walls`: an unknown tile there might be a coin, a pipe or an axe.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- The floor of the columns 201 to 204. -/
def farFloor : Cells := [201, 202, 203, 204].flatMap fun c => [11, 12].map fun r => (Map.place c r, VS.set [0x54])
def way : Cells := walls ++ farFloor

def footHints : String := walkHints ++ String.join (way.map fun d => "track " ++ hexOf d.1.toNat ++ "\n")
def feet (px : List UInt8) (st : UInt8) (ys fall : List UInt8) : Cells :=
  [(0x1D, .set [st]), (0x33, .set [1]), (0x57, upTo 0 0x19), (0x45, .set [1, 2]), (0x6D, .set [0x0C]), (0x86, .set px),
    (0xCE, .set ys), (0xB5, .set [1]), (0x9F, .set fall), (0x490, .set [0xFF]), (0x70B, .set [0]), (0x723, .set locks), (0x74E, .set [1]),
    (0x783, .set [0]), (0x754, .set [0, 1]), (0x714, .set [0, 4]), (0x70E, .set [0]), (0x704, .set [0]), (0x716, .set [0])]
/-- What the collision leaves: `$1D`, `$CE`, `$490`. -/
def footed (st : UInt8) (ys fall : List UInt8) : Cells := [(0x1D, .set [st]), (0xCE, .set ys), (0x9F, .set fall), (0x490, .set [0xFF]), (0xB5, .set [1]), (0x0E, .set [5])]

def ups (a b : Nat) : List UInt8 := (List.range (b + 1 - a)).map fun i => (a + i).toUInt8
def footCases (px : UInt8) : List (Cells × Cells) :=
  let pre st ys fall := setAll (feet [px] st ys fall ++ way ++ autoCells 5 1)
  (if px < 0x6D then [(pre 0 [0xA0] [0], footed 0 [0xA0] [0])]
    else [(pre 0 [0xA0] [0], footed 2 [0xA0] [0]), (pre 0 [0xB0] [0], footed 0 [0xB0] [0])] ++
      (ups 0xA0 0xAF).map (fun y => (pre 2 [y] (ups 0 5), footed 2 [y] (ups 0 5))) ++ (ups 0xB0 0xB4).map fun y => (pre 2 [y] (ups 0 5), footed 0 [0xB0] [0]))
def footRanges : List (UInt16 × UInt16) :=
  [(0, 7), (0x0E, 0x0E), (0x1D, 0x1D), (0x9F, 0x9F), (0xB5, 0xB5), (0xCE, 0xCE), (0xEB, 0xEB), (0x1ED, 0x1F5), (0x433, 0x433), (0x484, 0x484), (0x490, 0x490)]
def footOk (l : List UInt8) : Bool := last.casesOk footHints 0xB15A 0xB15D 0xF5 footRanges (l.flatMap footCases)

/-! The scroll, with the screen's left edge from `$BD9` to `$C49`. -/
def edgeCase (sc : Cells) : Cells × Cells :=
  (setAll (feet (ups 0x6B 0xC4) 0 (ups 0xA0 0xB5) (ups 0 5) ++ [(0x1D, .set [0, 2])] ++ sc ++ autoCells 5 1), [(0x57, upTo 0 0x19), (0x716, .set [0])])
def edgeRanges : List (UInt16 × UInt16) := [(0, 7), (0xEB, 0xEB), (0x1ED, 0x1F5), (0x3A1, 0x3A1), (0x3AD, 0x3AD), (0x3B8, 0x3B8), (0x3D0, 0x3D0), (0x4AC, 0x4AF), (0x6FF, 0x6FF), (0x716, 0x716), (0x775, 0x775)]
def edgeOk (sc : Cells) : Bool := last.casesOk footHints 0xB14C 0xB15A 0xF5 edgeRanges [edgeCase sc]
theorem edge_table : (screens.all edgeOk) = true := by native_decide

/-- His pixels from the pole to `$CC2`. -/
def footPixels : List UInt8 := ups 0x6B 0xC2
/-- The `k`-th of four parts. -/
def footPart (k : Nat) : List UInt8 := (footPixels.zipIdx.filter fun d => d.2 % 4 == k).map (·.1)

end Smb.Level.Surface.Home
