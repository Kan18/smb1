import Smb.Level.Surface.StrollPole

/-!
# At the pole with the screen's left edge from `$B6B` to `$B7B`: cells, tables and cuts

There he cannot get past the base block. The scroll is locked, and `PlayerEndLevel` takes the lock off only at `$CE` = `$AE` or lower; the screen's right side holds him at 239
pixels from its left edge, which is `$C6A` at the most; and there he stands on the block at `$CE` = `$A0`.

His routine on the pole is `staysHeld` and `goesHeld`, one screen edge at a time: he ends at the place where he hangs, or the next one, or the screen's side if that comes first
(`heldTo`). The collision (`heldAir`, `heldBlock`) goes by his pixel, for all these edges at once. At the pixels `$C59` and `$C66` to `$C69` it puts him back on the pole,
because `HandleClimbing` looks at the low digit of his pixel (6 to 9); at `$C5A` to `$C65` and `$C6A` he falls, or stands on the block.

With the edge at `$B67` to `$B6A` it is different: there he goes 4 pixels on from `$C67`, past the screen's right side, and `KeepOnscr` puts him at the left side. With `$B6B` to
`$B76` he does not get to `$C67`: going over from `$C59` he is held in front of it and lets go.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-! ## His routine on the pole -/

/-- The screen's left edge is `$B00 + l`. -/
def heldEdge (l : Nat) : Cells := [(0x71A, .set [0x0B]), (0x71B, .set [0x0C]), (0x71C, .set [l.toUInt8]), (0x71D, .set [(l - 1).toUInt8])]
def heldEdges : List Nat := (List.range 17).map (0x6B + ·)
/-- The edges with which he can be at `$C67`. -/
def farEdges : List Nat := (List.range 5).map (0x77 + ·)
def heldSpots : List (Nat × UInt8 × UInt8) := heldEdges.map (·, 0x59, 1) ++ farEdges.map (·, 0x67, 2)
/-- The pixel `x`, or the screen's right side less 16. -/
def heldTo (l : Nat) (x : UInt8) : UInt8 := if x.toNat ≤ l - 0x11 then x else (l - 0x11).toUInt8
def heldYs : List UInt8 := ups 0x45 0xA4
def staysHeld : List (Cells × Cells) := heldSpots.map fun p => (clingPre (heldEdge p.1) p.2 heldYs waits24, clingPost (heldTo p.1 p.2.1) p.2.2)
def goesHeld : List (Cells × Cells) := heldSpots.map fun p => (clingPre (heldEdge p.1) p.2 heldYs [0], (0x789, .set [0x18]) :: clingPost (heldTo p.1 (onward p.2.1)) 2)

/-! ## The collision -/

/-- At one of the pixels `px`, facing one of `fs`, with `$1D` = `st`, and the screen's left edge from `$B00 + a` to `$B7B`. -/
def heldPre (a : Nat) (px fs ys : List UInt8) (st : UInt8) : Cells :=
  setAll ([(0x1D, .set [st]), (0x33, .set fs), (0x6D, .set [0x0C]), (0x86, .set px), (0x57, .set anyPace), (0xCE, .set ys), (0xB5, .set [1]), (0x9F, .set (ups 0 4)), (0x74E, .set [1]),
    (0x754, .set [0, 1]), (0x714, .set [0, 4]), (0x70E, .set [0]), (0x704, .set [0]), (0x716, .set [0]), (0x71C, .set (ups a 0x7B))] ++ clearMap ++ autoCells 5 1)
def heldStates : List UInt8 := [0, 2, 3]
/-- Out of the pole's reach, by the columns under his feet and his sides. -/
def looseAt : List (List UInt8) := [ups 0x5A 0x5C, [0x5D], [0x5E, 0x5F], ups 0x60 0x65, [0x6A]]
/-- Here the pole is in his reach. -/
def gripAt : List (Nat × List UInt8) := [(0x6B, [0x59]), (0x77, ups 0x66 0x69)]
def heldAirFree : List (Cells × Cells) := looseAt.flatMap fun px => heldStates.flatMap fun st => lowerAir.map fun ys => (heldPre 0x6B px [1, 2] ys st, openAir)
def heldBlockFree : List (Cells × Cells) := looseAt.flatMap fun px => heldStates.map fun st => (heldPre 0x6B px [1, 2] (ups 0xA0 0xA4) st, stoodAt 0xA0)
def heldAirGrip : List (Cells × Cells) := gripAt.flatMap fun g => spots.flatMap fun p => heldStates.flatMap fun st => lowerAir.map fun ys => (heldPre g.1 g.2 [p.2] ys st, stillOn p.1 p.2)
def heldBlockGrip : List (Cells × Cells) := gripAt.flatMap fun g => spots.flatMap fun p => heldStates.map fun st => (heldPre g.1 g.2 [p.2] (ups 0xA0 0xA4) st, (0xCE, .set [0xA0]) :: stillOn p.1 p.2)

/-! ## The cuts of a frame -/

/-- What his routine writes, on the pole or off it. -/
def heldRanges : List (UInt16 × UInt16) := goesRanges ++ autoRanges
def heldNew : Cells := [(0x1D, .set [0, 2, 3]), (0xCE, .set heldYs), (0xB5, .set [1])]
def heldCut : Cut where
  pc := 0xB0E9
  pre b := clingCut.pre b && (autoCut last.G).pre b
  after b := [pastBox b 0xB15A heldRanges heldNew]
def headCutsHeld : List (Play.Kind × Cut × Follow) :=
  [(.must, pauseCut last.G, poleHead5), (.gate, masterCut, poleHead5), (.must, heldCut, polePast5), (.must, poleFeetCut, polePast5)]

end Smb.Level.Surface.Home
