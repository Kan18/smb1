import Smb.Level.Surface.RowKit
import Smb.Level.Surface.HitTailOut
import Smb.Level.Surface.BedArea

/-!
# Both goombas of 1-1 in their row, from the enemies to the end of the frame: what is run

A slot is in its lane (`Lane`) if it holds a goomba on the floor (`Play.rowOn`, `$CF+k` = `$B8`, walking or flat), a defeated one, nothing, or the star flag. Of a defeated one no height is said:
a fireball lifts it by two pixels, and it falls. He may be in control, hurt, growing, dying or on the pole (`modeC`), and he may do anything to them.

The turn of a goomba in its row is run in the stretches of `Play.RowChecks`, a defeated one's in one piece; the other slot's cells are among those kept (`mates0`, `mates1`), and for slot 0's turn row 11 of the block buffer as well, as slot 1's turn reads it.
-/
namespace Smb.Level.Surface.Lanes
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- He is in control, something has interrupted him, or he is on the pole (4), in a pipe (3) or in a hole (6). -/
def anyV : VS := .set [3, 4, 6, 8, 9, 0xA, 0xB, 0xC]
def modeC : Cells := [(0x0E, anyV)]
/-- Row 11 of the block buffer. -/
def rowEleven : List UInt16 := (List.range 32).map (cellOf rowHeight)
/-- Columns 184 to 187 of it: a goomba may come there from charge 1304 on. -/
def newFloor : List UInt16 := [24, 25, 26, 27].map (cellOf rowHeight)
/-- The sizes of the goombas' boxes. -/
def sizes : List UInt16 := [0x49A, 0x49B]
def heights : List UInt16 := [Foe.top 0, Foe.top 1, Foe.sheet 0, Foe.sheet 1] ++ sizes
/-- His own cells that nothing touches from the enemies on: the page and the height, the speed's fraction, the two gravities, the top and the bottom of his box, and the screen's edges. -/
def hisS : List UInt16 := [0xB5, 0xCE, 0x433, 0x709, 0x70A, 0x4AD, 0x4AF, 0x71A, 0x71B, 0x71C, 0x71D]
/-- With his speed, the stomps' count and the mode: only a goomba, a hammer and the game timer write these. -/
def still : List UInt16 := hisS ++ [0x9F, 0x791, 0x0E, 0x747, 0x3D0]
def allHeld : Follow := { held := heights ++ allKept.held ++ still ++ rowEleven }
def tailHeld : Follow := { held := heights ++ allKept.held ++ still }

/-- The cells of a class; `live` is in the row. -/
def laneC (k : Foe) : Cls → Cells
  | .off => offFoe k | .flag => flagC k | .dead => deadFoe k | .live => rowOn k rowHeight

/-! ## What becomes of his speed

`$9F` = `$FC` is written by a stomp and by `KillPlayer` only (behind `$AEF6`). `kinds` are the cases that are told apart in front of the enemies; each is one behind them, or he is dying (`downC`).
-/

/-- He is dying; `$747` = `$FF` keeps the hammers off him. -/
def downC : Cells := [(0x0E, .set [0xB]), (0x747, .set [0xFF])]
def downV : VS := bytes (· < 0x80)
/-- Upwards, but not with the speed of a stomp. -/
def riseV : VS := bytes fun u => 0x80 ≤ u && u != 0xFC
/-- His box ends above a goomba's in the row (`$B8` + `$0E` = `$C6`), or it is wrapped round the top of the screen. -/
def farC : List Cells := [bytes (· < 0xC6), bytes (0xCC < ·)].map fun v => [(0x4AD, v), (0x4AF, bytes (· < 0xC6))]
/-- Nothing of him is on the screen, up and down: `CheckPlayerVertical`. -/
def unseenV : Cells := [(0x3D0, bytes (0xF0 ≤ ·))]
/-- Nothing falls on a goomba: he stands or rises, and has not stomped in this frame. -/
def restingC : Cells := [(0x9F, .set [0, 0xFD, 0xFE, 0xFF]), (0x791, .set [0])]
def quiets : List Cells := restingC :: (unseenV :: farC).flatMap fun l => [downV, riseV].map fun v => (0x9F, v) :: l
def kinds : List Cells := [] :: downC :: quiets
/-- His offscreen bits are made anew behind the turns (`$AF10`). -/
def later (h : Cells) : Cells := h.filter (·.1 != 0x3D0)
/-- He is dying, or the flag's routine has ended the slide. -/
def doneC : Cells := [(0x0E, .set [5, 0xB])]
def ends : List Cells := doneC :: ([] :: quiets).map later
/-- All of him is above the screen; the pixel 0 is a case of its own because of the borrow. -/
def skies : List Cells := [[(0xB5, .set [0]), (0xCE, .set [0])], [(0xB5, .set [0]), (0xCE, bytes fun u => 1 ≤ u && u < 0xE0)], [(0xB5, .set [0xFF]), (0xCE, .set [0])],
  [(0xB5, .set [0xFF]), (0xCE, bytes (1 ≤ ·))]]
def fcC : Cells := [(0x9F, .set [0xFC])]

/-! ## The turns -/

/-- What slot 0's turn keeps, and slot 1's, of the other one and of the slots behind them. -/
def mates0 : List UInt16 := [Foe.top 1, Foe.sheet 1] ++ wholeOf 1 ++ looks ++ bodyStack ++ sizes ++ rowEleven
def mates1 : List UInt16 := [Foe.top 0, Foe.sheet 0, Foe.on 0, Foe.kind 0, Foe.state 0, Foe.page 0, Foe.pixel 0] ++ looks ++ bodyStack ++ sizes
/-- Slot 1's turn may turn slot 0's goomba round. -/
def pace0 : Cells := [(Foe.speed 0, .set [8, 0xF8])]
/-- What holds all through a turn; `w` is `pace0` or nothing. -/
def turnTl (k : Foe) (w : Cells) : Cells := rowTail k ++ (modeC ++ w)

def sizeC (k : Foe) : Cells := [(0x49A + k.val.toUInt16, .set [9])]
/-- The top and the bottom of its box, and its offscreen bits: it is off the screen if the box is `$FF`. -/
def boxOf (k : Foe) (top bottom : UInt8) (off : VS) : Cells := [(0x4B1 + 4 * k.val.toUInt16, .set [top]), (0x4B3 + 4 * k.val.toUInt16, .set [bottom]), (0x3D8 + k.val.toUInt16, off)]
def boxesC (k : Foe) : List Cells := [boxOf k 0xC6 0xCC .top, boxOf k 0xFF 0xFF (.set [4, 8, 0xC])]
def boxR : String := "\ntrack 4b0 4b8\ntrack 3b9\ntrack 3ba\ntrack 49a 49b\nsplitcr 4b1 8000 ffff\nsplitcr 4b5 8000 ffff\nsplita e268 e270\n"
/-- A goomba in its row: drawn, and its box made; over column `b`; Mario; its movement. -/
def drawOk (k : Foe) (tl : Cells) (m : List UInt16) : Bool :=
  late.stepsOk (rowTrack k ++ bitsR ++ boxR) k tl 0xC8E0 0xC8F1 (m ++ still ++ standing k rowHeight) (rowOn k rowHeight ++ sizeC k) ((boxesC k).map (rowOn k rowHeight ++ ·))
def floorOk (k : Foe) (tl : Cells) (m : List UInt16) (b : Berth) : Bool :=
  late.stepsOk (rowTrack k ++ rowTile b) k tl 0xC8F1 0xC8F7 (m ++ still ++ (boxOf k 0 0 .top).map (·.1)) (rowOn k rowHeight ++ (b.cells k ++ [(cellOf rowHeight b.column, .set [0x54])]))
    [rowOn k rowHeight, deadFoe k]
def touchR (k : Foe) : String := rowTrack k ++ "\ntrack 791\ntrack 9f\ntrack e\ntrack b5\ntrack 756\ntrack 747\ntrack 3d0\ntrack 3d8 3d9\nsplitcr e 8000 ffff\n"
def turnBox (pc : UInt16) (k : Foe) (l : Cells) : Box := { extEntry pc 0xF7 with x := .set [k.x], cells := sorted l }
def touchOk (k : Foe) (tl : Cells) (m : List UInt16) (h : Cells) : Bool := (rowStay k).all fun q => (boxesC k).all fun b =>
  late.tripOk (touchR k) (some (0xC8FA, (rowStay k).flatMap fun q => [h, downC].map fun h => turnBox 0xC8FA k (q ++ (tl ++ h)))) none { held := m ++ hisS, loose := fcC } []
    [turnBox 0xC8F7 k (q ++ (b ++ (tl ++ h)))] []
def moveOk (k : Foe) (tl : Cells) (m : List UInt16) : Bool :=
  (rowStay k).all fun q => late.stepsOk (rowTrack k) k tl 0xC8FA 0xD67A (m ++ still) q [rowOn k rowHeight, deadFoe k, offFoe k]
/-- `OffscreenBoundsCheck`, which erases what is too far right of the screen. -/
def cullOk (k : Foe) (tl : Cells) (m : List UInt16) : Bool :=
  [rowOn k rowHeight, deadFoe k, offFoe k].all fun q => late.stepsOk (rowTrack k) k tl 0xD67A 0xD6D5 (m ++ still) q [q, offFoe k]
def turnOk (k : Foe) (tl : Cells) (m : List UInt16) : Bool := drawOk k tl m && kinds.all (touchOk k tl m) && moveOk k tl m && cullOk k tl m
def floorsOk (k : Foe) (tl : Cells) (m : List UInt16) : Bool := berths.all (floorOk k tl m)

/-- An empty slot, or the star flag. -/
def idleOk (k : Foe) (w : Cells) (m : List UInt16) : Bool := [offFoe k, flagC k].all fun q =>
  late.familiesOk (turnR [k.val]) (.set [k.x]) 0xAF05 0xAF08 0xF9 (famOf (still ++ m) [tailCase (turnC k ++ (modeC ++ w)) q [q]])

/-- Row 11: floor in the columns 160 to 183, which are drawn when he comes out of the exit pipe; in 184 to 191 floor, or nothing yet. -/
def soleC : Cells := Bed.early.map (fun a => (a.toUInt16, .set [0x54])) ++ Bed.later.map fun a => (a.toUInt16, .set [0, 0x54])
/-- `late` with that: a defeated goomba that is erased in slot 0's turn still has the tile under it tested, and `$E007` puts 0 for the mark `$23`. -/
def soleText (s : String) : String := "\n".intercalate ((s.splitOn "\n").map fun line => match line.splitOn " " with
  | "global" :: a :: _ => if Bed.early.any fun d => Bed.hex d == a then s!"global {a} 54" else if Bed.later.any fun d => Bed.hex d == a then s!"global {a} 0 54" else line
  | _ => line) ++ "\n"
/-- As `Map.markHints`, with row 11 kept apart from the rows above it and below it. -/
def markR : String := "\n" ++ String.join (["e41f e431", "e3a8 e3ac", "dff5 e007", "e1b5 e1c7"].map fun s => "splitcb 2 " ++ s ++ " b0 c0\n") ++
  "splitcb 3 e41f e431 23 24\nsplitab e431 e431 23 24\nsplitab e3a8 e3ac 23 24\nsplitab dff5 e007 23 24\nsplitab e1b5 e1c7 23 24\ninline e1b5\n"
def soleA : Area := .ofText (soleText foesText)
/-- A defeated goomba's whole turn, with `l` known of him: its height's page, or that something has interrupted him. -/
def deadOk (A : Area) (k : Foe) (hints : String) (m : List UInt16) (l : Cells) : Bool :=
  A.familiesOk (hints ++ bitsR) (.set [k.x]) 0xAF05 0xAF08 0xF9 (famOf (still ++ m) [tailCase (turnC k) (l ++ deadFoe k) [offFoe k, deadFoe k]])
def dead0 : List UInt16 := [Foe.top 1, Foe.sheet 1] ++ wholeOf 1 ++ looks ++ bodyStack ++ sizes ++ rowEleven
def dead1 : List UInt16 := Foe.speed 0 :: mates1
/-- What is known of him, and of the page of its height. -/
def otherC : Cells := [(0x0E, .set [3, 4, 6])]
def deadKinds (k : Foe) : List Cells := [ctrlC, Hits.outC, otherC].flatMap fun m => ([0, 1, 2] : List (Fin 3)).map fun b => m ++ [(Foe.high k, highs b)]

/-! ## The ways -/

def bodyAt (pc : UInt16) : Box := { extEntry pc 0xF9 with cells := sorted (bodyC ++ modeC) }
def turnAt (pc : UInt16) (k : Foe) (l : Cells) : Box := { extEntry pc 0xF9 with x := .set [k.x], cells := sorted (l ++ (turnC k ++ modeC)) }
def intoOk (k : Foe) (q : Cells) : Bool :=
  late.tripOk (turnR []) (some (0xC8E0, [{ extEntry 0xC8E0 0xF7 with x := .set [k.x], cells := sorted (rowTail k ++ modeC) }])) none allHeld [] [turnAt 0xAF05 k q] []
def backOk (k : Foe) : Bool :=
  late.tripOk (turnR []) (some (0xAF08, [turnAt 0xAF08 k []])) none allHeld [] [{ extEntry 0xD6D5 0xF7 with x := .set [k.x], cells := sorted (rowTail k ++ modeC) }] []

/-! ## The fireballs -/

def fireKeeps : List UInt16 := placeOf 0 ++ placeOf 1 ++ looks ++ bodyStack ++ sizes ++ still ++ rowEleven
def fireOk (p q : Cls) : Bool := late.familiesOk (turnR [0, 1] ++ hitR) .top 0xAEF6 0xAF01 0xF9 (famOf fireKeeps
  [tailCase (bodyC ++ modeC) (laneC 0 p ++ laneC 1 q) (p.hit.flatMap fun p => q.hit.map fun q => laneC 0 p ++ laneC 1 q)])

/-! ## The slots 2 to 5 and the tail -/

def bothBut (k : Foe) : List UInt16 := heights ++ wholeOf 0 ++ wholeOf 1 ++ looksBut k ++ bodyStack ++ still
/-- `$AF10` to `$AF1C` makes his offscreen bits. -/
def drawF : Follow := { held := heights ++ allKept.held ++ hisS ++ [0x9F, 0x791, 0x0E, 0x747] }
def drawOn (u v : Cells) : Bool :=
  late.tripOk (lightR ++ "\ntrack b5\ntrack ce\ntrack 3d0\n") (some (0xAF1C, [{ extEntry 0xAF1C 0xF9 with cells := sorted (v ++ (bodyC ++ modeC)) }])) none drawF [] [{ extEntry 0xAF10 0xF9 with cells := sorted (u ++ (bodyC ++ modeC)) }] []
def pieceOn (e : UInt16) (s : Box) : Bool := late.tripOk lightR (some (e, [bodyAt e])) none tailHeld [] [s] []
/-- From the flag's routine on (`$AF32`), which may set `$0E` = 5, the mode is not wanted. -/
def bareAt (pc : UInt16) : Box := { extEntry pc 0xF9 with cells := sorted bodyC }
def bareOn (e : UInt16) (s : Box) : Bool := late.tripOk lightR (some (e, [bareAt e])) none tailHeld [] [s] []
def flagF : Follow := { held := heights ++ allKept.held ++ hisS ++ [0x9F, 0x791, 0x3D0], loose := [(0x0E, .set [5])] }
def flagOk : Bool := late.tripOk lightR (some (0xAF35, [bareAt 0xAF35])) none flagF [] [bodyAt 0xAF32] []

/-! ## Hurt and killed, exactly

As `Hits.outJ`: hurt, his speed is as it was; killed, `$0E` = `$B` and `$9F` = `$FC`.
-/

def killC : Cells := [(0x0E, .set [0xB]), (0x9F, .set [0xFC]), (0x747, .set [0xFF])]
def killF (w : List (UInt16 × UInt16)) : List Family := [⟨w, [⟨[], [killC]⟩]⟩]
def hurtF (w : List (UInt16 × UInt16)) : List Family := [⟨w.filter (·.1 != 0x9F), [⟨[], [Hits.outC]⟩]⟩]
theorem hurt3 : late.familiesOk headHints .top 0xD944 0xD955 0xF3 (hurtF Hits.outW3) = true := by native_decide
theorem kill3 : late.familiesOk headHints .top 0xD95D 0xD955 0xF3 (killF Hits.outW3) = true := by native_decide
theorem hurt5 : late.familiesOk headHints .top 0xD944 0xD955 0xF5 (hurtF Hits.outW) = true := by native_decide
theorem kill5 : late.familiesOk headHints .top 0xD95D 0xD955 0xF5 (killF Hits.outW) = true := by native_decide
def hurtJ {s : UInt8} {w : List (UInt16 × UInt16)} (h : late.familiesOk headHints .top 0xD944 0xD955 s (hurtF w) = true) (h1 : familiesFit (hurtF w) (w.filter (·.1 != 0x9F)) [Hits.outC] = true)
    (h2 : saved.all (fun a => !inRanges (w.filter (·.1 != 0x9F)) a) = true) : Joint late :=
  stretchJoint late h (w.filter (·.1 != 0x9F)) [] [Hits.outC] h1 h2 (fun _ => True) fun _ _ _ h => ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, h⟩
def killJ {s : UInt8} {w : List (UInt16 × UInt16)} (h : late.familiesOk headHints .top 0xD95D 0xD955 s (killF w) = true) (h1 : familiesFit (killF w) w [killC] = true)
    (h2 : saved.all (fun a => !inRanges w a) = true) : Joint late :=
  stretchJoint late h w [] [killC] h1 h2 (fun _ => True) fun _ _ _ h => ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, h⟩
def hurt3J : Joint late := hurtJ (w := Hits.outW3) hurt3 (by native_decide) (by native_decide)
def kill3J : Joint late := killJ (w := Hits.outW3) kill3 (by native_decide) (by native_decide)
def hurt5J : Joint late := hurtJ (w := Hits.outW) hurt5 (by native_decide) (by native_decide)
def kill5J : Joint late := killJ (w := Hits.outW) kill5 (by native_decide) (by native_decide)

def hisR : String := "\ntrack 9f\ntrack 791\ntrack e\ntrack 747\n"
def miscHeld : List UInt16 := (heights ++ allKept.held ++ hisS ++ [0x791, 0x3D0]).filter (· != 0x1E)
def miscF (l : Cells) : Follow := { held := miscHeld, loose := fcC ++ (modeC ++ l) }
def miscJs (l : Cells) : List (Station late) := [(.opt, hurt3J, miscF l), (.opt, kill3J, miscF l), (.opt, hurt3J, miscF l), (.opt, kill3J, miscF l), (.opt, hurt3J, miscF l), (.opt, kill3J, miscF l)]
/-- What a hammer's owner keeps of its state: slot 0's class. -/
def stateOf : Cls → Cells
  | .live => [(0x1E, .set [0, 4])]
  | .dead => [(0x1E, .set [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27])]
  | _ => []
def endBoxes (pc : UInt16) (h d tl : Cells) : List Box := [h, d].map fun h => { extEntry pc 0xF9 with cells := sorted (tl ++ h) }
def miscOk (l h : Cells) : Bool :=
  late.tripOk (lightR ++ hisR) (some (0xAF2C, endBoxes 0xAF2C h downC (bodyC ++ modeC))) none (miscF l) (cuts2 (miscJs l)) [{ extEntry 0xAF29 0xF9 with cells := sorted (l ++ ((bodyC ++ modeC) ++ h)) }] []
def timerF : Follow := { held := heights ++ allKept.held ++ hisS ++ [0x791, 0x3D0], loose := fcC }
def timerJs : List (Station late) := [(.opt, hurt5J, timerF), (.opt, kill5J, timerF)]
def timerOk (h : Cells) : Bool :=
  late.tripOk (lightR ++ hisR) (some (0xAF38, endBoxes 0xAF38 h doneC bodyC)) none timerF (cuts2 timerJs) [{ extEntry 0xAF35 0xF9 with cells := sorted (bodyC ++ h) }] []
def endJs : List (Station late) := [(.opt, lateLoadJ, tailHeld)]

end Smb.Level.Surface.Lanes
