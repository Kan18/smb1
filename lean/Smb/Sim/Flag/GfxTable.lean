import Smb.Sim.Bgc.Tables

/-!
# `FPGfx` (`$B8AC` → `$AF35`): the flag's graphics tail, safety table (no `Stage` import)

From `FPGfx` (S = `$F7`, the return address `$AF34` at `$1F8`/`$1F9`, X = 5) through `GetEnemyOffscreenBits`
(`$F1AF`), `RelativeEnemyPosition` (`$F152`), `FlagpoleGfxHandler` (`$E54B`, with `DrawSpriteObject` `$EBB2` for
the score sprite when `$70F` ≠ 0) and the `rts` at `$B8B5` back to `$AF35` (S = `$F9`). Writable: scratch
`$00`-`$07`, stack `$1E0`-`$1F9`, the sprite page `$200`-`$2FF`, `$3AE`, `$3B9`, `$3D1`; everything else protected
(the model cells included). Entry facts: `$08` = 5 (`ldx $08` after `DrawSpriteObject`) and `$6EA` ∈ {`$28`,
`$70`, `$A8`} (slot 5's sprite offset; the flag's sprites are written at `$200 + $6EA` up to `+$14`, and the score
sprite at `+$0C`..`+$13`; an untracked `$6EA` lets them reach `$300`).
-/
namespace Smb.Sim.Flag
open Smb.Abs Smb.Mach Smb.Slice Smb.Plan Smb.Sim Smb.Sim.Leaf Smb.Sim.Bgc

/-- A PC the tail may run at: off the play run's boundaries, or its stop. -/
def okF (a : UInt16) : Bool := !bndLit.contains a || a == 0xAF35

def domF (T : Table) : Bool := (List.range 0x10000).all fun n => (T.at n.toUInt16).isEmpty || okF n.toUInt16

def textF : String := "entry B8AC F7
nes
exit AF35
x 5
prot 8 1df
prot 1fa 1ff
prot 300 3ad
prot 3af 3b8
prot 3ba 3d0
prot 3d2 7ff
track 0 f
track 1f8 1f9
cell 8 5
track 6ea
cell 6ea 28 70 a8
cell 1f8 34
cell 1f9 af
p 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cfgF : Config.C := Config.parse textF
def TF : Table := cfgF.tableWith G0 Smb.prg
def eF : Box := { pc := 0xB8AC, s := 0xF7, a := .top, x := .set [5], y := .top, p := PI, cells := [(0x008, .set [5]), (0x1F8, .set [0x34]), (0x1F9, .set [0xAF]), (0x6EA, .set [0x28, 0x70, 0xA8])] }

def checkF : Bool :=
  checkM Smb.Slice.rom cfgF.exitFn cfgF.protFn G0 TF && cfgF.exit == [0xAF35] && entryIn G0 TF eF &&
  allBoxes TF segBoxOk && domF TF && (TF.at 0xAF35).all (fun b => b.s == 0xF9)

/-- The table's size. -/
def sizeF : Nat := (List.range 0x10000).foldl (fun n a => n + (TF.at a.toUInt16).length) 0

/-! ## Phase 1: the `jsr` at `$AF32` to `FPGfx` (`$B8AC`), off the score path (safety only)

Entry cases (with `$1B` = `$30`): `$0E` ∈ 0–3; `$0E` ∈ 5–`$FF`; `$0E` = 4 with `$1D` ∈ 0–2 or 4–`$FF`; the slide step
`$0E` = 4, `$1D` = 3, `$D4` ≤ `$A9`, `$CE` ≤ `$A1`. `splitcb` keeps the cases apart, `splita` over the compare chain
(the checker does not refine A on `bne`). Writable: `$00–$08`, `$D4`, `$10D`, `$10E`, `$41C`, `$1E0–$1F9`.
-/

/-- A PC phase 1 may run at: off the play run's boundaries, or its entry. -/
def okF1 (a : UInt16) : Bool := !bndLit.contains a || a == 0xAF32

def domF1 (T : Table) : Bool := (List.range 0x10000).all fun n => (T.at n.toUInt16).isEmpty || okF1 n.toUInt16

def textF1 : String := "entry AF32 F9
nes
exit B8AC
prot 9 d3
prot d5 10c
prot 10f 1df
prot 1fa 41b
prot 41d 7ff
track 0 f
track 1b
track 1d
track ce
track d4
cell 1b 30
case e=0-3
case e=5-ff
case e=4 1d=0-2
case e=4 1d=4-ff
case e=4 1d=3 d4=0-a9 ce=0-a1
splitcb e af32 b8ac 4 5
splitcb 1d af32 b8ac 3 4
splita b85d b876
p 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cfgF1 : Config.C := Config.parse textF1
def TF1 : Table := cfgF1.tableWith G0 Smb.prg

def eF1 (cs : List (UInt16 × VS)) : Box :=
  { pc := 0xAF32, s := 0xF9, a := .top, x := .top, y := .top, p := PI, cells := cs }

/-- The five entry boxes. -/
def eF1s : List Box :=
  [eF1 [(0x0E, rng 0 3), (0x1B, .set [0x30])], eF1 [(0x0E, rng 5 0xFF), (0x1B, .set [0x30])],
   eF1 [(0x0E, .set [4]), (0x1B, .set [0x30]), (0x1D, rng 0 2)],
   eF1 [(0x0E, .set [4]), (0x1B, .set [0x30]), (0x1D, rng 4 0xFF)],
   eF1 [(0x0E, .set [4]), (0x1B, .set [0x30]), (0x1D, .set [3]), (0xCE, rng 0 0xA1), (0xD4, rng 0 0xA9)]]

def checkF1 : Bool :=
  checkM Smb.Slice.rom cfgF1.exitFn cfgF1.protFn G0 TF1 && cfgF1.exit == [0xB8AC] && eF1s.all (entryIn G0 TF1) &&
  allBoxes TF1 segBoxOk && domF1 TF1 && (TF1.at 0xAF35).isEmpty && (TF1.at 0xB8AC).isEmpty == false

end Smb.Sim.Flag
