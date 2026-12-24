import Smb.Sim.Detour
import Smb.Sim.Leaf.Table

/-!
# `PlayerBGCollision`'s two box tables (no `Stage` import: the checks take minutes)

The collision call `$B15A` (`jsr PlayerBGCollision`, S = `$F7`) to `$B15D` is cut at the head hit
(`jsr PlayerHeadCollision` at `$DCE4`), whose table does not close inside the caller's:

* **T1**: `$B15A` (S = `$F7`) to the first of `$B15D` (S = `$F7`) and `$BCED` (S = `$F3`, the head hit's entry). At
  `$BCED` every box puts the stack frame and the scratch cells inside the entry set of
  `headCollSafe_proved` (`hcExit`), and the three invariant cells `$3EE`, `$753`, `$398` back in their sets.
* **T2**: `$DCE7` (S = `$F5`, the head hit's return, with `PlayerBGCollision`'s return address `$B15C` at
  `$1F6`/`$1F7`) to `$B15D` (S = `$F7`).

`checkT1`/`checkT2` run `checkM` (every device) on each table plus the facts the composition needs (entry box,
exits, `segBoxOk`, every box PC off the play run's boundaries). They are run in `Smb.Sim.Bgc.Checks`; the
composition, from the two checks, is `Smb.Sim.Bgc.Seg`.
-/
namespace Smb.Sim.Bgc
open Smb.Abs Smb.Mach Smb.Slice Smb.Plan Smb.Sim Smb.Sim.Leaf

/-- `Smb.Sim.bndList`, repeated so that this module does not import `Stage` (`bndLit_eq` checks the copy). -/
def bndLit : List UInt16 :=
  [0x8082, 0x80AB, 0x80AE, 0x80C3, 0x80C6, 0x80E4, 0x80E7, 0x80EA, 0x80ED, 0x80F0, 0x8138, 0x8175, 0x8178,
   0xB0E9, 0xB12B, 0xB33E, 0xB35A, 0xB36C, 0xB36D, 0xB376, 0xB12E, 0xB14C, 0xB14F, 0xB152, 0xB155,
   0xB15A, 0xB15D, 0xAEF6, 0xAEFE, 0xAF01, 0xAF10, 0xAF13, 0xAF16, 0xAF19, 0xAF1C, 0xAF29, 0xAF2C, 0xAF2F,
   0xAF32, 0xAF35, 0xAF38, 0xAF3B, 0xAF67, 0xAF92]

/-- A PC the collision segment may run at: off the boundaries, or its own entry or stop. -/
def okPC (a : UInt16) : Bool := !bndLit.contains a || a == 0xB15A || a == 0xB15D

/-- Every PC with a box is allowed. -/
def domOk (T : Table) : Bool := (List.range 0x10000).all fun n => (T.at n.toUInt16).isEmpty || okPC n.toUInt16

/-- The run-invariant cells the head hit needs: `HP` (the part from `Ok`), and `PlayerSize $754 ≤ 1`, which
T1 needs to bound `$02` (it indexes `PlayerBGUpperExtent`). -/
def invCells : List (UInt16 × VS) :=
  [(0x3EE, .set [0, 1]), (0x753, .set [0, 1]), (0x398, .set [0]), (0x754, .set [0, 1])]

/-- What every box of T1 at `$BCED` must give: `headCollSafe_proved`'s entry, except `$300`, which comes from the
no-overflow assumption. -/
def hcExit : List (UInt16 × VS) :=
  [(0x1F4, .set [0xE6]), (0x1F5, .set [0xDC]), (0x1F6, .set [0x5C]), (0x1F7, .set [0xB1]), (0x007, .set [0x05]),
   (0x006, .set [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0A, 0x0B, 0x0C, 0x0D, 0x0E, 0x0F,
     0xD0, 0xD1, 0xD2, 0xD3, 0xD4, 0xD5, 0xD6, 0xD7, 0xD8, 0xD9, 0xDA, 0xDB, 0xDC, 0xDD, 0xDE, 0xDF]),
   (0x002, .set [0x00, 0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80, 0x90, 0xA0, 0xB0, 0xC0])] ++ invCells

/-- Bands of `Player_Y_Position $CE` (cut at the compares of the head check: `$10`/`$20`/`$AD` are
`PlayerBGUpperExtent` for X = 1/0/2, `$CF` is the bottom of the screen) and of `CrouchingFlag $714` (0 or not). -/
def rng (a b : Nat) : VS := .set ((List.range (b + 1 - a)).map fun i => (a + i).toUInt8)
def ceBands : List VS := [rng 0 0x0F, rng 0x10 0x1F, rng 0x20 0xAC, rng 0xAD 0xCE, rng 0xCF 0xFF]
def crBands : List VS := [rng 0 0, rng 0x01 0x7F, rng 0x80 0xFF]

/-- T1's config, with the invariant cells; one entry box per band of `$CE`, value of
`$754` and band of `$714`, kept apart up to the head check (`HeadChk` compares `$CE` with
`PlayerBGUpperExtent,X`, X = `$754` + (`$714` ≠ 0)); `Y` kept apart in `GetBlockBufferAddr` (`$06`); and the
adder offset `$EB` (Mario's size and crouch) kept apart in `BlockBufferCollision` and `GetBlockBufferAddr`, so
that `$CE`'s bound for each size reaches the computation of `$02`. -/
def textT1 : String := "entry B15A F7
exit B15D
track 1e0 1ff
track 0 f
p 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff
fast
exit BCED
track 3ee
cell 3ee 0 1
track 753
cell 753 0 1
track 398
cell 398 0
track ce
track 754
track 714
track eb
splitcb ce B15A DCC4 10 20 ad cf
splitcr 754 B15A DCC4
splitcb 714 B15A DCC4 1 80
splity 9BDD 9BF5
splitcr eb E3E8 E431
splitcr eb 9BDD 9BF5
case ce=0-f 754=0 714=0
case ce=0-f 754=0 714=1-7f
case ce=0-f 754=0 714=80-ff
case ce=0-f 754=1 714=0
case ce=0-f 754=1 714=1-7f
case ce=0-f 754=1 714=80-ff
case ce=10-1f 754=0 714=0
case ce=10-1f 754=0 714=1-7f
case ce=10-1f 754=0 714=80-ff
case ce=10-1f 754=1 714=0
case ce=10-1f 754=1 714=1-7f
case ce=10-1f 754=1 714=80-ff
case ce=20-ac 754=0 714=0
case ce=20-ac 754=0 714=1-7f
case ce=20-ac 754=0 714=80-ff
case ce=20-ac 754=1 714=0
case ce=20-ac 754=1 714=1-7f
case ce=20-ac 754=1 714=80-ff
case ce=ad-ce 754=0 714=0
case ce=ad-ce 754=0 714=1-7f
case ce=ad-ce 754=0 714=80-ff
case ce=ad-ce 754=1 714=0
case ce=ad-ce 754=1 714=1-7f
case ce=ad-ce 754=1 714=80-ff
case ce=cf-ff 754=0 714=0
case ce=cf-ff 754=0 714=1-7f
case ce=cf-ff 754=0 714=80-ff
case ce=cf-ff 754=1 714=0
case ce=cf-ff 754=1 714=1-7f
case ce=cf-ff 754=1 714=80-ff
"

def cfgT1 : Config.C := Config.parse textT1
def T1 : Table := cfgT1.tableWith G0 Smb.prg
/-- The entry box for the bands `bc` of `$CE` and `bk` of `$714` and `$754 = z` (cells in address order, as
`Box.le` wants). -/
def cellsT1 (bc : VS) (z : UInt8) (bk : VS) : List (UInt16 × VS) :=
  [(0x0CE, bc), (0x398, .set [0]), (0x3EE, .set [0, 1]), (0x714, bk), (0x753, .set [0, 1]), (0x754, .set [z])]
def eT1 (bc : VS) (z : UInt8) (bk : VS) : Box :=
  { pc := 0xB15A, s := 0xF7, a := .top, x := .top, y := .top, p := PI, cells := cellsT1 bc z bk }

/-- Every value is in some band. -/
def bandsCover : Bool :=
  (List.range 256).all fun n => ceBands.any (·.mem n.toUInt8) && crBands.any (·.mem n.toUInt8)

def exitHC (b : Box) : Bool :=
  b.s == 0xF3 && hcExit.all fun c => (readVS Smb.Slice.rom G0 b c.1).sub c.2

def checkT1 : Bool :=
  checkM Smb.Slice.rom cfgT1.exitFn cfgT1.protFn G0 T1 && cfgT1.exit == [0xBCED, 0xB15D] &&
  ceBands.all (fun bc => [0, 1].all fun z => crBands.all fun bk => entryIn G0 T1 (eT1 bc z bk)) &&
  allBoxes T1 segBoxOk && domOk T1 && (T1.at 0xBCED).all exitHC &&
  (T1.at 0xB15D).all (fun b => b.s == 0xF7)

def textT2 : String := "entry DCE7 F5
exit B15D
track 1e0 1ff
track 0 f
p 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff
fast
cell 1f6 5c
cell 1f7 b1
"

def cfgT2 : Config.C := Config.parse textT2
def T2 : Table := cfgT2.tableWith G0 Smb.prg
def eT2 : Box :=
  { pc := 0xDCE7, s := 0xF5, a := .top, x := .top, y := .top, p := PI, cells := [(0x1F6, .set [0x5C]), (0x1F7, .set [0xB1])] }

def checkT2 : Bool :=
  checkM Smb.Slice.rom cfgT2.exitFn cfgT2.protFn G0 T2 && cfgT2.exit == [0xB15D] &&
  entryIn G0 T2 eT2 && allBoxes T2 segBoxOk && domOk T2 && (T2.at 0xB15D).all (fun b => b.s == 0xF7)

theorem bandsCover_ok : bandsCover = true := by native_decide

end Smb.Sim.Bgc
