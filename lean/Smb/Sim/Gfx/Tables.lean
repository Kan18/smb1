import Smb.Sim.Bgc.Tables

/-!
# `PlayerGfxHandler`'s box tables (no `Stage` import; the checks are in `Smb.Sim.Gfx.Checks`)

The handler call `$AF16` (`jsr PlayerGfxHandler`, S = `$F9`) to `$AF19`, in three pieces:

* **B** (blink skip, `$79E` ≠ 0 and `$09` odd): `$AF16` to `$AF19`; every RAM byte but the return address
  `$1F8`/`$1F9` protected.
* **P1a** / **P1b** (no blink skip: `$79E` = 0, or `$79E` ≠ 0 and `$09` even; one table each, as a joined
  entry would let the blink path in): `$AF16` to `$EFC6` (in `RenderPlayerSub`, just after
  `sta $0755`); writable: scratch `$00`-`$07`, stack `$1F0`-`$1F9`, `$6D5`, and the model cells `$70B`, `$70D`,
  `$755`, `$781`. Safety only: the values come from the `Plain` call theorem `gfx_call`.
* **P2n** / **P2s**: `$EFC6` (S = `$F5`, or `$F3` when swimming, with the return addresses on the stack) to
  `$AF19`, the sprite drawing; with `$6E4` = 4 and `$711` = 0, writable: scratch `$00`-`$07`, stack `$1F0`-`$1F9`,
  the sprite page `$200`-`$2FF`, `$6D5`. Everything else (the model cells included) is protected.

Every box is at a PC off the play run's boundaries (or at `$AF16`/`$AF19`); P1 has no box at `$AF19`; every
box at `$AF19` has S = `$F9`.
-/
namespace Smb.Sim.Gfx
open Smb.Abs Smb.Mach Smb.Slice Smb.Plan Smb.Sim Smb.Sim.Leaf Smb.Sim.Bgc

/-- A PC the handler call may run at. -/
def okG (a : UInt16) : Bool := !bndLit.contains a || a == 0xAF16 || a == 0xAF19

def domG (T : Table) : Bool := (List.range 0x10000).all fun n => (T.at n.toUInt16).isEmpty || okG n.toUInt16

def evens : VS := .set [0x00, 0x02, 0x04, 0x06, 0x08, 0x0A, 0x0C, 0x0E, 0x10, 0x12, 0x14, 0x16, 0x18, 0x1A, 0x1C, 0x1E, 0x20, 0x22, 0x24, 0x26, 0x28, 0x2A, 0x2C, 0x2E, 0x30, 0x32, 0x34, 0x36, 0x38, 0x3A, 0x3C, 0x3E, 0x40, 0x42, 0x44, 0x46, 0x48, 0x4A, 0x4C, 0x4E, 0x50, 0x52, 0x54, 0x56, 0x58, 0x5A, 0x5C, 0x5E, 0x60, 0x62, 0x64, 0x66, 0x68, 0x6A, 0x6C, 0x6E, 0x70, 0x72, 0x74, 0x76, 0x78, 0x7A, 0x7C, 0x7E, 0x80, 0x82, 0x84, 0x86, 0x88, 0x8A, 0x8C, 0x8E, 0x90, 0x92, 0x94, 0x96, 0x98, 0x9A, 0x9C, 0x9E, 0xA0, 0xA2, 0xA4, 0xA6, 0xA8, 0xAA, 0xAC, 0xAE, 0xB0, 0xB2, 0xB4, 0xB6, 0xB8, 0xBA, 0xBC, 0xBE, 0xC0, 0xC2, 0xC4, 0xC6, 0xC8, 0xCA, 0xCC, 0xCE, 0xD0, 0xD2, 0xD4, 0xD6, 0xD8, 0xDA, 0xDC, 0xDE, 0xE0, 0xE2, 0xE4, 0xE6, 0xE8, 0xEA, 0xEC, 0xEE, 0xF0, 0xF2, 0xF4, 0xF6, 0xF8, 0xFA, 0xFC, 0xFE]
def odds : VS := .set [0x01, 0x03, 0x05, 0x07, 0x09, 0x0B, 0x0D, 0x0F, 0x11, 0x13, 0x15, 0x17, 0x19, 0x1B, 0x1D, 0x1F, 0x21, 0x23, 0x25, 0x27, 0x29, 0x2B, 0x2D, 0x2F, 0x31, 0x33, 0x35, 0x37, 0x39, 0x3B, 0x3D, 0x3F, 0x41, 0x43, 0x45, 0x47, 0x49, 0x4B, 0x4D, 0x4F, 0x51, 0x53, 0x55, 0x57, 0x59, 0x5B, 0x5D, 0x5F, 0x61, 0x63, 0x65, 0x67, 0x69, 0x6B, 0x6D, 0x6F, 0x71, 0x73, 0x75, 0x77, 0x79, 0x7B, 0x7D, 0x7F, 0x81, 0x83, 0x85, 0x87, 0x89, 0x8B, 0x8D, 0x8F, 0x91, 0x93, 0x95, 0x97, 0x99, 0x9B, 0x9D, 0x9F, 0xA1, 0xA3, 0xA5, 0xA7, 0xA9, 0xAB, 0xAD, 0xAF, 0xB1, 0xB3, 0xB5, 0xB7, 0xB9, 0xBB, 0xBD, 0xBF, 0xC1, 0xC3, 0xC5, 0xC7, 0xC9, 0xCB, 0xCD, 0xCF, 0xD1, 0xD3, 0xD5, 0xD7, 0xD9, 0xDB, 0xDD, 0xDF, 0xE1, 0xE3, 0xE5, 0xE7, 0xE9, 0xEB, 0xED, 0xEF, 0xF1, 0xF3, 0xF5, 0xF7, 0xF9, 0xFB, 0xFD, 0xFF]

def textB : String := "entry AF16 F9
nes
exit AF19
prot 0 1f7
prot 1fa 7ff
track 0 f
track 79e
cell 79e 1-ff
cell 9 1 3 5 7 9 b d f 11 13 15 17 19 1b 1d 1f 21 23 25 27 29 2b 2d 2f 31 33 35 37 39 3b 3d 3f 41 43 45 47 49 4b 4d 4f 51 53 55 57 59 5b 5d 5f 61 63 65 67 69 6b 6d 6f 71 73 75 77 79 7b 7d 7f 81 83 85 87 89 8b 8d 8f 91 93 95 97 99 9b 9d 9f a1 a3 a5 a7 a9 ab ad af b1 b3 b5 b7 b9 bb bd bf c1 c3 c5 c7 c9 cb cd cf d1 d3 d5 d7 d9 db dd df e1 e3 e5 e7 e9 eb ed ef f1 f3 f5 f7 f9 fb fd ff
p 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cfgB : Config.C := Config.parse textB
def TB : Table := cfgB.tableWith G0 Smb.prg
def eB : Box := { pc := 0xAF16, s := 0xF9, a := .top, x := .top, y := .top, p := PI, cells := [(0x009, odds), (0x79E, rng 1 0xFF)] }

def checkB : Bool :=
  checkM Smb.Slice.rom cfgB.exitFn cfgB.protFn G0 TB && cfgB.exit == [0xAF19] && entryIn G0 TB eB &&
  allBoxes TB segBoxOk && domG TB && (TB.at 0xAF19).all (fun b => b.s == 0xF9)

def textP1a : String := "entry AF16 F9
nes
exit EFC6
prot 8 1ef
prot 1fa 6d4
prot 6d6 70a
prot 70c 70c
prot 70e 754
prot 756 780
prot 782 7ff
track 0 f
track 79e
cell 79e 0
p 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cfgP1a : Config.C := Config.parse textP1a
def TP1a : Table := cfgP1a.tableWith G0 Smb.prg
def eP1a : Box := { pc := 0xAF16, s := 0xF9, a := .top, x := .top, y := .top, p := PI, cells := [(0x79E, .set [0])] }

def checkP1a : Bool :=
  checkM Smb.Slice.rom cfgP1a.exitFn cfgP1a.protFn G0 TP1a && cfgP1a.exit == [0xEFC6] && entryIn G0 TP1a eP1a &&
  allBoxes TP1a segBoxOk && domG TP1a && (TP1a.at 0xAF19).isEmpty

def textP1b : String := "entry AF16 F9
nes
exit EFC6
prot 8 1ef
prot 1fa 6d4
prot 6d6 70a
prot 70c 70c
prot 70e 754
prot 756 780
prot 782 7ff
track 0 f
track 79e
cell 79e 1-ff
cell 9 0 2 4 6 8 a c e 10 12 14 16 18 1a 1c 1e 20 22 24 26 28 2a 2c 2e 30 32 34 36 38 3a 3c 3e 40 42 44 46 48 4a 4c 4e 50 52 54 56 58 5a 5c 5e 60 62 64 66 68 6a 6c 6e 70 72 74 76 78 7a 7c 7e 80 82 84 86 88 8a 8c 8e 90 92 94 96 98 9a 9c 9e a0 a2 a4 a6 a8 aa ac ae b0 b2 b4 b6 b8 ba bc be c0 c2 c4 c6 c8 ca cc ce d0 d2 d4 d6 d8 da dc de e0 e2 e4 e6 e8 ea ec ee f0 f2 f4 f6 f8 fa fc fe
p 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cfgP1b : Config.C := Config.parse textP1b
def TP1b : Table := cfgP1b.tableWith G0 Smb.prg
def eP1b : Box := { pc := 0xAF16, s := 0xF9, a := .top, x := .top, y := .top, p := PI, cells := [(0x009, evens), (0x79E, rng 1 0xFF)] }

def checkP1b : Bool :=
  checkM Smb.Slice.rom cfgP1b.exitFn cfgP1b.protFn G0 TP1b && cfgP1b.exit == [0xEFC6] && entryIn G0 TP1b eP1b &&
  allBoxes TP1b segBoxOk && domG TP1b && (TP1b.at 0xAF19).isEmpty

def textN : String := "entry EFC6 F5
nes
exit AF19
prot 8 1ef
prot 1fa 1ff
prot 300 6d4
prot 6d6 7ff
track 0 f
track 1f0 1f9
track 6e4
track 711
cell 6e4 4
cell 711 0
cell 7 4
cell 1f6 4c
cell 1f7 ef
cell 1f8 18
cell 1f9 af
splita efbe efbe
splitcr 7 8000 ffff
splity ef73 ef77
splita ef76 ef77
p 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cfgN : Config.C := Config.parse textN
def TN : Table := cfgN.tableWith G0 Smb.prg
def eN : Box := { pc := 0xEFC6, s := 0xF5, a := .top, x := .top, y := .top, p := PI, cells := [(0x007, .set [4]), (0x1F6, .set [0x4C]), (0x1F7, .set [0xEF]), (0x1F8, .set [0x18]), (0x1F9, .set [0xAF]),
    (0x6E4, .set [4]), (0x711, .set [0])] }

def checkN : Bool :=
  checkM Smb.Slice.rom cfgN.exitFn cfgN.protFn G0 TN && cfgN.exit == [0xAF19] && entryIn G0 TN eN &&
  allBoxes TN segBoxOk && domG TN && (TN.at 0xAF19).all (fun b => b.s == 0xF9)

def textS : String := "entry EFC6 F3
nes
exit AF19
prot 8 1ef
prot 1fa 1ff
prot 300 6d4
prot 6d6 7ff
track 0 f
track 1f0 1f9
track 6e4
track 711
cell 6e4 4
cell 711 0
cell 7 4
cell 1f4 4c
cell 1f5 ef
cell 1f6 b
cell 1f7 ef
cell 1f8 18
cell 1f9 af
splita efbe efbe
splitcr 7 8000 ffff
splity ef73 ef77
splita ef76 ef77
p 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cfgS : Config.C := Config.parse textS
def TS : Table := cfgS.tableWith G0 Smb.prg
def eS : Box := { pc := 0xEFC6, s := 0xF3, a := .top, x := .top, y := .top, p := PI, cells := [(0x007, .set [4]), (0x1F4, .set [0x4C]), (0x1F5, .set [0xEF]), (0x1F6, .set [0x0B]), (0x1F7, .set [0xEF]),
    (0x1F8, .set [0x18]), (0x1F9, .set [0xAF]), (0x6E4, .set [4]), (0x711, .set [0])] }

def checkS : Bool :=
  checkM Smb.Slice.rom cfgS.exitFn cfgS.protFn G0 TS && cfgS.exit == [0xAF19] && entryIn G0 TS eS &&
  allBoxes TS segBoxOk && domG TS && (TS.at 0xAF19).all (fun b => b.s == 0xF9)

end Smb.Sim.Gfx
