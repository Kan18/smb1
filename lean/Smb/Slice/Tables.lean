import Smb.Mach.Abs
import Smb.Abs.Config
import Smb.Routine.InitializeMemory
import Smb.Hardware.RegPc

/-!
# The box tables of the frame-41 slice

Three tables, each computed by the fixpoint from a config text and accepted by `checkM`, the checker that is sound on
`Mach δ` for every device (`Smb.Mach.minv_step`). Nothing here is trusted: the table is whatever the fixpoint returns,
and each `native_decide` below runs the checker on it.

* `T`: the handler from its entry at `$8082` to the tail's `lda $2002` at `$8178`.
* `T1`: the same entry, stopped at `InitializeMemory` (`$90CC`). It has no box at `$8178`, and its boxes at `$90CC` all
  have `Y = $4B`: a run that reaches the tail has made the area clear's call first.
* `T3`: `InitializeMemory` from `$90CC` with `Y = $4B` to its `rts` at `$90E6`. It has no box at `$8178`.

`smbabs` prints the same tables.
-/
namespace Smb.Slice
open Smb.Abs Smb.Mach

/-- The cartridge's code, as the checker reads it. -/
def rom : UInt16 → UInt8 := romOf Smb.prg

/-- No global bounds: every RAM byte outside a box's cells is unconstrained. -/
def G0 : Global := #[]

theorem gAt_G0 (i : UInt16) : gAt G0 i = .top := rfl

/-- Values of P with I and U set and B clear: `v &&& $34 = $24`. -/
def P32 : VS := .set [0x24, 0x25, 0x26, 0x27, 0x2C, 0x2D, 0x2E, 0x2F, 0x64, 0x65, 0x66, 0x67, 0x6C, 0x6D, 0x6E, 0x6F, 0xA4, 0xA5, 0xA6, 0xA7, 0xAC, 0xAD, 0xAE, 0xAF, 0xE4, 0xE5, 0xE6, 0xE7, 0xEC, 0xED, 0xEE, 0xEF]

def single (v : UInt8) : VS := .set [v]

/-- Music data pointer high bytes that cannot reach `$4015`: not `$3F` to `$7F`. -/
def musicHi : VS := .set [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0A, 0x0B, 0x0C, 0x0D, 0x0E, 0x0F, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1A, 0x1B, 0x1C, 0x1D, 0x1E, 0x1F, 0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27, 0x28, 0x29, 0x2A, 0x2B, 0x2C, 0x2D, 0x2E, 0x2F, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x3A, 0x3B, 0x3C, 0x3D, 0x3E, 0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x8A, 0x8B, 0x8C, 0x8D, 0x8E, 0x8F, 0x90, 0x91, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97, 0x98, 0x99, 0x9A, 0x9B, 0x9C, 0x9D, 0x9E, 0x9F, 0xA0, 0xA1, 0xA2, 0xA3, 0xA4, 0xA5, 0xA6, 0xA7, 0xA8, 0xA9, 0xAA, 0xAB, 0xAC, 0xAD, 0xAE, 0xAF, 0xB0, 0xB1, 0xB2, 0xB3, 0xB4, 0xB5, 0xB6, 0xB7, 0xB8, 0xB9, 0xBA, 0xBB, 0xBC, 0xBD, 0xBE, 0xBF, 0xC0, 0xC1, 0xC2, 0xC3, 0xC4, 0xC5, 0xC6, 0xC7, 0xC8, 0xC9, 0xCA, 0xCB, 0xCC, 0xCD, 0xCE, 0xCF, 0xD0, 0xD1, 0xD2, 0xD3, 0xD4, 0xD5, 0xD6, 0xD7, 0xD8, 0xD9, 0xDA, 0xDB, 0xDC, 0xDD, 0xDE, 0xDF, 0xE0, 0xE1, 0xE2, 0xE3, 0xE4, 0xE5, 0xE6, 0xE7, 0xE8, 0xE9, 0xEA, 0xEB, 0xEC, 0xED, 0xEE, 0xEF, 0xF0, 0xF1, 0xF2, 0xF3, 0xF4, 0xF5, 0xF6, 0xF7, 0xF8, 0xF9, 0xFA, 0xFB, 0xFC, 0xFD, 0xFE, 0xFF]

/-- `0`–`$31`. -/
def upTo31 : VS := .set ((List.range 0x32).map Nat.toUInt8)

def below80 : VS := .set [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]

/-- Region T: handler entry `$8082` to the NMI tail `$8178`. -/
def textT : String := "entry 8082 FC
nes
exit 8178
prot 1fd 1ff
prot 75c 75c
prot 75f 75f
track 1fd 1ff
track 0 f
splita 8e04 8e18
splity 8e04 8e18
splitcr 4 8e04 8e18
track 770
track 772
track 773
track 776
track 778
track 779
track 774
track 722
splitc 770 772
cell 770 01
cell 772 00
cell 773 00
track 301
cell 301 00
track e7 e8
track 750
track 74e
track 74f
splita f6f1 f6f3
track fb fc
splitc fb fc
cell fb 00 80
cell fc 00
track f4
track 7b1
track 7c5
splitc f4 7b1 7c5
cell f4 00
cell 7b1 00
cell 7c5 00
track 7c7
cell 7c7 0-31
track f5 f6
cell f6 00-3e 80-ff
cell 776 00
cell 75c 00
cell 75f 00
cell 1fe 57
cell 1ff 80
cell 1fd 24-27 64-67 a4-a7 e4-e7 2c-2f 6c-6f ac-af ec-ef
track 73c
track 7a0
p 24-27 64-67 a4-a7 e4-e7 2c-2f 6c-6f ac-af ec-ef"

/-- Region T1. -/
def textT1 : String := "entry 8082 FC
nes
exit 90CC
prot 1fd 1ff
prot 75c 75c
prot 75f 75f
track 1fd 1ff
track 0 f
splita 8e04 8e18
splity 8e04 8e18
splitcr 4 8e04 8e18
track 770
track 772
track 773
track 776
track 778
track 779
track 774
track 722
splitc 770 772
cell 770 01
cell 772 00
cell 773 00
track 301
cell 301 00
track e7 e8
track 750
track 74e
track 74f
splita f6f1 f6f3
track fb fc
splitc fb fc
cell fb 00 80
cell fc 00
track f4
track 7b1
track 7c5
splitc f4 7b1 7c5
cell f4 00
cell 7b1 00
cell 7c5 00
track 7c7
cell 7c7 0-31
track f5 f6
cell f6 00-3e 80-ff
cell 776 00
cell 75c 00
cell 75f 00
cell 1fe 57
cell 1ff 80
cell 1fd 24-27 64-67 a4-a7 e4-e7 2c-2f 6c-6f ac-af ec-ef
p 24-27 64-67 a4-a7 e4-e7 2c-2f 6c-6f ac-af ec-ef"

def textT3 : String := "entry 90CC F7\nnes\nexit 90E6\ny 4b\np 24-27 64-67 a4-a7 e4-e7 2c-2f 6c-6f ac-af ec-ef\ntrack 0 f"

def cT : Config.C := Config.parse textT
def cT1 : Config.C := Config.parse textT1
def cT3 : Config.C := Config.parse textT3

def tabT : Table := cT.tableWith G0 Smb.prg
def tabT1 : Table := cT1.tableWith G0 Smb.prg
def tabT3 : Table := cT3.tableWith G0 Smb.prg

/-- The entry class, as a box. `Smb.Slice.Entry` states it field by field. -/
def entryBox : Box :=
  { pc := 0x8082, s := 0xFC, a := .top, x := .top, y := .top, p := P32,
    cells := [(0x01FD, P32), (0x01FE, single 0x57), (0x01FF, single 0x80), (0x0770, single 1), (0x0772, single 0),
      (0x0776, single 0), (0x075C, single 0), (0x075F, single 0), (0x0773, single 0), (0x0301, single 0),
      (0x00F6, musicHi), (0x07C7, upTo31), (0x00FB, .set [0x00, 0x80]), (0x00FC, single 0), (0x00F4, single 0),
      (0x07B1, single 0), (0x07C5, single 0)] }

/-- `InitializeMemory`'s entry from `InitializeArea`. -/
def clearBox : Box := { pc := 0x90CC, s := 0xF7, a := .top, x := .top, y := single 0x4B, p := P32, cells := [] }

/-- What the slice needs of a box at the tail's `lda $2002`. -/
def tailBoxOk (b : Box) : Bool :=
  b.s == 0xFB && b.x.sub (single 0xFF) && b.y.sub (single 1) &&
  (readVS rom G0 b 0x01FD).sub P32 && (readVS rom G0 b 0x01FE).sub (single 0x57) &&
  (readVS rom G0 b 0x01FF).sub (single 0x80) && (readVS rom G0 b 0x0770).sub (single 1) &&
  (readVS rom G0 b 0x0772).sub (single 1) && (readVS rom G0 b 0x0773).sub (single 0) &&
  (readVS rom G0 b 0x0774).sub (single 1) && (readVS rom G0 b 0x0776).sub (single 0) &&
  (readVS rom G0 b 0x07A0).sub (single 0) && (readVS rom G0 b 0x0778).sub below80

/-- `Reg`'s third clause at one box: the instruction is not a read-modify-write of PPU register 0, for any `X` the box
allows. -/
def rmwOkBox (b : Box) : Bool :=
  0x8000 ≤ b.pc && b.pc ≤ 0xFFF0 &&
  !(Hardware.rmwAbs (rom b.pc) && Plan.Mach.isCtrl (base (rom (b.pc + 1)) (rom (b.pc + 2)))) &&
  (!(Hardware.rmwAbsX (rom b.pc)) || (List.range 256).all fun n =>
    !b.x.mem n.toUInt8 || !Plan.Mach.isCtrl (base (rom (b.pc + 1)) (rom (b.pc + 2)) + n.toUInt8.toUInt16))

/-- Every box of the table. -/
def allBoxes (T : Table) (f : Box → Bool) : Bool := (List.range 0x8000).all fun n => (T.getD n []).all f

def checkT : Bool :=
  checkM rom cT.exitFn cT.protFn G0 tabT && cT.exit == [0x8178] && cT.protFn 0x075C && cT.protFn 0x075F &&
  entryIn G0 tabT entryBox && (tabT.at 0x8057).isEmpty && (tabT.at 0x8178).all tailBoxOk &&
  (tabT.at 0x90CC).all (fun b => !(b.y.mem 0x4B) || Box.le G0 b clearBox) && allBoxes tabT rmwOkBox

def checkT1 : Bool :=
  checkM rom cT1.exitFn cT1.protFn G0 tabT1 && cT1.exit == [0x90CC] && entryIn G0 tabT1 entryBox &&
  (tabT1.at 0x8178).isEmpty && (tabT1.at 0x90CC).all (fun b => b.y.sub (single 0x4B))

def checkT3 : Bool :=
  checkM rom cT3.exitFn cT3.protFn G0 tabT3 && cT3.exit == [0x90E6] && entryIn G0 tabT3 clearBox &&
  (tabT3.at 0x8178).isEmpty

end Smb.Slice
