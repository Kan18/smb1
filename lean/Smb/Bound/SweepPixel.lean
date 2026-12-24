import Std.Tactic.BVDecide

/-!
# A page-carry-safe inversion of the NES block-buffer address

The horizontal address is considered together with the vertical offset.
The row byte can wrap; a low-column test alone would be unsound. We do
not assume any bound on the vertical position or on either adder byte.
All right shifts and masks below use the original unsigned word widths.
-/
namespace Smb.Bound.Sweep.Pixel

def col (page x dx : UInt8) : UInt8 :=
  let carry : UInt8 := bif dx.toUInt16 + x.toUInt16 > 0xFF then 1 else 0
  (((page+carry) &&& 1) <<< 4) ||| ((dx+x) >>> 4)

def cell (page x dx y dy : UInt8) : UInt16 :=
  let c := col page x dx
  let lo := (c &&& 0x0F) + (bif c >>> 4 == 0 then 0 else 0xD0)
  let row := ((y+dy) &&& 0xF0) - 0x20
  ((((0x05 : UInt16) <<< 8) ||| lo.toUInt16) + row.toUInt16) &&& 0x7FF

def world (page x : UInt8) : UInt16 := page.toUInt16 * 256 + x.toUInt16

theorem shift (page x dx : UInt8) :
    (col page x dx).toUInt16 = ((world page x + dx.toUInt16) >>> 4 &&& 31) := by
  unfold col world
  bv_decide

/-- The first buffer can start at most at $50F and add at most $F0.
Consequently any hit at address $600 or above uses the second buffer.
The low nibble gives the offset within that buffer's 16 columns. -/
theorem second (page x dx y dy : UInt8) (addr : UInt16)
    (high : 0x600 ≤ addr) (probe : cell page x dx y dy = addr) :
    ((world page x + dx.toUInt16) >>> 4 &&& 31) = 16 + (addr &&& 15) := by
  rw [← shift]
  unfold cell at probe
  have bound : col page x dx ≤ 31 := by unfold col; bv_decide
  generalize col page x dx = c at *
  bv_decide

/-- Only use a tile localization proof on the actual $500–$69F buffer.
Unbounded row wrap can otherwise read bytes of unrelated game state. -/
theorem resident (page x dx y : UInt8) (low : y < 0xD0) :
    0x500 ≤ cell page x dx y 32 ∧ cell page x dx y 32 ≤ 0x69F := by
  unfold cell
  generalize col page x dx = c
  bv_decide

theorem band (page x y : UInt8) (probe : cell page x 12 y 32 = 0x64A) :
    0x70 ≤ y ∧ y ≤ 0x7F := by
  unfold cell at probe
  generalize col page x 12 = c at probe
  bv_decide

/-- $64A is the unique candidate for the right cap. -/
theorem right (page x y dy : UInt8) (probe : cell page x 12 y dy = 0x64A) :
    ((world page x + 12) >>> 4 &&& 31) = 26 :=
  second page x 12 y dy 0x64A (by decide) probe

/-- Verified 16-bit arithmetic from the pipe-review experiment; do not
replace the screen relation by a nonwrapping subtraction. -/
theorem window (p l : UInt16) (shown : p - l + 1 ≤ 0xF1)
    (floor : 421 ≤ l) (short : p = 65535 ∨ p < 916)
    (tile : (p + 12) >>> 4 &&& 31 = 26) : False := by bv_decide

/-- With both feet available we can use a weaker screen floor. -/
theorem pairWindow (p l : UInt16) (shown : p - l + 1 ≤ 0xF1)
    (floor : 414 ≤ l) (short : p = 65535 ∨ p < 916)
    (left : (p + 3) >>> 4 &&& 31 = 25)
    (right : (p + 12) >>> 4 &&& 31 = 26) : False := by bv_decide

/-- Project the familiar tight page/position cut from actual probes. -/
theorem pipeWindow (pg x y dy y' dy' : UInt8)
    (left : cell pg x 3 y dy = 0x649) (rightHit : cell pg x 12 y' dy' = 0x64A) :
    pg &&& 1 = 1 ∧ 148 ≤ x ∧ x ≤ 156 := by
  have l : ((world pg x + 3) >>> 4 &&& 31) = 25 :=
    second pg x 3 y dy 0x649 (by decide) left
  have r := right pg x y' dy' rightHit
  clear left rightHit
  unfold world at l r
  bv_decide

#print axioms second
#print axioms pipeWindow
end Smb.Bound.Sweep.Pixel
