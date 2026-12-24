import Smb.Bound.SweepPixel
import Smb.Routine.BlockBuffer

/-!
# Recover metatile coordinates from the very same block-buffer read

For a $E3E8 call the adder table index is the Y register plus one.
Both feet and all three player sizes are covered. A caller must still
establish that this is the right-foot call on the actual path and that
the loaded byte is the one the pipe routine uses.
-/
namespace Smb.Bound.Sweep.Foot
open Smb.Routine
abbrev Memory := UInt16 → UInt8

/-- Confinement *within* the two on-screen block buffers, not a claim
that $11 occurs nowhere else in CPU memory. -/
def Only (r : Memory) (tile : UInt8) (atCell : UInt16) : Prop :=
  ∀ i, 0x500 ≤ i → i ≤ 0x69F → r i = tile → i = atCell

/-- Exact range of the bounding-box adder bases, not all Y values at
all calls to the shared collision routine. -/
def Base (k : UInt8) : Prop := k = 0 ∨ k = 7 ∨ k = 14

def SizeTable (rom : Memory) : Prop :=
  ∀ k, Base k →
    bbXAdd rom (k+1) = 3 ∧ bbYAdd rom (k+1) = 32 ∧
    bbXAdd rom (k+2) = 12 ∧ bbYAdd rom (k+2) = 32

theorem table {rom : Memory} (h : CodeAt rom 0x63B0 blockBufferCode) : SizeTable rom := by
  simp only [CodeAt, blockBufferCode, UInt16.reduceAdd] at h
  obtain ⟨_,xl0,xr0,_,_,_,_,_,xl1,xr1,_,_,_,_,_,xl2,xr2,_,_,_,_,_,_,_,_,_,_,_,_,
    yl0,yr0,_,_,_,_,_,yl1,yr1,_,_,_,_,_,yl2,yr2,_⟩ := h
  intro k idx
  rcases idx with rfl | rfl | rfl
  · exact ⟨xl0,yl0,xr0,yr0⟩
  · exact ⟨xl1,yl1,xr1,yr1⟩
  · exact ⟨xl2,yl2,xr2,yr2⟩

def probe (rom r : Memory) (k : UInt8) := bbAddr rom r 0 k &&& 0x7FF

theorem address (rom r : Memory) (k : UInt8) :
    probe rom r k =
      Pixel.cell (r 0x6D) (r 0x86) (bbXAdd rom k) (r 0xCE) (bbYAdd rom k) := rfl

variable {rom r : Memory} {k : UInt8}

theorem constrained {dx tile : UInt8} {target : UInt16}
    (x : bbXAdd rom k = dx) (y : bbYAdd rom k = 32)
    (onMap : r 0xCE < 0xD0) (onlyAt : Only r tile target)
    (hit : bbTile rom r 0 k = tile) :
    Pixel.cell (r 0x6D) (r 0x86) dx (r 0xCE) 32 = target := by
  have h : r (probe rom r k) = tile := hit
  rw [address, x, y] at h
  have range := Pixel.resident (r 0x6D) (r 0x86) dx (r 0xCE) onMap
  exact onlyAt _ range.1 range.2 h

structure Contact (r : Memory) : Prop where
  cap : r 0x64A = 0x11
  column : (Pixel.world (r 0x6D) (r 0x86) + 12) >>> 4 &&& 31 = 26
  band : 0x70 ≤ r 0xCE ∧ r 0xCE ≤ 0x7F

theorem right_probe (tbl : SizeTable rom) (idx : Base k)
    (onMap : r 0xCE < 0xD0) (loc : Only r 0x11 0x64A)
    (hit : bbTile rom r 0 (k+2) = 0x11) :
    probe rom r (k+2) = 0x64A ∧ Contact r := by
  obtain ⟨_,_,x,y⟩ := tbl k idx
  have h := constrained x y onMap loc hit
  have a : probe rom r (k+2) = 0x64A := by rw [address,x,y,h]
  have val : r (probe rom r (k+2)) = 0x11 := hit
  rw [a] at val
  exact ⟨a,val,Pixel.right _ _ _ _ h,Pixel.band _ _ _ h⟩

/-- The same right-foot conclusion with the actual input register
notation used by Routine.bbFeet_call. -/
theorem call {y : UInt8} (tbl : SizeTable rom) (idx : Base k) (reg : y = k+1)
    (onMap : r 0xCE < 0xD0) (loc : Only r 0x11 0x64A)
    (hit : bbTile rom r 0 (y+1) = 0x11) : Contact r := by
  have e : y+1 = k+2 := by bv_decide
  rw [e] at hit
  exact (right_probe tbl idx onMap loc hit).2

/-- Two probes need not use the same RAM image. Require agreement only
on the physical horizontal position, not on scratch, stack or Y. -/
theorem both {r' : Memory} {k' : UInt8} (tbl : SizeTable rom)
    (idx : Base k) (idx' : Base k') (onMap : r 0xCE < 0xD0) (onMap' : r' 0xCE < 0xD0)
    (loc : Only r 0x10 0x649) (loc' : Only r' 0x11 0x64A)
    (left : bbTile rom r 0 (k+1) = 0x10) (right : bbTile rom r' 0 (k'+2) = 0x11)
    (pg : r 0x6D = r' 0x6D) (px : r 0x86 = r' 0x86) :
    r' 0x6D &&& 1 = 1 ∧ 148 ≤ r' 0x86 ∧ r' 0x86 ≤ 156 := by
  obtain ⟨x,y,_⟩ := tbl k idx
  obtain ⟨_,_,x',y'⟩ := tbl k' idx'
  have l := constrained x y onMap loc left
  have h := constrained x' y' onMap' loc' right
  rw [pg,px] at l
  exact Pixel.pipeWindow _ _ _ _ _ _ l h

#print axioms table
#print axioms right_probe
#print axioms both
end Smb.Bound.Sweep.Foot
