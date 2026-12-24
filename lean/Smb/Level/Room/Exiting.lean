import Smb.Level.Room.Load
import Smb.Bound.SweepRiseOrder

/-!
# The end of the side walk in the bonus room

`Exiting`: what the walk into the side pipe (`Side`) leaves, and what the load of 1-1's main area (`Climb`) starts from.
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Plan Smb.Hardware Smb.Abs Smb.Mach Smb.Sim Smb.Sum Smb.Level Smb.Level.Play

/-- The side walk is over: mode 1, task 0. The next handler run clears the level. What is fixed besides the sound cells is in `exitCells`,
`leaveCells` and `carried`; everything else may have any value. -/
structure Exiting (c : Plan.Core) : Prop where
  code : Code cart c.p
  aligned : Aligned c
  fits : Fits (entry exitG) c.p
  bufs : Committed.Committed 52 33 c.p.ram

private theorem exit_sizes : ((gAt (entry exitG).g 0x754).sub (below 2) && (gAt (entry exitG).g 0x756).sub (below 3)) = true := by native_decide

theorem Exiting.sizes {c : Plan.Core} (h : Exiting c) : c.p.ram 0x754 < 2 ∧ c.p.ram 0x756 < 3 := by
  have s := Bool.and_eq_true_iff.1 exit_sizes
  exact ⟨UInt8.lt_iff_toNat_lt.2 (below_lt (VS.sub_sound s.1 (h.fits.glob _)) (by decide)),
    UInt8.lt_iff_toNat_lt.2 (below_lt (VS.sub_sound s.2 (h.fits.glob _)) (by decide))⟩

theorem exitG_size : exitG.size ≤ 0x800 := by native_decide

end Smb.Level.Room
