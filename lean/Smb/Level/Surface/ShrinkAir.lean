import Smb.Level.Play.Shrink
import Smb.Level.Surface.FairMove

/-!
# A hurt Mario while the picture shrinks: his height behind his routine

`$CE`, `$416`, `$9F`, `$433`, `$709`, `$70A` (`airOf`) and `$1D` are as before, or he stood and a jump starts: `$1D` = 1, the speeds and forces of a jump, and still the same height. What the collision does to them
afterwards is `Air` of `Play/ShrinkRead`.
-/
namespace Smb.Level.Play.Shrink
open Smb.Level Smb.Sim Smb.Level.Surface Smb.Level.Surface.Falling

theorem Routine.air {p s : Ram} (h : Routine p s) (st : p 0x1D = 0 ∨ p 0x1D = 1 ∨ p 0x1D = 2) :
    (s 0x1D = p 0x1D ∧ airOf s = airOf p) ∨ (p 0x1D = 0 ∧ s 0x1D = 1 ∧ airOf s = leap (airOf p).p (p 0x700)) := by
  have e : airOf s = airOf (sizeRam p) := airOf_congr fun i hi => h.agree i (by revert i; decide) (by revert i; decide)
  rw [e, h.agree 0x1D (by decide) (by decide)]
  exact air_sizes h.dry st

#print axioms Routine.air
end Smb.Level.Play.Shrink
