import Smb.Level.Room.PlungeArea

/-! # The second half of a frame while he falls into the bonus room -/
namespace Smb.Level.Room
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

theorem plunge_reset : plunge.casesOk frameHints 0xB786 0xB78B 0xF7 [(0x787, 0x787)] resetCases = true := by native_decide
theorem plunge_less : plunge.digitsOk callHints 0xB78B 0xB795 0xF7 = true := by native_decide
theorem plunge_clear (r : Ram) (m : plunge.Mem r) : Clear r :=
  (clear_iff (show clearTie plunge.rels[7]! = true by native_decide) r).1 (m.rel 7 (by native_decide))

def takePlunge : Joint plunge :=
  ((resetJoint plunge plunge_reset).seq (digitsJoint plunge plunge_less (by decide) true fun _ => plunge_clear) fun _ => trivial).rooted 0xF7

def plungeTailed : Follow := { held := tailed.held ++ plungeHeld }
def plungeTail : List (Station plunge) :=
  [(.opt, forkJoint plunge plunge_limits 0xB764 clockAlts fun r _ => clockAlts_cover r, plungeTailed), (.opt, takePlunge, plungeTailed),
    (.must, markJointAt plunge plunge_limits 0xAF38, plungeTailed)]

set_option maxRecDepth 100000 in
theorem plunge_tail_ok : plunge.tripOk calmTailHints none none plungeTailed (cuts2 plungeTail) lastPlunge [] = true := by native_decide

end Smb.Level.Room
