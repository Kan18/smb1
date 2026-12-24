import Smb.Level.Surface.LateKit
import Smb.Level.Play.EndingCuts

/-! # The first half of a frame in `late`: its cuts -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-! ## A power-up takes the sixth slot

`$14` and the loader's column `$72C` are in the area's relation 4, so the check starts from each of its rows. -/

def powerR : String := frameHints ++ "\ntrack 14\ntrack 1b\ntrack 72c\nforkrel bc49 4\n"
def powerNew : Cells := [(0x14, .set [1]), (0x1B, .set [0x2E])]
def latePower : List Family := [⟨powerWrites, late.rels[4]!.rows.map fun row => ⟨sorted row, [powerNew]⟩⟩]
theorem late_power : late.familiesOk powerR (.set [0, 1]) 0xBC49 0xBC66 0xF1 latePower = true := by native_decide
theorem late_rels : 4 < late.rels.size := by native_decide

def latePowerJ : Joint late :=
  (stretchJoint late late_power powerWrites [] [powerNew] (by native_decide) (by decide) (fun _ => True) fun r m _ _ => by
    obtain ⟨row, hr, h⟩ := (m.rel 4 late_rels).1
    exact ⟨_, List.mem_singleton.2 rfl, _, List.mem_map.2 ⟨row, hr, rfl⟩, fun d hd => h d (mem_sorted hd)⟩).atLevel 0xF5

/-! ## The first half of the frame -/

/-- What is said of the slots at the pause test: everything of the slots 0 to 4, and what the sixth holds. -/
def headKept : Follow := { held := ([0, 1, 2, 3, 4] : List Foe).flatMap wholeOf ++ [0x14, 0x1B], loose := roam.loose }
def lateHead : List (Station late) :=
  [(.must, pauseJoint late late_limits, headKept), (.gate, markJointAt late late_limits 0x8175, headKept),
    (.opt, scrollJoint late late_limits late_scroll, headKept), (.opt, latePowerJ, headKept), (.opt, sinkJoint late late_limits late_puts, headKept)]

#print axioms latePowerJ

end Smb.Level.Surface
