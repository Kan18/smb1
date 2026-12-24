import Smb.Level.Surface.FairRun
import Smb.Level.Surface.LateOwn

/-!
# The coin cells and the sixth slot through the collision: the checks

`runOk` and `glideOk` of `FairLists` with more cells: `$30` to `$32`, the misc objects of the slots 6 to 8, stay or get 1 (a coin jumps out of a block); and `$23`, the sixth slot's state, stays unless a power-up comes out of
a block, which starts with `$23` = 1 (`freshJ`, `latePowerJ` with that). The checks are in `PurseRun` and `PurseGlide`.
-/
namespace Smb.Level.Surface.Purse
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Surface.Falling

/-- With `$23`, and the coin cells: each stays or gets 1. -/
def more (m : Follow) : Follow := { held := 0x23 :: m.held, loose := m.loose ++ coinCells.map fun a => (a, .set [1]) }

def freshNew : Cells := [(0x14, .set [1]), (0x1B, .set [0x2E]), (0x23, .set [1])]
def freshFam : List Family := [⟨powerWrites, late.rels[4]!.rows.map fun row => ⟨sorted row, [freshNew]⟩⟩]
theorem fresh_ok : late.familiesOk powerR (.set [0, 1]) 0xBC49 0xBC66 0xF1 freshFam = true := by native_decide
/-- A power-up comes out of a block. -/
def freshJ : Joint late :=
  (stretchJoint late fresh_ok powerWrites [] [freshNew] (by native_decide) (by decide) (fun _ => True) fun r m _ _ => by
    obtain ⟨row, hr, h⟩ := (m.rel 4 late_rels).1
    exact ⟨_, List.mem_singleton.2 rfl, _, List.mem_map.2 ⟨row, hr, rfl⟩, fun d hd => h d (mem_sorted hd)⟩).atLevel 0xF5

def hits : List (Station late) :=
  [(.opt, signJ, more flying), (.opt, ceilingJ, more flying), (.opt, (markJointAt late late_limits 0xBE33).atLevel 0xF5, more flying), (.opt, blockJ, more flying), (.opt, brickJ, more flying),
    (.opt, freshJ, more flying), (.opt, markJointAt late late_limits 0xDCF8, more flying), (.opt, landJ, more flying), (.opt, markJointAt late late_limits 0xDD60, more flying),
    (.opt, pushJ, more flying), (.opt, (markJointAt late late_limits 0xDE05).atLevel 0xF5, more flying), (.opt, poleJ, more gripping)]
/-- The coin routines store at `$2A,Y` (`$BB76`): the slot is known there, and the cells are followed. -/
def coinR : String := runR ++ "\ntrack 30 32\nsplity bb39 bb97\n"
def runC : Bool := late.tripOk coinR (some (0xB15D, [backBox])) none (more flying) (cuts2 hits) [behindBox] []
def glideC : Bool := late.tripOk fairR (some (0xAEF6, [endBox []])) none (more gliding) [] [{ backBox with cells := sorted ((0x0E, .set [3, 4, 8]) :: homeC ++ bodyC) }] []

end Smb.Level.Surface.Purse
