import Smb.Level.Surface.LateStep
import Smb.Level.Play.EndingCuts

/-! # The loader in `late`: it fills only the sixth slot, with the flagpole's flag, or the first free one, with the star flag -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- As `loadHints`, with the pipes' rows, the sixth slot's kind followed, and its flag kept apart. -/
def lateLoad : String := nearLoaderHints ++ "track 16 1b\ntrack f 14\ntrack cf d4\nreads 92b0 f-14 1b e7 e8 6a0 71f 725 726 727 728 72a 72b 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340\nreads 92c8 f-14 1b e7 e8 6a0 71f 725 726 727 728 72a 72b 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340 341-362\nreads 9508 f-14 1b e7 e8 6a0-6ad 725 726 728 72a 72b 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340\nreads 9595 8 f-14 1b e7 e8 6a0-6ad 725 726 728 72a 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340\nsplitcr 14 8000 ffff\n"

/-- What the loader writes besides the slots: `loadWrites` without the places of the enemies. -/
def lateWrites : List (UInt16 × UInt16) := loadWrites.filter fun w => ![0x6E, 0x87, 0xB6].contains w.1
/-- What it may write of slot `k`. -/
def slotCellsOf (k : Slot) : List (UInt16 × UInt16) :=
  [0x0F, 0x16, 0x6E, 0x87, 0xB6, 0xCF].map fun a : UInt16 => (a + k.val.toUInt16, a + k.val.toUInt16)
/-- Not at the castle's page end: at most the sixth slot changes, and gets the flagpole's flag. -/
def poleEmpty : Case := ⟨sorted (none2 ++ offC 5 ++ [(0x72F, notIn [0x60])]),
  [none2 ++ offC 5, next6 ++ offC 5, none2 ++ itemK, next6 ++ itemK]⟩
def poleItem : Case := ⟨sorted (none2 ++ itemK ++ [(0x72F, notIn [0x60])]), [none2 ++ itemK, next6 ++ itemK]⟩
/-- At the castle, but not at the column of the star flag, or at it with no object to read in this visit. -/
def restCases : List Case := [⟨none2 ++ [(0x72F, .set [0x60]), (0x732, notIn [2])], [none2, next6]⟩,
  ⟨none2 ++ [(0x71F, notIn [0]), (0x72F, .set [0x60]), (0x732, .set [2])], [none2, next6]⟩]
def starNew (k : Slot) : Cells := [(idOf k, .set [0x31]), (onOf k, .set [1])]
/-- The star flag goes into the first free slot, the sixth if there is none. -/
def starFam (k : Slot) : Family := ⟨lateWrites ++ slotCellsOf k,
  [⟨sorted ((allSlots.filter (· < k)).map (fun j => (onOf j, .set [1])) ++ (if k.val = 5 then [] else [(onOf k, .set [0])]) ++ none2 ++
      [(0x71F, .set [0]), (0x72F, .set [0x60]), (0x732, .set [2])]), [none2 ++ starNew k, next6 ++ starNew k]⟩]⟩

set_option maxRecDepth 100000 in
theorem load_empty : late.familiesOk lateLoad .top 0xAF8F 0xAF92 0xF9 [⟨lateWrites ++ slotCellsOf 5, [poleEmpty]⟩] = true := by native_decide

#print axioms load_empty

end Smb.Level.Surface
