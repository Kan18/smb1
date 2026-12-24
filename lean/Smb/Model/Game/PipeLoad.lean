import Smb.Model.Game.Basic

/-! The task-0 to task-1 projection of the first down-pipe loader. The screen
parser starts with eleven remaining column sets. The projection deliberately
leaves other RAM free. Key cells are from old PipeTransCount and PipeRegionsLoad2. -/
namespace Smb.Model.Game.PipeLoad
open Smb.Model.Play

def keyCells : List UInt16 := [0x770, 0x772, 0x0E, 0x73C, 0x71E, 0x752, 0x74E]

def project (r : Ram) : List UInt8 := keyCells.map r

/-- Executable outcome on the loader projection, with charge in frames. -/
def taskZero (r : Ram) : Option (List UInt8 × Nat) :=
  if r 0x770 = 1 ∧ r 0x772 = 0 ∧ r 0x750 = 0xC2 ∧ r 0x752 = 1 then
    some ([1, 1, 0, 0, 11, 1, 2], cost r)
  else none

/-- Cells whose cleared value survives to the following handler. -/
def clearCells (a : UInt16) : Bool :=
  (0x08 ≤ a && a ≤ 0xDF) || (0x100 ≤ a && a ≤ 0x15F) ||
    (0x200 ≤ a && a ≤ 0x69F) || (0x6D0 ≤ a && a ≤ 0x70F) ||
    a == 0x712 || a == 0x714 || a == 0x716 || a == 0x71C || a == 0x71F || a == 0x723 ||
    a == 0x726 || a == 0x73C || a == 0x73D || a == 0x73F || a == 0x746 || a == 0x747


def assigned : List (UInt16 × UInt8) :=
  [(0x770,1), (0x772,1), (0x71E,11), (0x752,1), (0x74E,2)]

/-- Tracked carry bytes from both ends of task 0. The interval timer is
stepped by the NMI timer prefix and is outside this set. -/
def carried : List UInt16 :=
  [0x750,0x751,0x752,0x753,0x754,0x756,0x757,0x75A,0x75B,0x75C,0x75D,0x75F,0x760,
   0x7F8,0x7F9,0x7FA]

/-- Outside the proved writes the caller supplies the completion of the
next RAM. In particular a newly tracked cell may have a nonzero value. -/
def completeRam (source rest : Ram) (i : UInt16) : UInt8 :=
  if carried.contains i then source i else if clearCells i then 0 else (assigned.lookup i).getD (rest i)

def outcome (g : Game) (rest : Ram) : Option (Smb.Plan.Outcome Game) :=
  (taskZero (toRam g)).map fun (_,frames) => .next ⟨canon (completeRam (toRam g) rest), {}⟩ frames

end Smb.Model.Game.PipeLoad
