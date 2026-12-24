import Smb.Level.Surface.CastleWalk

/-!
# The first movement behind the pole (see `CastleWalk`)

With `$45` = 2 it depends on whether `$700` is below `$0B` (`ProcSkid`), so the start has one class more than `walkStart`. Behind it he is in `walkList`.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

def startClasses : List (UInt8 × List UInt8) :=
  [(0, (List.range 0x0B).map Nat.toUInt8), (0x0B, (List.range 0x11).map fun i => (0x0B + i).toUInt8), (0x1C, (List.range 5).map fun i => (0x1C + i).toUInt8),
    (0x21, (List.range 0x20).map fun i => (0x21 + i).toUInt8)]
def startList : List (Pacer × List UInt8) := ([1, 2] : List UInt8).flatMap fun md => ([0, 1] : List UInt8).flatMap fun rs => startClasses.flatMap fun a =>
  (List.range 16).map fun n => (⟨0, 0x6B, n, 0, 0, 2, md, a.1, rs⟩, a.2)
def startCase (s : Pacer × List UInt8) : Cells × Cells :=
  (setAll (s.1.cells s.2 ++ upright 0 ++ autoCells 5 1), s.1.moved.cells [s.1.moved.xa] ++ upright' 0)

theorem start_table : last.casesOk walkHints 0xB0E9 0xB14C 0xF5 walkRanges (startList.map startCase) = true := by native_decide
theorem start_closed : (let all := Std.HashSet.ofList walkList; startList.all fun s => s.1.next.all fun t => all.contains t) = true := by native_decide

end Smb.Level.Surface.Home
