import Smb.Level.Surface.PerchCells

/-!
# The floor under a hurt Mario, with column 191 not drawn yet

`Falling.Soled` has a fourth case: all of row 11 but column 191, and he is left of pixel `$C0` of an odd page. `sinks` and `lands` with it.
-/
namespace Smb.Level.Surface.Perched
open Smb Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Falling (soles soles31 brows)

def floor31 : Cells := soles31.map (fun a => (a, .set [0x54])) ++ at_ oddV fun u => 0x74 ≤ u && u < 0xC0
/-- All the ways in which the floor is known. -/
def floorD (k : Fin 7) : Cells := if h : k.val < 6 then floorC ⟨k.val, h⟩ else floor31
def sinkD (k : Fin 7) : Cells := floorD k ++ browC ++ airC sunkY downV [0, 1, 2] ++ onC
def landD (k : Fin 7) : Cells := floorD k ++ airC sunkY downV [0, 1, 2] ++ feetC ++ onC

theorem sinks31 : pieceOk (allHs (soles ++ brows)) headM 0xB15A 0xDCF6 0xF7 0xF5 (floor31 ++ browC ++ airC sunkY downV [0, 1, 2] ++ onC) sinkOut = true := by native_decide
theorem lands31 : pieceOk (allHs soles) landM 0xDCF6 0xDD5E 0xF5 0xF5 (floor31 ++ airC sunkY downV [0, 1, 2] ++ feetC ++ onC) landOut = true := by native_decide

theorem sinksD (k : Fin 7) : pieceOk (allHs (soles ++ brows)) headM 0xB15A 0xDCF6 0xF7 0xF5 (sinkD k) sinkOut = true := by
  unfold sinkD floorD; split
  · exact sinks _
  · exact sinks31
theorem landsD (k : Fin 7) : pieceOk (allHs soles) landM 0xDCF6 0xDD5E 0xF5 0xF5 (landD k) landOut = true := by
  unfold landD floorD; split
  · exact lands _
  · exact lands31

end Smb.Level.Surface.Perched
