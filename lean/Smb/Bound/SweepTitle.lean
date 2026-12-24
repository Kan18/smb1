import Smb.Exec.Game.SweepScan
import Smb.Boot.Start
import Smb.Hardware.Reg

/-! # Cartridge-specific checks and the reusable mask at handler entry -/
namespace Smb.Bound.Sweep
open Smb.Abs

def cart : Cart := romOf Smb.prg

def entry (g : Global) : Node :=
  ⟨{ pc := 0x8082, s := 0xFC, a := .top, x := .top, y := .top, p := regP, cells := [] },g⟩

def coldRam (a : UInt16) : VS :=
  if Boot.freeCells.contains a then .top else .set [Boot.entryRam a]

def cold : Node :=
  entry ((List.range 0x800).map fun n => coldRam n.toUInt16).toArray

def gate : Node → Bool := allows cart

def joyRows : Index cart := joyIndex cart

def titleScan : Scan := ⟨cart,tail,gate,keep,coarsen,searchIndex joyRows,pins⟩

end Smb.Bound.Sweep
