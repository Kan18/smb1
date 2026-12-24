import Smb.Level.Play.DueLate
import Smb.Level.Surface.DueArea

/-! # `dryNear`'s loader behind the end of the object list: a case for each column from 202 to 227 and each number of tasks left -/
namespace Smb.Level.Surface.Due
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

def hexOf (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
/-- The hints that start the check in the case `cs`. -/
def caseHints (cs : Cells) : String := nearLoaderHints ++ "\n" ++ String.join (cs.map fun d => match d.2 with
  | .set v => "cell " ++ hexOf d.1.toNat ++ " " ++ " ".intercalate (v.map fun u => hexOf u.toNat) ++ "\n"
  | .top => "")
def lateOk (c t : Nat) : Bool := (dryNear.late [afterCells c t]).routineOk (caseHints (afterCells c t)) 0xAF92 0xF9
end Smb.Level.Surface.Due
