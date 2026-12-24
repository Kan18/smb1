import Smb.Bound.SweepTitle

/-!
# Cold Start check

The condition selecting the Start branch is applied to the possible
*return* mode, not to a recorded input, an assumed PC or a frame number.
All branches of every handler are checked before filtering its returns.
-/
namespace Smb.Bound.Sweep
open Smb.Abs

def budget : Nat := 45000

def resumes (m : Mark) : Node := entry m.node.g

def stage (m : Mark) (task screen clock : UInt8) : Bool :=
  let g := m.node.g
  eqByte g 0x770 1 && eqByte g 0x772 task && eqByte g 0x73C screen &&
  eqByte g 0x77F clock && eqByte g 0x75F 0 && eqByte g 0x75C 0 && eqByte g 0x776 0

def checks (s : Node) (p : Mark → Bool) : Bool :=
  passes titleScan budget s fun m => back m && p m

def afterScreen (m : Mark) : Bool := stage m 1 1 13

def afterArea (m : Mark) : Bool :=
  m.seen && stage m 1 0 14 && checks (resumes m) afterScreen

def afterStart (m : Mark) : Bool :=
  excludes m.node.g 0x770 1 ||
  (stage m 0 14 15 && checks (resumes m) afterArea)

def coldCheck := checks cold afterStart

theorem cold_checked : coldCheck = true := by native_decide

#print axioms cold_checked
end Smb.Bound.Sweep
