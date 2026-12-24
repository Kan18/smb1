import Smb.Sim.Leaf.PausedOkAudio

/-! Ordinary music before a first Start press. The square-two countdown split follows
the old RomSoundRouteSustain; its DEC maps zero to FF. The actual ROM runs before
the new pad values are read. -/
namespace Smb.Sim.Leaf.Ok
open Smb.Sim Smb.Sim.Leaf Smb.Model.Play Smb.Plan

private def countdown (high : Bool) : Abs.VS :=
  .set (((List.range 256).map Nat.toUInt8).filter fun v => v != 1 && (decide (128 ≤ v) == high))

def continuingMusic (high : Bool) : Spec where
  site := 0x80E4
  s := 0xFC
  depth := 6
  pre := [(0xFB, .set [0]), (0xFC, .set [0])]
  cases := [[(0xFD,.set [0]), (0xF3,.set [0]), (0xFA,.set [0]), (0x7C6,.set [0]),
             (0xF6,.set [0xF9,0xFA,0xFB,0xFC,0xFD,0xFE]), (0x7B4,countdown high)]]
  post := some [[]]
  text := "entry 80E4 FC\nnes\nexit 80E7\ntrack 1e0 1ff\ntrack f3 f6\ntrack fa ff\ntrack 7c6\ntrack 7b4\ncell fb 0\ncell fc 0\ncell fd 0\ncell f3 0\ncell fa 0\ncell 7c6 0\ncell f6 f9-fe\ncell 7b4 " ++
    (if high then "80-ff" else "0 2-7f") ++
    "\nprot f3 f6\nprot 7bf 7bf\nprot 7c1 7c1\nprot 7c5 7c5\nprot 7c7 7c7\nprot 7b1 7b1\n" ++
    "\n".intercalate ((spec_sound.text.splitOn "\n").filter (·.startsWith "p "))
  dom := spec_sound.dom

private theorem continuing_checks : [false,true].all (fun b => (continuingMusic b).check) = true := by native_decide

theorem continuing_checked (high : Bool) : (continuingMusic high).check = true := by
  exact List.all_eq_true.mp continuing_checks high (by cases high <;> simp)

end Smb.Sim.Leaf.Ok
