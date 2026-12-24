import Smb.Sim.Leaf.StageForm

/-!
# The player's bounding box (L9) as a segment

`seg_bbox`: from the `ldx #$00` at `$B155` (S = `$F7`) through `jsr BoundingBoxCore` (`$E29C`) to `$B15A`. A segment
rather than a `LeafOk` because the callee needs X = 0. In `Run.then` shape: at `$B15A` with S = `$F7`, RAM
unchanged on `Mcell`, `Q` (here `P` = True) on the new RAM. Writes only `$00-$02 $4AC-$4AF` and the stack area.
-/
namespace Smb.Sim.Leaf
open Smb.Abs Smb.Sim

/-- Leaf `bbox`: the `jsr` at `$B155`, S = `$F7`, 5 stack bytes. -/
def spec_bbox : Spec where
  site := 0xB155
  s := 0xF7
  depth := 5
  pre := []
  text := "entry B155 F7
nes
exit B15A
prot 3 1f0
prot 1f8 4ab
prot 4b0 7ff
track 0 f
p 4 5 6 7 c d e f 14 15 16 17 1c 1d 1e 1f 24 25 26 27 2c 2d 2e 2f 34 35 36 37 3c 3d 3e 3f 44 45 46 47 4c 4d 4e 4f 54 55 56 57 5c 5d 5e 5f 64 65 66 67 6c 6d 6e 6f 74 75 76 77 7c 7d 7e 7f 84 85 86 87 8c 8d 8e 8f 94 95 96 97 9c 9d 9e 9f a4 a5 a6 a7 ac ad ae af b4 b5 b6 b7 bc bd be bf c4 c5 c6 c7 cc cd ce cf d4 d5 d6 d7 dc dd de df e4 e5 e6 e7 ec ed ee ef f4 f5 f6 f7 fc fd fe ff
"
  dom := [0xb155, 0xb157, 0xe29c, 0xe29e, 0xe2a1, 0xe2a3, 0xe2a6, 0xe2a8, 0xe2a9, 0xe2aa, 0xe2ab, 0xe2ac, 0xe2ad, 0xe2b0, 0xe2b1, 0xe2b2, 0xe2b3, 0xe2b5, 0xe2b6, 0xe2b9, 0xe2bc, 0xe2be, 0xe2bf, 0xe2c2, 0xe2c5, 0xe2c6, 0xe2c7, 0xe2c9, 0xe2ca, 0xe2cd, 0xe2d0, 0xe2d2, 0xe2d3, 0xe2d6, 0xe2d9, 0xe2da, 0xe2db, 0xe2dd]
  stop := 0xB15A

theorem check_bbox : spec_bbox.check = true := by native_decide

theorem seg_bbox : SegOk (fun c => At spec_bbox.site spec_bbox.s c ∧ spec_bbox.R c.p.regs ∧ spec_bbox.P c.p.ram)
    spec_bbox.Dom spec_bbox.stop (fun c c' => At spec_bbox.stop spec_bbox.sOut c' ∧
      (∀ a, a < 0x800 → Mcell a = true → c'.p.ram a = c.p.ram a) ∧ spec_bbox.Q c.p.ram c'.p.ram) :=
  segM_of_check spec_bbox check_bbox (by native_decide)

end Smb.Sim.Leaf
