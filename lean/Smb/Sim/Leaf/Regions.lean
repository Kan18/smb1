import Smb.Sim.Leaf.StageForm

/-!
# Engine regions as segments (`Run.then` shape: `At stop`, RAM unchanged on `Mcell`, `Q` on the new RAM)

* `seg_blockObjs` (L12, `$AF1C` → `$AF29`, `BlockObjectsCore` for slots 1 and 0): `P` = `$26` = `$27` = 0 (**spike**: no
  block objects); `F` = `$08 $26 $27` (it stores the 0s back).
* `seg_starPal` (L18, `$AF3B` → `$AF67`, star music and the player palette): `P` = `$079F` = 0 (**spike**: no star; an `M`
  cell, so a `PlayEntry` fact); `F` = `$00 $03C4`.
-/
namespace Smb.Sim.Leaf
open Smb.Abs Smb.Sim

/-- Leaf `blockObjs`: the `jsr` at `$AF1C`, S = `$F9`, 2 stack bytes. -/
def spec_blockObjs : Spec where
  site := 0xAF1C
  s := 0xF9
  depth := 2
  pre := [(0x026, .set [0x00]), (0x027, .set [0x00])]
  text := "entry AF1C F9
nes
exit AF29
prot 0 7
prot 9 25
prot 28 1f5
prot 1fa 7ff
track 0 f
track 26 27
cell 26 0
cell 27 0
p 4 5 6 7 c d e f 14 15 16 17 1c 1d 1e 1f 24 25 26 27 2c 2d 2e 2f 34 35 36 37 3c 3d 3e 3f 44 45 46 47 4c 4d 4e 4f 54 55 56 57 5c 5d 5e 5f 64 65 66 67 6c 6d 6e 6f 74 75 76 77 7c 7d 7e 7f 84 85 86 87 8c 8d 8e 8f 94 95 96 97 9c 9d 9e 9f a4 a5 a6 a7 ac ad ae af b4 b5 b6 b7 bc bd be bf c4 c5 c6 c7 cc cd ce cf d4 d5 d6 d7 dc dd de df e4 e5 e6 e7 ec ed ee ef f4 f5 f6 f7 fc fd fe ff
"
  dom := [0xaf1c, 0xaf1e, 0xaf20, 0xaf23, 0xaf24, 0xaf26, 0xbe70, 0xbe72, 0xbed1, 0xbed3]
  stop := 0xAF29

theorem check_blockObjs : spec_blockObjs.check = true := by native_decide

theorem seg_blockObjs : SegOk (fun c => At spec_blockObjs.site spec_blockObjs.s c ∧ spec_blockObjs.R c.p.regs ∧ spec_blockObjs.P c.p.ram)
    spec_blockObjs.Dom spec_blockObjs.stop (fun c c' => At spec_blockObjs.stop spec_blockObjs.sOut c' ∧
      (∀ a, a < 0x800 → Mcell a = true → c'.p.ram a = c.p.ram a) ∧ spec_blockObjs.Q c.p.ram c'.p.ram) :=
  segM_of_check spec_blockObjs check_blockObjs (by native_decide)

/-- Leaf `starPal`: the `jsr` at `$AF3B`, S = `$F9`, 2 stack bytes. -/
def spec_starPal : Spec where
  site := 0xAF3B
  s := 0xF9
  depth := 2
  pre := [(0x79F, .set [0x00])]
  text := "entry AF3B F9
nes
exit AF67
prot 1 1f5
prot 1fa 3c3
prot 3c5 7ff
track 0 f
track 79f
cell 79f 0
p 4 5 6 7 c d e f 14 15 16 17 1c 1d 1e 1f 24 25 26 27 2c 2d 2e 2f 34 35 36 37 3c 3d 3e 3f 44 45 46 47 4c 4d 4e 4f 54 55 56 57 5c 5d 5e 5f 64 65 66 67 6c 6d 6e 6f 74 75 76 77 7c 7d 7e 7f 84 85 86 87 8c 8d 8e 8f 94 95 96 97 9c 9d 9e 9f a4 a5 a6 a7 ac ad ae af b4 b5 b6 b7 bc bd be bf c4 c5 c6 c7 cc cd ce cf d4 d5 d6 d7 dc dd de df e4 e5 e6 e7 ec ed ee ef f4 f5 f6 f7 fc fd fe ff
"
  dom := [0xaf3b, 0xaf3d, 0xaf3f, 0xaf41, 0xaf44, 0xaf52, 0xaf55, 0xaf57, 0xaf59, 0xaf5b, 0xaf5c, 0xaf5d, 0xaf5e, 0xaf61, 0xaf64, 0xb288, 0xb28a, 0xb28c, 0xb28f, 0xb291, 0xb293, 0xb296, 0xb29a, 0xb29d, 0xb29f, 0xb2a2]
  stop := 0xAF67

theorem check_starPal : spec_starPal.check = true := by native_decide

theorem seg_starPal : SegOk (fun c => At spec_starPal.site spec_starPal.s c ∧ spec_starPal.R c.p.regs ∧ spec_starPal.P c.p.ram)
    spec_starPal.Dom spec_starPal.stop (fun c c' => At spec_starPal.stop spec_starPal.sOut c' ∧
      (∀ a, a < 0x800 → Mcell a = true → c'.p.ram a = c.p.ram a) ∧ spec_starPal.Q c.p.ram c'.p.ram) :=
  segM_of_check spec_starPal check_starPal (by native_decide)

end Smb.Sim.Leaf
