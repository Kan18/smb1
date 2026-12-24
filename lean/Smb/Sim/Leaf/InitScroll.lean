import Smb.Sim.Leaf.Table

/-!
# `InitScroll` (`jsr $8EE6` at `$80AB`): two `sta $2005`, no RAM written (`F` = the stack area only), `P` = True.
-/
namespace Smb.Sim.Leaf
open Smb.Abs

/-- Leaf `initScroll`: the `jsr` at `$80AB`, S = `$FC`, 0 stack bytes. -/
def spec_initScroll : Spec where
  site := 0x80AB
  s := 0xFC
  depth := 0
  pre := []
  text := "entry 80AB FC
nes
exit 80AE
prot 0 1fa
prot 1fd 7ff
track 0 f
p 4 5 6 7 c d e f 14 15 16 17 1c 1d 1e 1f 24 25 26 27 2c 2d 2e 2f 34 35 36 37 3c 3d 3e 3f 44 45 46 47 4c 4d 4e 4f 54 55 56 57 5c 5d 5e 5f 64 65 66 67 6c 6d 6e 6f 74 75 76 77 7c 7d 7e 7f 84 85 86 87 8c 8d 8e 8f 94 95 96 97 9c 9d 9e 9f a4 a5 a6 a7 ac ad ae af b4 b5 b6 b7 bc bd be bf c4 c5 c6 c7 cc cd ce cf d4 d5 d6 d7 dc dd de df e4 e5 e6 e7 ec ed ee ef f4 f5 f6 f7 fc fd fe ff
"
  dom := [0x80ab, 0x8ee6, 0x8ee9, 0x8eec]

theorem check_initScroll : spec_initScroll.check = true := by native_decide

theorem leaf_initScroll : LeafOk spec_initScroll.site spec_initScroll.s spec_initScroll.depth spec_initScroll.Dom spec_initScroll.P spec_initScroll.F spec_initScroll.Q :=
  leafOk_of_check spec_initScroll check_initScroll rfl rfl rfl rfl rfl

end Smb.Sim.Leaf
