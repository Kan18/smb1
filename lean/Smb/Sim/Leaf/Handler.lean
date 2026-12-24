import Smb.Sim.Leaf.StageForm

/-!
# Handler plumbing leaves L3-L6, proved by box tables

Each leaf: its config, the table the
fixpoint computes from it, `checkM` and the contract facts checked by `native_decide` (`Spec.check`), and the
contract `LeafOk` by `leafOk_of_check`. L3-L5 have no entry condition. L6 (`SpriteShuffler`) takes and gives back
`$06E4` = 4 (Ok's `shuffle`: every rotation row starts with 4), which L10's table needs.
-/
namespace Smb.Sim.Leaf
open Smb.Abs Smb.Sim

/-- Leaf `joypads`: the `jsr` at `$80E7`, S = `$FC`, 3 stack bytes. -/
def spec_joypads : Spec where
  site := 0x80E7
  s := 0xFC
  depth := 3
  pre := []
  text := "entry 80E7 FC
nes
exit 80EA
prot 1 1f7
prot 1fd 6fb
prot 6fe 749
prot 74c 7ff
track 0 f
p 4 5 6 7 c d e f 14 15 16 17 1c 1d 1e 1f 24 25 26 27 2c 2d 2e 2f 34 35 36 37 3c 3d 3e 3f 44 45 46 47 4c 4d 4e 4f 54 55 56 57 5c 5d 5e 5f 64 65 66 67 6c 6d 6e 6f 74 75 76 77 7c 7d 7e 7f 84 85 86 87 8c 8d 8e 8f 94 95 96 97 9c 9d 9e 9f a4 a5 a6 a7 ac ad ae af b4 b5 b6 b7 bc bd be bf c4 c5 c6 c7 cc cd ce cf d4 d5 d6 d7 dc dd de df e4 e5 e6 e7 ec ed ee ef f4 f5 f6 f7 fc fd fe ff
"
  dom := [0x80e7, 0x8e5c, 0x8e5e, 0x8e61, 0x8e62, 0x8e63, 0x8e66, 0x8e69, 0x8e6a, 0x8e6c, 0x8e6d, 0x8e70, 0x8e72, 0x8e73, 0x8e75, 0x8e76, 0x8e77, 0x8e78, 0x8e79, 0x8e7b, 0x8e7e, 0x8e7f, 0x8e81, 0x8e84, 0x8e86, 0x8e87, 0x8e89, 0x8e8c, 0x8e8d, 0x8e8e, 0x8e91]

theorem check_joypads : spec_joypads.check = true := by native_decide

theorem leaf_joypads : LeafOk spec_joypads.site spec_joypads.s spec_joypads.depth spec_joypads.Dom spec_joypads.P spec_joypads.F spec_joypads.Q :=
  leafOk_of_check spec_joypads check_joypads rfl rfl rfl rfl rfl

/-- Leaf `topScore`: the `jsr` at `$80ED`, S = `$FC`, 2 stack bytes. -/
def spec_topScore : Spec where
  site := 0x80ED
  s := 0xFC
  depth := 2
  pre := []
  text := "entry 80ED FC
nes
exit 80F0
prot 0 1f8
prot 1fd 7d6
prot 7dd 7ff
track 0 f
p 4 5 6 7 c d e f 14 15 16 17 1c 1d 1e 1f 24 25 26 27 2c 2d 2e 2f 34 35 36 37 3c 3d 3e 3f 44 45 46 47 4c 4d 4e 4f 54 55 56 57 5c 5d 5e 5f 64 65 66 67 6c 6d 6e 6f 74 75 76 77 7c 7d 7e 7f 84 85 86 87 8c 8d 8e 8f 94 95 96 97 9c 9d 9e 9f a4 a5 a6 a7 ac ad ae af b4 b5 b6 b7 bc bd be bf c4 c5 c6 c7 cc cd ce cf d4 d5 d6 d7 dc dd de df e4 e5 e6 e7 ec ed ee ef f4 f5 f6 f7 fc fd fe ff
"
  dom := [0x80ed, 0x8f97, 0x8f99, 0x8f9c, 0x8f9e, 0x8fa0, 0x8fa1, 0x8fa4, 0x8fa7, 0x8fa8, 0x8fa9, 0x8fab, 0x8fad, 0x8fae, 0x8faf, 0x8fb2, 0x8fb5, 0x8fb6, 0x8fb7, 0x8fb9, 0x8fbb]

theorem check_topScore : spec_topScore.check = true := by native_decide

theorem leaf_topScore : LeafOk spec_topScore.site spec_topScore.s spec_topScore.depth spec_topScore.Dom spec_topScore.P spec_topScore.F spec_topScore.Q :=
  leafOk_of_check spec_topScore check_topScore rfl rfl rfl rfl rfl

/-- Leaf `spr0prep`: the `jsr` at `$814A`, S = `$FC`, 0 stack bytes. -/
def spec_spr0prep : Spec where
  site := 0x814A
  s := 0xFC
  depth := 0
  pre := []
  text := "entry 814A FC
nes
exit 814D
prot 0 1fa
prot 1fd 1ff
prot 300 7ff
track 0 f
p 4 5 6 7 c d e f 14 15 16 17 1c 1d 1e 1f 24 25 26 27 2c 2d 2e 2f 34 35 36 37 3c 3d 3e 3f 44 45 46 47 4c 4d 4e 4f 54 55 56 57 5c 5d 5e 5f 64 65 66 67 6c 6d 6e 6f 74 75 76 77 7c 7d 7e 7f 84 85 86 87 8c 8d 8e 8f 94 95 96 97 9c 9d 9e 9f a4 a5 a6 a7 ac ad ae af b4 b5 b6 b7 bc bd be bf c4 c5 c6 c7 cc cd ce cf d4 d5 d6 d7 dc dd de df e4 e5 e6 e7 ec ed ee ef f4 f5 f6 f7 fc fd fe ff
"
  dom := [0x814a, 0x8223, 0x8225, 0x8227, 0x822a, 0x822b, 0x822c, 0x822d, 0x822e, 0x8230]

theorem check_spr0prep : spec_spr0prep.check = true := by native_decide

theorem leaf_spr0prep : LeafOk spec_spr0prep.site spec_spr0prep.s spec_spr0prep.depth spec_spr0prep.Dom spec_spr0prep.P spec_spr0prep.F spec_spr0prep.Q :=
  leafOk_of_check spec_spr0prep check_spr0prep rfl rfl rfl rfl rfl

/-- Leaf `shuffler`: the `jsr` at `$814D`, S = `$FC`, 0 stack bytes. -/
def spec_shuffler : Spec where
  site := 0x814D
  s := 0xFC
  depth := 0
  pre := [(0x6E4, .set [0x04])]
  text := "entry 814D FC
nes
exit 8150
prot 1 1fa
prot 1fd 6df
prot 6fc 7ff
track 0 f
track 6e4
cell 6e4 4
p 4 5 6 7 c d e f 14 15 16 17 1c 1d 1e 1f 24 25 26 27 2c 2d 2e 2f 34 35 36 37 3c 3d 3e 3f 44 45 46 47 4c 4d 4e 4f 54 55 56 57 5c 5d 5e 5f 64 65 66 67 6c 6d 6e 6f 74 75 76 77 7c 7d 7e 7f 84 85 86 87 8c 8d 8e 8f 94 95 96 97 9c 9d 9e 9f a4 a5 a6 a7 ac ad ae af b4 b5 b6 b7 bc bd be bf c4 c5 c6 c7 cc cd ce cf d4 d5 d6 d7 dc dd de df e4 e5 e6 e7 ec ed ee ef f4 f5 f6 f7 fc fd fe ff
"
  dom := [0x814d, 0x81c6, 0x81c9, 0x81cb, 0x81cd, 0x81cf, 0x81d2, 0x81d4, 0x81d6, 0x81d9, 0x81da, 0x81dd, 0x81df, 0x81e0, 0x81e2, 0x81e5, 0x81e6, 0x81e8, 0x81eb, 0x81ec, 0x81ee, 0x81f0, 0x81f2, 0x81f5, 0x81f7, 0x81f9, 0x81fc, 0x81ff, 0x8200, 0x8202, 0x8205, 0x8206, 0x8208, 0x820b, 0x820c, 0x820d, 0x820e, 0x820f, 0x8211]

theorem check_shuffler : spec_shuffler.check = true := by native_decide

theorem leaf_shuffler : LeafOk spec_shuffler.site spec_shuffler.s spec_shuffler.depth spec_shuffler.Dom spec_shuffler.P spec_shuffler.F spec_shuffler.Q :=
  leafOk_of_check spec_shuffler check_shuffler rfl rfl rfl rfl rfl

end Smb.Sim.Leaf
