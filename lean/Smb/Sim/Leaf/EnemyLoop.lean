import Smb.Sim.Leaf.Table
import Smb.Sim.Detour
import Smb.Sim.Stage

/-!
# The whole enemy loop on six empty slots

From `$AF01` (S = `$F9`) to the first of `$AF10` (the loop's end), `$C1D5` (a record in the extended range: an
enemy load, or a row-`$E` record there; the named open case) or `$C242` (the area-pointer store in ParseRow0e; its
piece is separate). Entry: all six slots empty, `$110`–`$115` = 0 (pinned: `Fix.pruneStack` keeps them), the E1
cells, and one case: a `STREAM3` triple of 1-1 with its area cells, (`$71A`, `$71B`) = 0 in the bonus room; nothing
about `$750`/`$751`. `prot`: every `Mcell` cell (`$750`/`$751`/`$D4` included), plus `$1FA`–`$1FF`. At `$AF10`: the
entry cells again for one post alternative (the cursor in `STREAM3`), S = `$F9`, and every `prot` cell unchanged, so
(`loop_mcell`) the path that reaches `$AF10` is the identity on every `Mcell` cell.
-/
namespace Smb.Sim.Leaf
open Smb.Abs Smb.Sim Smb.Mach Smb.Plan Smb.Slice

def spec_enemyLoop : Spec where
  site := 0xAF01
  s := 0xF9
  depth := 8
  pre := [(0x00F, .set [0x00]), (0x010, .set [0x00]), (0x011, .set [0x00]), (0x012, .set [0x00]), (0x013, .set [0x00]), (0x014, .set [0x00]), (0x110, .set [0x00]), (0x111, .set [0x00]), (0x112, .set [0x00]), (0x113, .set [0x00]), (0x114, .set [0x00]), (0x115, .set [0x00]), (0x6CD, .set [0x00]), (0x745, .set [0x00]), (0x6CB, .set [0x00]), (0x76A, .set [0x00]), (0x398, .set [0x00]), (0x75F, .set [0x00]), (0x71F, .set [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08]), (0x744, .set [0x00, 0x04, 0x05, 0x06, 0x07]), (0x756, .set [0x00, 0x01, 0x02]), (0x00E, .set [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0A, 0x0B, 0x0C]), (0x01D, .set [0x00, 0x01, 0x02, 0x03])]
  text := "entry AF01 F9
nes
exit AF10
exit C1D5
exit C242
p 4 5 6 7 c d e f 14 15 16 17 1c 1d 1e 1f 24 25 26 27 2c 2d 2e 2f 34 35 36 37 3c 3d 3e 3f 44 45 46 47 4c 4d 4e 4f 54 55 56 57 5c 5d 5e 5f 64 65 66 67 6c 6d 6e 6f 74 75 76 77 7c 7d 7e 7f 84 85 86 87 8c 8d 8e 8f 94 95 96 97 9c 9d 9e 9f a4 a5 a6 a7 ac ad ae af b4 b5 b6 b7 bc bd be bf c4 c5 c6 c7 cc cd ce cf d4 d5 d6 d7 dc dd de df e4 e5 e6 e7 ec ed ee ef f4 f5 f6 f7 fc fd fe ff
prot 0 5
prot 9 6d
prot 74 86
prot 8d 1f6
prot 1fa 738
prot 73c 7ff
pin 110 115
track 110 115
track 0 f
track 10 1b
track e0 ef
track 398
track 6cd
track 745
track 76a
track 6cb
track 739 73b
track 744
track 756
track 747
track 1e
track 71a 71b
track 71d
track 6e 73
track 87 8c
track cf d4
splita 8e04 8e18
splity 8e04 8e18
splitcr 4 8e04 8e18
splitc 8
splitcr 739 c000 cfff
splitcr 739 af08 af08
splitc 73a
splitc 73b
splitc e9 ea
splity c120 c2a0
splitvr c175 c242
splity c144 c261
cell f 0
cell 10 0
cell 11 0
cell 12 0
cell 13 0
cell 14 0
cell 110 0
cell 111 0
cell 112 0
cell 113 0
cell 114 0
cell 115 0
cell 6cd 0
cell 745 0
cell 6cb 0
cell 76a 0
cell 398 0
cell 75f 0
cell 71f 0 1 2 3 4 5 6 7 8
cell 744 0 4 5 6 7
cell 756 0 1 2
cell e 0 1 2 3 4 5 6 7 8 9 a b c
cell 1d 0 1 2 3
maxboxes ffff
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=0 73b=0 73a=0
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=0 73b=1 73a=1
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=3 73b=0 73a=1
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=5 73b=0 73a=1
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=5 73b=1 73a=2
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=7 73b=0 73a=2
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=7 73b=1 73a=3
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=9 73b=0 73a=3
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=b 73b=0 73a=5
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=b 73b=1 73a=5
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=d 73b=0 73a=5
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=f 73b=0 73a=5
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=f 73b=1 73a=6
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=11 73b=0 73a=6
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=13 73b=0 73a=6
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=13 73b=1 73a=7
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=15 73b=0 73a=7
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=17 73b=0 73a=7
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=17 73b=1 73a=8
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=19 73b=0 73a=8
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=1b 73b=0 73a=b
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=1b 73b=1 73a=b
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=1d 73b=0 73a=b
case 74e=2 e9=33 ea=a1 e7=7b e8=ad 739=0 73b=0 73a=0 71a=0 71b=0
case 74e=2 e9=33 ea=a1 e7=7b e8=ad 739=0 73b=1 73a=1 71a=0 71b=0
case 74e=2 e9=33 ea=a1 e7=7b e8=ad 739=3 73b=0 73a=1 71a=0 71b=0
case 74e=2 e9=33 ea=a1 e7=7b e8=ad 739=6 73b=0 73a=1 71a=0 71b=0
case 74e=2 e9=33 ea=a1 e7=7b e8=ad 739=9 73b=0 73a=1 71a=0 71b=0
case 74e=2 e9=33 ea=a1 e7=7b e8=ad 739=b 73b=0 73a=3 71a=0 71b=0
case 74e=2 e9=33 ea=a1 e7=7b e8=ad 739=b 73b=1 73a=3 71a=0 71b=0
case 74e=2 e9=33 ea=a1 e7=7b e8=ad 739=e 73b=0 73a=3 71a=0 71b=0
case 74e=2 e9=33 ea=a1 e7=7b e8=ad 739=11 73b=0 73a=3 71a=0 71b=0
case 74e=2 e9=33 ea=a1 e7=7b e8=ad 739=13 73b=0 73a=5 71a=0 71b=0
case 74e=2 e9=33 ea=a1 e7=7b e8=ad 739=13 73b=1 73a=5 71a=0 71b=0
case 74e=2 e9=33 ea=a1 e7=7b e8=ad 739=16 73b=0 73a=5 71a=0 71b=0
case 74e=2 e9=33 ea=a1 e7=7b e8=ad 739=18 73b=0 73a=7 71a=0 71b=0
case 74e=2 e9=33 ea=a1 e7=7b e8=ad 739=18 73b=1 73a=7 71a=0 71b=0
case 74e=2 e9=33 ea=a1 e7=7b e8=ad 739=1b 73b=0 73a=7 71a=0 71b=0
case 74e=2 e9=33 ea=a1 e7=7b e8=ad 739=1e 73b=0 73a=7 71a=0 71b=0
case 74e=2 e9=33 ea=a1 e7=7b e8=ad 739=20 73b=0 73a=9 71a=0 71b=0
case 74e=2 e9=33 ea=a1 e7=7b e8=ad 739=20 73b=1 73a=9 71a=0 71b=0
case 74e=2 e9=33 ea=a1 e7=7b e8=ad 739=23 73b=0 73a=9 71a=0 71b=0
case 74e=2 e9=33 ea=a1 e7=7b e8=ad 739=26 73b=0 73a=9 71a=0 71b=0
case 74e=2 e9=33 ea=a1 e7=7b e8=ad 739=29 73b=0 73a=9 71a=0 71b=0
case 74e=2 e9=33 ea=a1 e7=7b e8=ad 739=2c 73b=0 73a=9 71a=0 71b=0
"
  dom := []
  cases := [[(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x00]), (0x73B, .set [0x00]), (0x73A, .set [0x00])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x00]), (0x73B, .set [0x01]), (0x73A, .set [0x01])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x03]), (0x73B, .set [0x00]), (0x73A, .set [0x01])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x05]), (0x73B, .set [0x00]), (0x73A, .set [0x01])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x05]), (0x73B, .set [0x01]), (0x73A, .set [0x02])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x07]), (0x73B, .set [0x00]), (0x73A, .set [0x02])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x07]), (0x73B, .set [0x01]), (0x73A, .set [0x03])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x09]), (0x73B, .set [0x00]), (0x73A, .set [0x03])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x0B]), (0x73B, .set [0x00]), (0x73A, .set [0x05])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x0B]), (0x73B, .set [0x01]), (0x73A, .set [0x05])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x0D]), (0x73B, .set [0x00]), (0x73A, .set [0x05])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x0F]), (0x73B, .set [0x00]), (0x73A, .set [0x05])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x0F]), (0x73B, .set [0x01]), (0x73A, .set [0x06])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x11]), (0x73B, .set [0x00]), (0x73A, .set [0x06])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x13]), (0x73B, .set [0x00]), (0x73A, .set [0x06])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x13]), (0x73B, .set [0x01]), (0x73A, .set [0x07])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x15]), (0x73B, .set [0x00]), (0x73A, .set [0x07])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x17]), (0x73B, .set [0x00]), (0x73A, .set [0x07])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x17]), (0x73B, .set [0x01]), (0x73A, .set [0x08])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x19]), (0x73B, .set [0x00]), (0x73A, .set [0x08])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x1B]), (0x73B, .set [0x00]), (0x73A, .set [0x0B])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x1B]), (0x73B, .set [0x01]), (0x73A, .set [0x0B])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x1D]), (0x73B, .set [0x00]), (0x73A, .set [0x0B])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x739, .set [0x00]), (0x73B, .set [0x00]), (0x73A, .set [0x00]), (0x71A, .set [0x00]), (0x71B, .set [0x00])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x739, .set [0x00]), (0x73B, .set [0x01]), (0x73A, .set [0x01]), (0x71A, .set [0x00]), (0x71B, .set [0x00])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x739, .set [0x03]), (0x73B, .set [0x00]), (0x73A, .set [0x01]), (0x71A, .set [0x00]), (0x71B, .set [0x00])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x739, .set [0x06]), (0x73B, .set [0x00]), (0x73A, .set [0x01]), (0x71A, .set [0x00]), (0x71B, .set [0x00])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x739, .set [0x09]), (0x73B, .set [0x00]), (0x73A, .set [0x01]), (0x71A, .set [0x00]), (0x71B, .set [0x00])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x739, .set [0x0B]), (0x73B, .set [0x00]), (0x73A, .set [0x03]), (0x71A, .set [0x00]), (0x71B, .set [0x00])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x739, .set [0x0B]), (0x73B, .set [0x01]), (0x73A, .set [0x03]), (0x71A, .set [0x00]), (0x71B, .set [0x00])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x739, .set [0x0E]), (0x73B, .set [0x00]), (0x73A, .set [0x03]), (0x71A, .set [0x00]), (0x71B, .set [0x00])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x739, .set [0x11]), (0x73B, .set [0x00]), (0x73A, .set [0x03]), (0x71A, .set [0x00]), (0x71B, .set [0x00])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x739, .set [0x13]), (0x73B, .set [0x00]), (0x73A, .set [0x05]), (0x71A, .set [0x00]), (0x71B, .set [0x00])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x739, .set [0x13]), (0x73B, .set [0x01]), (0x73A, .set [0x05]), (0x71A, .set [0x00]), (0x71B, .set [0x00])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x739, .set [0x16]), (0x73B, .set [0x00]), (0x73A, .set [0x05]), (0x71A, .set [0x00]), (0x71B, .set [0x00])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x739, .set [0x18]), (0x73B, .set [0x00]), (0x73A, .set [0x07]), (0x71A, .set [0x00]), (0x71B, .set [0x00])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x739, .set [0x18]), (0x73B, .set [0x01]), (0x73A, .set [0x07]), (0x71A, .set [0x00]), (0x71B, .set [0x00])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x739, .set [0x1B]), (0x73B, .set [0x00]), (0x73A, .set [0x07]), (0x71A, .set [0x00]), (0x71B, .set [0x00])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x739, .set [0x1E]), (0x73B, .set [0x00]), (0x73A, .set [0x07]), (0x71A, .set [0x00]), (0x71B, .set [0x00])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x739, .set [0x20]), (0x73B, .set [0x00]), (0x73A, .set [0x09]), (0x71A, .set [0x00]), (0x71B, .set [0x00])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x739, .set [0x20]), (0x73B, .set [0x01]), (0x73A, .set [0x09]), (0x71A, .set [0x00]), (0x71B, .set [0x00])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x739, .set [0x23]), (0x73B, .set [0x00]), (0x73A, .set [0x09]), (0x71A, .set [0x00]), (0x71B, .set [0x00])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x739, .set [0x26]), (0x73B, .set [0x00]), (0x73A, .set [0x09]), (0x71A, .set [0x00]), (0x71B, .set [0x00])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x739, .set [0x29]), (0x73B, .set [0x00]), (0x73A, .set [0x09]), (0x71A, .set [0x00]), (0x71B, .set [0x00])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x739, .set [0x2C]), (0x73B, .set [0x00]), (0x73A, .set [0x09]), (0x71A, .set [0x00]), (0x71B, .set [0x00])]]
  post := some [[(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x00]), (0x73A, .set [0x00]), (0x739, .set [0x00])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x01]), (0x73A, .set [0x01]), (0x739, .set [0x00])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x00]), (0x73A, .set [0x01]), (0x739, .set [0x03, 0x05])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x01]), (0x73A, .set [0x02]), (0x739, .set [0x05])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x00]), (0x73A, .set [0x02]), (0x739, .set [0x07])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x01]), (0x73A, .set [0x03]), (0x739, .set [0x07])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x00]), (0x73A, .set [0x03]), (0x739, .set [0x09])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x00]), (0x73A, .set [0x05]), (0x739, .set [0x0B, 0x0D, 0x0F])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x01]), (0x73A, .set [0x05]), (0x739, .set [0x0B])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x01]), (0x73A, .set [0x06]), (0x739, .set [0x0F])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x00]), (0x73A, .set [0x06]), (0x739, .set [0x11, 0x13])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x01]), (0x73A, .set [0x07]), (0x739, .set [0x13])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x00]), (0x73A, .set [0x07]), (0x739, .set [0x15, 0x17])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x01]), (0x73A, .set [0x08]), (0x739, .set [0x17])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x00]), (0x73A, .set [0x08]), (0x739, .set [0x19])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x00]), (0x73A, .set [0x0B]), (0x739, .set [0x1B, 0x1D])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x01]), (0x73A, .set [0x0B]), (0x739, .set [0x1B])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x73B, .set [0x00]), (0x73A, .set [0x00]), (0x71A, .set [0x00]), (0x71B, .set [0x00]), (0x739, .set [0x00])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x73B, .set [0x01]), (0x73A, .set [0x01]), (0x71A, .set [0x00]), (0x71B, .set [0x00]), (0x739, .set [0x00])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x73B, .set [0x00]), (0x73A, .set [0x01]), (0x71A, .set [0x00]), (0x71B, .set [0x00]), (0x739, .set [0x03, 0x06, 0x09])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x73B, .set [0x00]), (0x73A, .set [0x03]), (0x71A, .set [0x00]), (0x71B, .set [0x00]), (0x739, .set [0x0B, 0x0E, 0x11])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x73B, .set [0x01]), (0x73A, .set [0x03]), (0x71A, .set [0x00]), (0x71B, .set [0x00]), (0x739, .set [0x0B])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x73B, .set [0x00]), (0x73A, .set [0x05]), (0x71A, .set [0x00]), (0x71B, .set [0x00]), (0x739, .set [0x13, 0x16])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x73B, .set [0x01]), (0x73A, .set [0x05]), (0x71A, .set [0x00]), (0x71B, .set [0x00]), (0x739, .set [0x13])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x73B, .set [0x00]), (0x73A, .set [0x07]), (0x71A, .set [0x00]), (0x71B, .set [0x00]), (0x739, .set [0x18, 0x1B, 0x1E])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x73B, .set [0x01]), (0x73A, .set [0x07]), (0x71A, .set [0x00]), (0x71B, .set [0x00]), (0x739, .set [0x18])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x73B, .set [0x00]), (0x73A, .set [0x09]), (0x71A, .set [0x00]), (0x71B, .set [0x00]), (0x739, .set [0x20, 0x23, 0x26, 0x29, 0x2C])],
    [(0x74E, .set [0x02]), (0x0E9, .set [0x33]), (0x0EA, .set [0xA1]), (0x0E7, .set [0x7B]), (0x0E8, .set [0xAD]), (0x73B, .set [0x01]), (0x73A, .set [0x09]), (0x71A, .set [0x00]), (0x71B, .set [0x00]), (0x739, .set [0x20])]]
  stop := 0xAF10

/-- The exits, in the order `Config.parse` keeps them (each `exit` line is prepended): the area-pointer store, the load decision, the loop's end. -/
def exitsLoop : List UInt16 := [0xC242, 0xC1D5, 0xAF10]

/-- The six facts of the check, each decided on its own (a failure names its conjunct). -/
def clChk : Bool := checkM Smb.Slice.rom spec_enemyLoop.cfg.exitFn spec_enemyLoop.cfg.protFn G0 spec_enemyLoop.T
def clExits : Bool := spec_enemyLoop.cfg.exit == exitsLoop
def clEntry : Bool := spec_enemyLoop.alts.all (fun cs => entryIn G0 spec_enemyLoop.T (spec_enemyLoop.entry cs))
def clBoxes : Bool := allBoxes spec_enemyLoop.T segBoxOk
def clPost : Bool := (spec_enemyLoop.T.at 0xAF10).all spec_enemyLoop.exitOk
def clLt : Bool := spec_enemyLoop.qalts.all (fun cs => (spec_enemyLoop.pre ++ cs).all (fun c => decide (c.1 < 0x800)))

def checkLoop : Bool := clChk && clExits && clEntry && clBoxes && clPost && clLt

theorem clChk_ok : clChk = true := by native_decide
theorem clExits_ok : clExits = true := by native_decide
theorem clEntry_ok : clEntry = true := by native_decide
theorem clBoxes_ok : clBoxes = true := by native_decide
theorem clPost_ok : clPost = true := by native_decide
theorem clLt_ok : clLt = true := by native_decide

theorem checkLoop_ok : checkLoop = true := by
  simp only [checkLoop, clChk_ok, clExits_ok, clEntry_ok, clBoxes_ok, clPost_ok, clLt_ok, Bool.and_self]

/-- **The whole loop as a several-exit segment**: from `$AF01` with `P`, safe until the first visit to `$AF10` or
`$C1D5` or `$C242`, where the table invariant holds. -/
theorem seg_enemyLoop :
    SegE (fun c => At 0xAF01 0xF9 c ∧ spec_enemyLoop.R c.p.regs ∧ spec_enemyLoop.P c.p.ram)
      (fun a => !(spec_enemyLoop.T.at a).isEmpty) spec_enemyLoop.cfg.exitFn
      (TabAt spec_enemyLoop.T spec_enemyLoop.cfg.protFn) := by
  have hk := checkLoop_ok
  have hchk := clChk_ok
  have hent := clEntry_ok
  have hall := clBoxes_ok
  simp only [clChk, clEntry, clBoxes] at hchk hent hall
  intro δ _ t ⟨hat, hr, cs, hcs, hp⟩
  exact seg_of_boxes (e := spec_enemyLoop.entry cs)
    (Pre := fun c => At spec_enemyLoop.site spec_enemyLoop.s c ∧ spec_enemyLoop.R c.p.regs ∧
      ∀ d ∈ spec_enemyLoop.pre ++ cs, d.2.mem (c.p.ram d.1) = true)
    hchk (List.all_eq_true.mp hent cs hcs) hall
    (fun c ⟨ha, hr', hp'⟩ => ⟨ha.code, ha.nmiOff, entry_holds spec_enemyLoop ha hr' hp'⟩) δ t ⟨hat, hr, hp⟩

/-- **The post at `$AF10`**: S = `$F9`, one post alternative's cells, and every `prot` cell as at entry. -/
theorem loop_post {c c' : Plan.Core} (h : TabAt spec_enemyLoop.T spec_enemyLoop.cfg.protFn c c')
    (hpc : c'.p.regs.pc = 0xAF10) :
    c'.p.regs.s = 0xF9 ∧ spec_enemyLoop.Q c.p.ram c'.p.ram ∧
      ∀ a, spec_enemyLoop.cfg.protFn a = true → c'.p.ram a = c.p.ram a := by
  have hexits := clPost_ok
  have hpre := clLt_ok
  simp only [clPost, clLt] at hexits hpre
  obtain ⟨hcode, -, b, hb, hh⟩ := h
  rw [hpc] at hb
  have he := List.all_eq_true.mp hexits b hb
  simp only [Spec.exitOk, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.all_eq_true] at he
  obtain ⟨hsb, cs', hcs', hcells⟩ := he
  refine ⟨hh.sp.trans hsb, ⟨cs', hcs', fun d hd => ?_⟩, fun a ha => hh.frame a ha⟩
  have hlt := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hpre cs' hcs') d hd)
  exact cell_mem hcode hh hlt (hcells d hd)

/-- Every model cell is `prot` here (`$750`/`$751`/`$D4` included). -/
def clMcell : Bool :=
  (List.range 0x800).all (fun n => !Mcell (UInt16.ofNat n) || spec_enemyLoop.cfg.protFn (UInt16.ofNat n))

theorem clMcell_ok : clMcell = true := by native_decide

theorem mcell_prot {i : UInt16} (h : Mcell i = true) : spec_enemyLoop.cfg.protFn i = true := by
  have hl : i.toNat < 0x800 := Mcell_lt h
  have hc := List.all_eq_true.mp clMcell_ok i.toNat (List.mem_range.mpr hl)
  simpa [UInt16.ofNat_toNat, h] using hc

/-- **The loop's end is the identity on the model**: at `$AF10`, every `Mcell` cell as at `$AF01`. -/
theorem loop_mcell {c c' : Plan.Core} (h : TabAt spec_enemyLoop.T spec_enemyLoop.cfg.protFn c c')
    (hpc : c'.p.regs.pc = 0xAF10) : AgreeM c'.p.ram c.p.ram :=
  fun i hi => (loop_post h hpc).2.2 i (mcell_prot hi)

/-! ## E2e: the continuation from `$C242`, and the whole empty loop as one statement

`spec_enemyLoopB` (`leaf/el/enemyLoopB.cfg`) is entered at `$C242` (S = `$F7`, A = `$C2`, Y = 1). Its entry boxes
are the boxes the first table has there: by `cbLink`, each one is contained in the second table. It runs to the
first of `$AF10`, `$C1D5` or `$C23F`.
* `$C23F` has no box (`cbNo23F`), so there is no second store in the pass.
* `prot` is every `Mcell` cell except `$750`/`$751`.
* At `$AF10`: S = `$F9`, `$74E` = 1, and (`$750`, `$751`) = (`$C2`, `$00`).

`enemy_loop` composes the two tables (`segE_chain`). From `$AF01` with the first leaf's entry `P`, the run is safe
until the first of `$AF10` and `$C1D5`, and `LoopOut` holds there.

The generic lemmas `seg_of_inv` and `segE_chain` are written here; they could move to `Smb/Sim/Detour.lean`. -/

open Smb.Hardware

/-- `seg_of_boxes` with the entry given as the table invariant (any box) instead of one entry box. -/
theorem seg_of_inv {T : Table} {exitF prot : UInt16 → Bool} {Pre : Plan.Core → Prop}
    (hchk : checkM Slice.rom exitF prot G0 T = true) (hall : allBoxes T segBoxOk = true)
    (hpre : ∀ c, Pre c → Code Slice.rom c.p ∧ c.ctrl &&& 0x80 = 0 ∧ Inv prot G0 c.p.ram T c.p) :
    SegE Pre (fun a => !(T.at a).isEmpty) exitF (TabAt T prot) := by
  intro δ _ t hp k hk
  obtain ⟨hc0, hn0, hi0⟩ := hpre t.core hp
  have h0 : MInv Slice.rom prot G0 t.p.ram T t := ⟨hc0, hi0⟩
  have hrun := minv_run hchk rfl rfl t h0
  obtain ⟨hm, hc⟩ := hrun k hk
  have hnmi := nmi_off_run hn0 hc
  refine ⟨minv_bad hm, fun j hj => ?_, fun _ => ⟨hm.1, ?_, hm.2⟩⟩
  · obtain ⟨hmj, _⟩ := hrun j (fun i hi => hk i (Nat.lt_trans hi hj))
    obtain ⟨hcode, b, hb, hh⟩ := hmj
    have hok := allBoxes_at hall hb
    simp only [segBoxOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    refine ⟨⟨pc_of_box hh hok.1, ?_, not_rmw_of_box hcode hh hok.1, hnmi (j + 1) hj⟩, ?_⟩
    · show (Plan.Mach.run j t).p.regs.pc ≠ 0x90CC
      rw [hh.pc]; exact hok.2
    · show (!(T.at (Plan.Mach.run j t).p.regs.pc).isEmpty) = true
      cases e : T.at (Plan.Mach.run j t).p.regs.pc with
      | nil => rw [e] at hb; cases hb
      | cons _ _ => rfl
  · have := hnmi k (Nat.le_refl _)
    simp only [nmiOn, bne_eq_false_iff_eq] at this
    exact this

/-- **Two several-exit segments chained at the first one's exit `c`.** The chain stops at `E`, which both
segments' exit sets contain. The first one's other exits are in `E`. An exit of the second one outside `E` is never
reached (`hno`). -/
theorem segE_chain {P P₂ : Plan.Core → Prop} {D₁ D₂ E E₁ E₂ : UInt16 → Bool} {c : UInt16}
    {Q₁ Q₂ : Plan.Core → Plan.Core → Prop}
    (h₁ : SegE P D₁ E₁ Q₁) (h₂ : SegE P₂ D₂ E₂ Q₂)
    (hE₁ : ∀ a, E₁ a = true → E a = true ∨ a = c) (hs₁ : ∀ a, E a = true → E₁ a = true)
    (hs₂ : ∀ a, E a = true → E₂ a = true) (hc : E₁ c = true)
    (hlink : ∀ x y, P x → Q₁ x y → y.p.regs.pc = c → P₂ y)
    (hno : ∀ x y, P₂ x → Q₂ x y → E₂ y.p.regs.pc = true → E y.p.regs.pc = false → False) :
    SegE P (fun a => D₁ a || D₂ a) E
      (fun x z => Q₁ x z ∨ ∃ y, Q₁ x y ∧ y.p.regs.pc = c ∧ Q₂ y z) := by
  classical
  intro δ _ t hp k hk
  by_cases hhit : ∃ j, j ≤ k ∧ pcAt t j = c
  · obtain ⟨j₁, hj₁k, hj₁, hmin⟩ := Smb.Slice.first_hit k hhit
    have hE₁' : ∀ j, j < j₁ → E₁ (pcAt t j) = false := by
      intro j hj
      cases he : E₁ (pcAt t j) with
      | false => rfl
      | true =>
        rcases hE₁ _ he with h | h
        · rw [hk j (by omega)] at h; cases h
        · exact absurd h (hmin j hj)
    obtain ⟨-, g₁, q₁⟩ := h₁ δ t hp j₁ hE₁'
    have hq₁ := q₁ (by rw [hj₁]; exact hc)
    have hp₂ : P₂ (Mach.run j₁ t).core := hlink _ _ hp hq₁ hj₁
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj₁k
    have hE₂ : ∀ j, j < n → E₂ (pcAt (Mach.run j₁ t) j) = false := by
      intro j hj
      cases hne : E₂ (pcAt (Mach.run j₁ t) j) with
      | false => rfl
      | true =>
        exfalso
        have hex : ∃ i, i ≤ j ∧ E₂ (pcAt (Mach.run j₁ t) i) = true := ⟨j, Nat.le_refl _, hne⟩
        obtain ⟨m, hmj, hm, hmin2⟩ := Smb.Slice.first_hit j hex
        obtain ⟨-, -, q₂⟩ := h₂ δ (Mach.run j₁ t) hp₂ m (fun i hi => by simpa using hmin2 i hi)
        have hEm : E (pcAt (Mach.run j₁ t) m) = false := by rw [← pcAt_add]; exact hk _ (by omega)
        exact hno _ _ hp₂ (q₂ hm) hm hEm
    obtain ⟨b₂, g₂, q₂⟩ := h₂ δ (Mach.run j₁ t) hp₂ n hE₂
    refine ⟨by rw [Smb.Mach.mach_run_add]; exact b₂, fun j hj => ?_, fun hs => ?_⟩
    · rcases Nat.lt_or_ge j j₁ with hlt | hge
      · obtain ⟨g, dm⟩ := g₁ j hlt
        exact ⟨g, by simp [dm]⟩
      · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hge
        obtain ⟨g, dm⟩ := g₂ e (by omega)
        refine ⟨(good_add t j₁ e).2 g, ?_⟩
        rw [pcAt_add]; simp [dm]
    · rw [pcAt_add] at hs
      have hz := q₂ (hs₂ _ hs)
      rw [← Smb.Mach.mach_run_add] at hz
      exact Or.inr ⟨_, hq₁, hj₁, hz⟩
  · have hk₁ : ∀ j, j < k → E₁ (pcAt t j) = false := by
      intro j hj
      cases he : E₁ (pcAt t j) with
      | false => rfl
      | true =>
        rcases hE₁ _ he with h | h
        · rw [hk j hj] at h; cases h
        · exact absurd ⟨j, by omega, h⟩ hhit
    obtain ⟨b₁, g₁, q₁⟩ := h₁ δ t hp k hk₁
    exact ⟨b₁, fun j hj => ⟨(g₁ j hj).1, by simp [(g₁ j hj).2]⟩, fun hs => Or.inl (q₁ (hs₁ _ hs))⟩

def spec_enemyLoopB : Spec where
  site := 0xC242
  s := 0xF7
  depth := 8
  pre := [(0x00F, .set [0x00]), (0x010, .set [0x00]), (0x011, .set [0x00]), (0x012, .set [0x00]), (0x013, .set [0x00]), (0x014, .set [0x00]), (0x110, .set [0x00]), (0x111, .set [0x00]), (0x112, .set [0x00]), (0x113, .set [0x00]), (0x114, .set [0x00]), (0x115, .set [0x00]), (0x6CD, .set [0x00]), (0x745, .set [0x00]), (0x6CB, .set [0x00]), (0x76A, .set [0x00]), (0x398, .set [0x00]), (0x75F, .set [0x00]), (0x71F, .set [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08]), (0x744, .set [0x00, 0x04, 0x05, 0x06, 0x07]), (0x756, .set [0x00, 0x01, 0x02]), (0x00E, .set [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0A, 0x0B, 0x0C]), (0x01D, .set [0x00, 0x01, 0x02, 0x03])]
  text := "entry C242 F7
nes
exit AF10
exit C1D5
exit C23F
p 4 5 6 7 c d e f 14 15 16 17 1c 1d 1e 1f 24 25 26 27 2c 2d 2e 2f 34 35 36 37 3c 3d 3e 3f 44 45 46 47 4c 4d 4e 4f 54 55 56 57 5c 5d 5e 5f 64 65 66 67 6c 6d 6e 6f 74 75 76 77 7c 7d 7e 7f 84 85 86 87 8c 8d 8e 8f 94 95 96 97 9c 9d 9e 9f a4 a5 a6 a7 ac ad ae af b4 b5 b6 b7 bc bd be bf c4 c5 c6 c7 cc cd ce cf d4 d5 d6 d7 dc dd de df e4 e5 e6 e7 ec ed ee ef f4 f5 f6 f7 fc fd fe ff
a c2
y 1
prot 0 5
prot 9 6e
prot 73 87
prot 8c 1f6
prot 1fa 738
prot 73c 74f
prot 752 7ff
pin 110 115
track 110 115
track 750 751
track 1f8 1f9
track 110 115
track 0 f
track 10 1b
track e0 ef
track 398
track 6cd
track 745
track 76a
track 6cb
track 739 73b
track 744
track 756
track 747
track 1e
track 71a 71b
track 71d
track 6e 73
track 87 8c
track cf d4
splita 8e04 8e18
splity 8e04 8e18
splitcr 4 8e04 8e18
splitc 8
splitcr 739 c000 cfff
splitcr 739 af08 af08
splitc 73a
splitc 73b
splitc e9 ea
splity c120 c2a0
splitvr c175 c242
splity c144 c261
cell f 0
cell 10 0
cell 11 0
cell 12 0
cell 13 0
cell 14 0
cell 110 0
cell 111 0
cell 112 0
cell 113 0
cell 114 0
cell 115 0
cell 6cd 0
cell 745 0
cell 6cb 0
cell 76a 0
cell 398 0
cell 75f 0
cell 71f 0 1 2 3 4 5 6 7 8
cell 744 0 4 5 6 7
cell 756 0 1 2
cell e 0 1 2 3 4 5 6 7 8 9 a b c
cell 1d 0 1 2 3
maxboxes ffff
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=0 73b=1 73a=1 8=0 1f8=7 1f9=af
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=0 73b=1 73a=1 8=1 1f8=7 1f9=af
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=0 73b=1 73a=1 8=2 1f8=7 1f9=af
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=0 73b=1 73a=1 8=3 1f8=7 1f9=af
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=0 73b=1 73a=1 8=4 1f8=7 1f9=af
case 74e=1 e9=1 ea=9f e7=90 e8=a6 739=0 73b=1 73a=1 8=5 1f8=7 1f9=af
"
  dom := []
  cases := [[(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x00]), (0x73B, .set [0x01]), (0x73A, .set [0x01]), (0x008, .set [0x00]), (0x1F8, .set [0x07]), (0x1F9, .set [0xAF])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x00]), (0x73B, .set [0x01]), (0x73A, .set [0x01]), (0x008, .set [0x01]), (0x1F8, .set [0x07]), (0x1F9, .set [0xAF])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x00]), (0x73B, .set [0x01]), (0x73A, .set [0x01]), (0x008, .set [0x02]), (0x1F8, .set [0x07]), (0x1F9, .set [0xAF])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x00]), (0x73B, .set [0x01]), (0x73A, .set [0x01]), (0x008, .set [0x03]), (0x1F8, .set [0x07]), (0x1F9, .set [0xAF])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x00]), (0x73B, .set [0x01]), (0x73A, .set [0x01]), (0x008, .set [0x04]), (0x1F8, .set [0x07]), (0x1F9, .set [0xAF])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x739, .set [0x00]), (0x73B, .set [0x01]), (0x73A, .set [0x01]), (0x008, .set [0x05]), (0x1F8, .set [0x07]), (0x1F9, .set [0xAF])]]
  post := some [[(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x00]), (0x73A, .set [0x00]), (0x739, .set [0x00]), (0x750, .set [0xC2]), (0x751, .set [0x00])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x01]), (0x73A, .set [0x01]), (0x739, .set [0x00]), (0x750, .set [0xC2]), (0x751, .set [0x00])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x00]), (0x73A, .set [0x01]), (0x739, .set [0x03, 0x05]), (0x750, .set [0xC2]), (0x751, .set [0x00])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x01]), (0x73A, .set [0x02]), (0x739, .set [0x05]), (0x750, .set [0xC2]), (0x751, .set [0x00])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x00]), (0x73A, .set [0x02]), (0x739, .set [0x07]), (0x750, .set [0xC2]), (0x751, .set [0x00])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x01]), (0x73A, .set [0x03]), (0x739, .set [0x07]), (0x750, .set [0xC2]), (0x751, .set [0x00])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x00]), (0x73A, .set [0x03]), (0x739, .set [0x09]), (0x750, .set [0xC2]), (0x751, .set [0x00])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x00]), (0x73A, .set [0x05]), (0x739, .set [0x0B, 0x0D, 0x0F]), (0x750, .set [0xC2]), (0x751, .set [0x00])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x01]), (0x73A, .set [0x05]), (0x739, .set [0x0B]), (0x750, .set [0xC2]), (0x751, .set [0x00])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x01]), (0x73A, .set [0x06]), (0x739, .set [0x0F]), (0x750, .set [0xC2]), (0x751, .set [0x00])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x00]), (0x73A, .set [0x06]), (0x739, .set [0x11, 0x13]), (0x750, .set [0xC2]), (0x751, .set [0x00])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x01]), (0x73A, .set [0x07]), (0x739, .set [0x13]), (0x750, .set [0xC2]), (0x751, .set [0x00])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x00]), (0x73A, .set [0x07]), (0x739, .set [0x15, 0x17]), (0x750, .set [0xC2]), (0x751, .set [0x00])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x01]), (0x73A, .set [0x08]), (0x739, .set [0x17]), (0x750, .set [0xC2]), (0x751, .set [0x00])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x00]), (0x73A, .set [0x08]), (0x739, .set [0x19]), (0x750, .set [0xC2]), (0x751, .set [0x00])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x00]), (0x73A, .set [0x0B]), (0x739, .set [0x1B, 0x1D]), (0x750, .set [0xC2]), (0x751, .set [0x00])],
    [(0x74E, .set [0x01]), (0x0E9, .set [0x01]), (0x0EA, .set [0x9F]), (0x0E7, .set [0x90]), (0x0E8, .set [0xA6]), (0x73B, .set [0x01]), (0x73A, .set [0x0B]), (0x739, .set [0x1B]), (0x750, .set [0xC2]), (0x751, .set [0x00])]]
  stop := 0xAF10
  a := .set [0xC2]
  y := .set [0x01]
  sOut := 0xF9

/-- The second table's exits in parse order: the world-matched path (`$C23F`), the load decision, the loop's end. -/
def exitsLoopB : List UInt16 := [0xC23F, 0xC1D5, 0xAF10]

/-- The alternative has a cell `a` whose set holds only `v`. -/
def onlyVal (a : UInt16) (v : UInt8) (cs : List (UInt16 × VS)) : Bool :=
  cs.any (fun d => d.1 == a && (List.range 256).all (fun n => !d.2.mem n.toUInt8 || n.toUInt8 == v))

theorem onlyVal_sound {a : UInt16} {v : UInt8} {cs : List (UInt16 × VS)} {ram : UInt16 → UInt8}
    (h : onlyVal a v cs = true) (hm : ∀ d ∈ cs, d.2.mem (ram d.1) = true) : ram a = v := by
  simp only [onlyVal, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨d, hd, rfl, hall⟩ := h
  have e := hall (ram d.1).toNat (UInt8.toNat_lt _)
  have ex : (ram d.1).toNat.toUInt8 = ram d.1 := UInt8.ofNat_toNat
  rw [ex, hm d hd] at e
  simpa using e

def cbChk : Bool := checkM Smb.Slice.rom spec_enemyLoopB.cfg.exitFn spec_enemyLoopB.cfg.protFn G0 spec_enemyLoopB.T
def cbExits : Bool := spec_enemyLoopB.cfg.exit == exitsLoopB
def cbLink : Bool := (spec_enemyLoop.T.at 0xC242).all (entryIn G0 spec_enemyLoopB.T)
def cbBoxes : Bool := allBoxes spec_enemyLoopB.T segBoxOk
def cbPost : Bool := (spec_enemyLoopB.T.at 0xAF10).all spec_enemyLoopB.exitOk
def cbLt : Bool :=
  spec_enemyLoopB.qalts.all (fun cs => (spec_enemyLoopB.pre ++ cs).all (fun c => decide (c.1 < 0x800)))
def cbNo23F : Bool := (spec_enemyLoopB.T.at 0xC23F).isEmpty
def cbPair : Bool :=
  spec_enemyLoopB.qalts.all (fun cs => onlyVal 0x750 0xC2 cs && onlyVal 0x751 0x00 cs && onlyVal 0x74E 0x01 cs)
def cbMcell : Bool := (List.range 0x800).all (fun n => !Mcell (UInt16.ofNat n) || UInt16.ofNat n == 0x750 ||
  UInt16.ofNat n == 0x751 || spec_enemyLoopB.cfg.protFn (UInt16.ofNat n))

theorem cbChk_ok : cbChk = true := by native_decide
theorem cbExits_ok : cbExits = true := by native_decide
theorem cbLink_ok : cbLink = true := by native_decide
theorem cbBoxes_ok : cbBoxes = true := by native_decide
theorem cbPost_ok : cbPost = true := by native_decide
theorem cbLt_ok : cbLt = true := by native_decide
theorem cbNo23F_ok : cbNo23F = true := by native_decide
theorem cbPair_ok : cbPair = true := by native_decide
theorem cbMcell_ok : cbMcell = true := by native_decide

theorem mcellB_prot {i : UInt16} (h : Mcell i = true) (h0 : i ≠ 0x750) (h1 : i ≠ 0x751) :
    spec_enemyLoopB.cfg.protFn i = true := by
  have hl : i.toNat < 0x800 := Mcell_lt h
  have hc := List.all_eq_true.mp cbMcell_ok i.toNat (List.mem_range.mpr hl)
  simpa [UInt16.ofNat_toNat, h, h0, h1] using hc

/-- The second table as a several-exit segment, from its invariant at `$C242`. -/
theorem seg_enemyLoopB :
    SegE (fun c => Code Slice.rom c.p ∧ c.ctrl &&& 0x80 = 0 ∧
        Inv spec_enemyLoopB.cfg.protFn G0 c.p.ram spec_enemyLoopB.T c.p)
      (fun a => !(spec_enemyLoopB.T.at a).isEmpty) spec_enemyLoopB.cfg.exitFn
      (TabAt spec_enemyLoopB.T spec_enemyLoopB.cfg.protFn) := by
  have hchk := cbChk_ok
  have hall := cbBoxes_ok
  simp only [cbChk, cbBoxes] at hchk hall
  exact seg_of_inv hchk hall (fun _ h => h)

/-- The first table's state at its `$C242` exit enters the second table: a first-table box, rebased to the RAM
at `$C242`, is contained in a second-table box. -/
theorem link_C242 {c y : Plan.Core} (h : TabAt spec_enemyLoop.T spec_enemyLoop.cfg.protFn c y)
    (hpc : y.p.regs.pc = 0xC242) :
    Code Slice.rom y.p ∧ y.ctrl &&& 0x80 = 0 ∧
      Inv spec_enemyLoopB.cfg.protFn G0 y.p.ram spec_enemyLoopB.T y.p := by
  have hl := cbLink_ok
  simp only [cbLink] at hl
  obtain ⟨hcode, hn, b, hb, hh⟩ := h
  rw [hpc] at hb
  exact ⟨hcode, hn, inv_of_entry (List.all_eq_true.mp hl b hb)
    ⟨hh.pc, hh.sp, hh.a, hh.x, hh.y, hh.p, hh.i, hh.bad, hh.cells, hh.glob, fun _ _ => rfl⟩⟩

/-- The second table's post at `$AF10`. -/
theorem loopB_post {c c' : Plan.Core} (h : TabAt spec_enemyLoopB.T spec_enemyLoopB.cfg.protFn c c')
    (hpc : c'.p.regs.pc = 0xAF10) :
    c'.p.regs.s = 0xF9 ∧ spec_enemyLoopB.Q c.p.ram c'.p.ram ∧
      ∀ a, spec_enemyLoopB.cfg.protFn a = true → c'.p.ram a = c.p.ram a := by
  have hexits := cbPost_ok
  have hpre := cbLt_ok
  simp only [cbPost, cbLt] at hexits hpre
  obtain ⟨hcode, -, b, hb, hh⟩ := h
  rw [hpc] at hb
  have he := List.all_eq_true.mp hexits b hb
  simp only [Spec.exitOk, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.all_eq_true] at he
  obtain ⟨hsb, cs', hcs', hcells⟩ := he
  refine ⟨hh.sp.trans hsb, ⟨cs', hcs', fun d hd => ?_⟩, fun a ha => hh.frame a ha⟩
  have hlt := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hpre cs' hcs') d hd)
  exact cell_mem hcode hh hlt (hcells d hd)

/-- The pair the store at `$C242` writes for the area: the cursor-0 record's (b1, b2 & `$1F`). This is
(`$C2`, `$00`) on the surface (`$74E` = 1) and (`$A5`, `$0A`) in the bonus room. The bonus case is reached only past
`$C1D5`. -/
def pairOf (r : UInt16 → UInt8) : UInt8 × UInt8 := if r 0x74E = 1 then (0xC2, 0x00) else (0xA5, 0x0A)

/-- `r` with (`$750`, `$751`) set to `p`. -/
def withPair (r : UInt16 → UInt8) (p : UInt8 × UInt8) : UInt16 → UInt8 :=
  fun a => if a = 0x750 then p.1 else if a = 0x751 then p.2 else r a

/-- The whole empty loop's exits. -/
def ExitsL (a : UInt16) : Bool := a == 0xAF10 || a == 0xC1D5

/-- **The raw post**: the first table's invariant from the entry, or the first table's to a `$C242` state and then
the second table's. It carries `At`'s facts (code, NMIs off, and from the box `Holds`: PC, S, the I flag, `bad`) and
both frames. -/
def LoopRaw (c c' : Plan.Core) : Prop :=
  TabAt spec_enemyLoop.T spec_enemyLoop.cfg.protFn c c' ∨
    ∃ y, TabAt spec_enemyLoop.T spec_enemyLoop.cfg.protFn c y ∧ y.p.regs.pc = 0xC242 ∧
      TabAt spec_enemyLoopB.T spec_enemyLoopB.cfg.protFn y c'

/-- **The loop's write footprint** (E5): the cells below `$800` that either table leaves out of `prot`. Measured in
C as every cell a write to which raised a prot alarm, iterated until none was left; the box counts did not move. -/
def loopFoot : List UInt16 := [0x006, 0x007, 0x008, 0x06E, 0x06F, 0x070, 0x071, 0x072, 0x073, 0x087, 0x088, 0x089, 0x08A, 0x08B, 0x08C, 0x1F7, 0x1F8, 0x1F9, 0x739, 0x73A, 0x73B, 0x750, 0x751]

/-- Every cell below `$800` outside `loopFoot` is `prot` in both tables. -/
def clFoot : Bool := (List.range 0x800).all fun n =>
  loopFoot.contains (UInt16.ofNat n) ||
    (spec_enemyLoop.cfg.protFn (UInt16.ofNat n) && spec_enemyLoopB.cfg.protFn (UInt16.ofNat n))

theorem clFoot_ok : clFoot = true := by native_decide

theorem foot_prot {a : UInt16} (ha : a < 0x800) (hf : loopFoot.contains a = false) :
    spec_enemyLoop.cfg.protFn a = true ∧ spec_enemyLoopB.cfg.protFn a = true := by
  have hl : a.toNat < 0x800 := ha
  have hc := List.all_eq_true.mp clFoot_ok a.toNat (List.mem_range.mpr hl)
  simp only [UInt16.ofNat_toNat, hf, Bool.false_or, Bool.and_eq_true] at hc
  exact hc

/-- **The loop's frame**: at any exit of the empty loop (`$AF10` or `$C1D5`, either path), every cell below `$800`
outside `loopFoot` is as at entry. -/
theorem loop_frame {c c' : Plan.Core} (h : LoopRaw c c') {a : UInt16} (ha : a < 0x800)
    (hf : loopFoot.contains a = false) : c'.p.ram a = c.p.ram a := by
  obtain ⟨h1, h2⟩ := foot_prot ha hf
  rcases h with ⟨-, -, b, -, hh⟩ | ⟨y, ⟨-, -, b, -, hh⟩, -, ⟨-, -, b', -, hh'⟩⟩
  · exact hh.frame a h1
  · exact (hh'.frame a h2).trans (hh.frame a h1)

/-- **What the empty loop gives at its exits.**
* At `$AF10`: S = `$F9`. The RAM agrees on `Mcell` either with the entry RAM or with the entry RAM with the pair
  set to the area's cursor-0 pair. One of the two tables' post alternatives holds.
* At `$C1D5`: the first table's invariant, or the second's after a store at `$C242`. -/
def LoopOut (c c' : Plan.Core) : Prop :=
  (c'.p.regs.pc = 0xAF10 → c'.p.regs.s = 0xF9 ∧
      (AgreeM c'.p.ram c.p.ram ∨ AgreeM c'.p.ram (withPair c.p.ram (pairOf c.p.ram))) ∧
      (spec_enemyLoop.Q c.p.ram c'.p.ram ∨ spec_enemyLoopB.Q c.p.ram c'.p.ram)) ∧
  (c'.p.regs.pc = 0xC1D5 → TabAt spec_enemyLoop.T spec_enemyLoop.cfg.protFn c c' ∨
      ∃ y, TabAt spec_enemyLoop.T spec_enemyLoop.cfg.protFn c y ∧ y.p.regs.pc = 0xC242 ∧
        TabAt spec_enemyLoopB.T spec_enemyLoopB.cfg.protFn y c')

theorem loopOut_of {x z : Plan.Core}
    (h : TabAt spec_enemyLoop.T spec_enemyLoop.cfg.protFn x z ∨
      ∃ y, TabAt spec_enemyLoop.T spec_enemyLoop.cfg.protFn x y ∧ y.p.regs.pc = 0xC242 ∧
        TabAt spec_enemyLoopB.T spec_enemyLoopB.cfg.protFn y z) : LoopOut x z := by
  refine ⟨fun hpc => ?_, fun _ => h⟩
  rcases h with h1 | ⟨y, h1, _, h2⟩
  · obtain ⟨hs, hq, hfr⟩ := loop_post h1 hpc
    exact ⟨hs, Or.inl (fun i hi => hfr i (mcell_prot hi)), Or.inl hq⟩
  · obtain ⟨hs, hq, hfr⟩ := loopB_post h2 hpc
    have hfr1 : ∀ a, spec_enemyLoop.cfg.protFn a = true → y.p.ram a = x.p.ram a := by
      obtain ⟨-, -, b, -, hh⟩ := h1
      exact hh.frame
    obtain ⟨cs, hcs, hcells⟩ := hq
    have hp := List.all_eq_true.mp cbPair_ok cs hcs
    simp only [Bool.and_eq_true] at hp
    have hm : ∀ d ∈ cs, d.2.mem (z.p.ram d.1) = true := fun d hd => hcells d (List.mem_append_right _ hd)
    have h750 := onlyVal_sound hp.1.1 hm
    have h751 := onlyVal_sound hp.1.2 hm
    have h74e := onlyVal_sound hp.2 hm
    have hrest : ∀ i, Mcell i = true → i ≠ 0x750 → i ≠ 0x751 → z.p.ram i = x.p.ram i := fun i hi h0 h1' =>
      (hfr i (mcellB_prot hi h0 h1')).trans (hfr1 i (mcell_prot hi))
    have h74 : x.p.ram 0x74E = 1 := by
      rw [← hrest 0x74E (by decide) (by decide) (by decide)]; exact h74e
    refine ⟨hs, Or.inr (fun i hi => ?_), Or.inr ⟨cs, hcs, hcells⟩⟩
    simp only [withPair, pairOf, h74, ite_true]
    by_cases e0 : i = 0x750
    · subst e0; simp [h750]
    · by_cases e1 : i = 0x751
      · subst e1; simp [h751]
      · simp only [e0, e1, ite_false]; exact hrest i hi e0 e1

/-- **The whole empty enemy loop.** From `$AF01` (S = `$F9`, the first leaf's entry `P`, all six slots empty),
the run is safe until its first visit to `$AF10` or `$C1D5`, in the two tables' domains, and `LoopOut` holds
there, together with `LoopRaw` (both tables' `TabAt`: `At`'s facts and the frames; `loop_frame`). -/
theorem enemy_loop :
    SegE (fun c => At 0xAF01 0xF9 c ∧ spec_enemyLoop.R c.p.regs ∧ spec_enemyLoop.P c.p.ram)
      (fun a => !(spec_enemyLoop.T.at a).isEmpty || !(spec_enemyLoopB.T.at a).isEmpty) ExitsL
      (fun c c' => LoopRaw c c' ∧ LoopOut c c') := by
  have hx1 := clExits_ok
  have hx2 := cbExits_ok
  simp only [clExits, cbExits, beq_iff_eq] at hx1 hx2
  have hE1 : ∀ a, spec_enemyLoop.cfg.exitFn a = true ↔ (a = 0xC242 ∨ a = 0xC1D5 ∨ a = 0xAF10) := by
    intro a; simp [Config.C.exitFn, hx1, exitsLoop]
  have hE2 : ∀ a, spec_enemyLoopB.cfg.exitFn a = true ↔ (a = 0xC23F ∨ a = 0xC1D5 ∨ a = 0xAF10) := by
    intro a; simp [Config.C.exitFn, hx2, exitsLoopB]
  have hEL : ∀ a, ExitsL a = true ↔ (a = 0xAF10 ∨ a = 0xC1D5) := by
    intro a; simp [ExitsL]
  have hch := segE_chain (E := ExitsL) (c := 0xC242) seg_enemyLoop seg_enemyLoopB
    (fun a h => by
      rcases (hE1 a).1 h with h | h | h
      · exact Or.inr h
      · exact Or.inl ((hEL a).2 (Or.inr h))
      · exact Or.inl ((hEL a).2 (Or.inl h)))
    (fun a h => by
      rcases (hEL a).1 h with h | h
      · exact (hE1 a).2 (Or.inr (Or.inr h))
      · exact (hE1 a).2 (Or.inr (Or.inl h)))
    (fun a h => by
      rcases (hEL a).1 h with h | h
      · exact (hE2 a).2 (Or.inr (Or.inr h))
      · exact (hE2 a).2 (Or.inr (Or.inl h)))
    ((hE1 _).2 (Or.inl rfl))
    (fun _ _ _ hq hpc => link_C242 hq hpc)
    (fun x y _ hq h2 hE => by
      rcases (hE2 _).1 h2 with h | h | h
      · obtain ⟨-, -, b, hb, -⟩ := hq
        have he := cbNo23F_ok
        simp only [cbNo23F, List.isEmpty_iff] at he
        rw [h, he] at hb
        cases hb
      · rw [h] at hE; revert hE; decide
      · rw [h] at hE; revert hE; decide)
  intro δ _ t hp k hk
  obtain ⟨b, g, q⟩ := hch δ t hp k hk
  exact ⟨b, g, fun he => ⟨q he, loopOut_of (q he)⟩⟩

end Smb.Sim.Leaf
