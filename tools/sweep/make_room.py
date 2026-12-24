#!/usr/bin/env python3
"""Write lean/Smb/Bound/SweepRoomMasks.lean, SweepRoom<v><w>.lean and SweepRoomAll.lean.

usage: make_room.py ROWS RANKS ARRIVAL
ROWS: masks as `writeRows` prints them. RANKS: one number for each, separated by commas. ARRIVAL: one mask, the start of play in
the room. All are only a proposal: the generated files check them.
"""
import pathlib, sys
SIZES = [(v, w) for v in range(2) for w in range(3)]
out = pathlib.Path(__file__).resolve().parents[2] / 'lean/Smb/Bound'
rows, ranks, fin = (pathlib.Path(p).read_text().strip() for p in sys.argv[1:4])
n = rows.count('|') + 1
assert n == ranks.count(',') + 1 and '|' not in fin
(out / 'SweepRoomMasks.lean').write_text(f'''import Smb.Bound.SweepRoomOrder

/-!
# The load of the bonus room: {n} proposed masks and their ranks

A proposal only, written by tools/sweep/make_room.py. `SweepRoom00` to `SweepRoom12` check the rows against each other, one file
for each size (`$754`) and status (`$756`).
-/
namespace Smb.Bound.Sweep.RoomLoad

def masks : List Node := readRows "{rows}"

/-- A lower bound on the charges from each mask to the first normal control in the room. -/
def ranks : List Nat := "{ranks}".splitOn "," |>.map fun s => (s.toNat?).getD 0

def base : List Ranked := ranks.zip masks

/-- The first normal control in the room, for any size and status. -/
def arrival : Node := (readRows "{fin}").headD default

end Smb.Bound.Sweep.RoomLoad
''')
for v, w in SIZES:
    (out / f'SweepRoom{v}{w}.lean').write_text(f'''import Smb.Bound.SweepRoomMasks

namespace Smb.Bound.Sweep.RoomLoad

theorem checked{v}{w} : roomOk arrival base 43 {v} {w} = true := by native_decide

end Smb.Bound.Sweep.RoomLoad
''')
(out / 'SweepRoomAll.lean').write_text(''.join(f'import Smb.Bound.SweepRoom{v}{w}\n' for v, w in SIZES) + f'''import Std.Tactic.BVDecide

namespace Smb.Bound.Sweep.RoomLoad

theorem valid {{v w : UInt8}} (hv : v < 2) (hw : w < 3) : roomOk arrival base 43 v w = true := by
  have a : v = 0 ∨ v = 1 := by revert hv; bv_decide
  have b : w = 0 ∨ w = 1 ∨ w = 2 := by revert hw; bv_decide
  rcases a with rfl | rfl <;> rcases b with rfl | rfl | rfl
{chr(10).join(f"  · exact checked{v}{w}" for v, w in SIZES)}

#print axioms valid

end Smb.Bound.Sweep.RoomLoad
''')
