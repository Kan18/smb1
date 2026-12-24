#!/usr/bin/env python3
"""Write lean/Smb/Bound/SweepHalfMasks.lean, SweepHalf<i>.lean and SweepHalfAll.lean.

usage: make_half.py ROWS RANKS ARRIVAL
ROWS: masks as `writeRows` prints them. RANKS: one number for each, separated by commas. ARRIVAL: one mask, the start of play at
the halfway page. All are only a proposal: the generated files check them.
"""
import pathlib, sys
CHUNK = 105
START = 154
out = pathlib.Path(__file__).resolve().parents[2] / 'lean/Smb/Bound'
rows, ranks, fin = (pathlib.Path(p).read_text().strip() for p in sys.argv[1:4])
n = rows.count('|') + 1
assert n == ranks.count(',') + 1 and '|' not in fin
parts = (n + CHUNK - 1) // CHUNK
s = f'''import Smb.Bound.SweepHalfOrder

/-!
# Loading 1-1 at the halfway page: {n} proposed masks and their ranks

A proposal only, written by tools/sweep/make_half.py. `SweepHalf0` to `SweepHalf{parts - 1}` check the rows against each other.
-/
namespace Smb.Bound.Sweep.HalfLoad

/-- The rows were found with `$762` = 0. No instruction of the load touches it, so they carry over. -/
def either (n : Node) : Node := ⟨n.reg, paint n.g otherHalf⟩

def masks : List Node := (readRows "{rows}").map either

/-- A lower bound on the charges from each mask to the next normal control. -/
def ranks : List Nat := "{ranks}".splitOn "," |>.map fun s => (s.toNat?).getD 0

def rows : List Ranked := ranks.zip masks

/-- The first normal control. -/
def arrival : Node := either ((readRows "{fin}").headD default)

'''
for i in range(parts):
    s += f'def rest{i} : List Ranked := ' + ('rows' if i == 0 else f'rest{i - 1}.drop {CHUNK}') + '\n'
s += '''
/-- The checks of a prefix and of the rest cover the whole list. -/
theorem join {f : Ranked → Bool} {l : List Ranked} {n : Nat} (h : (l.take n).all f = true) (h' : (l.drop n).all f = true) :
    l.all f = true := by
  rw [← List.take_append_drop n l, List.all_append, h, h']; rfl

end Smb.Bound.Sweep.HalfLoad
'''
(out / 'SweepHalfMasks.lean').write_text(s)
for i in range(parts):
    src = f'rest{i}' if i == parts - 1 else f'(rest{i}.take {CHUNK})'
    first = f'''
/-- The run that clears the level and starts the load. -/
theorem started : sweeps (paysHalf arrival rows {START}) halfOrd 60000 halved = true := by native_decide
''' if i == parts - 1 else ''
    (out / f'SweepHalf{i}.lean').write_text(f'''import Smb.Bound.SweepHalfMasks

namespace Smb.Bound.Sweep.HalfLoad

theorem checked{i} : {src}.all (halfRowOk arrival rows) = true := by native_decide
{first}
end Smb.Bound.Sweep.HalfLoad
''')
e = f'checked{parts - 1}'
for i in range(parts - 2, -1, -1):
    e = f'join checked{i} ' + (e if e.startswith('checked') else f'({e})')
(out / 'SweepHalfAll.lean').write_text(''.join(f'import Smb.Bound.SweepHalf{i}\n' for i in range(parts)) + f'''
namespace Smb.Bound.Sweep.HalfLoad

theorem valid : rows.all (halfRowOk arrival rows) = true :=
  {e}

#print axioms valid
#print axioms started

end Smb.Bound.Sweep.HalfLoad
''')
