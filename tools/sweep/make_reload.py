#!/usr/bin/env python3
"""Write lean/Smb/Bound/SweepReloadMasks.lean, SweepReload<i>.lean and SweepReloadAll.lean.

usage: make_reload.py ROWS RANKS
ROWS: masks as `writeRows` prints them. RANKS: one number for each, separated by commas. Both are only a proposal: the
generated files check it.
"""
import pathlib, sys
CHUNK = 140
out = pathlib.Path(__file__).resolve().parents[2] / 'lean/Smb/Bound'
rows, ranks = (pathlib.Path(p).read_text().strip() for p in sys.argv[1:3])
n = rows.count('|') + 1
assert n == ranks.count(',') + 1
parts = (n + CHUNK - 1) // CHUNK
s = f'''import Smb.Bound.SweepReloadOrder

/-!
# Loading the level again: {n} proposed masks and their ranks

A proposal only, written by tools/sweep/make_reload.py. `SweepReload0` to `SweepReload{parts - 1}` check the rows against each other.
-/
namespace Smb.Bound.Sweep.Reload

def masks : List Node := readRows "{rows}"

/-- A lower bound on the charges from each mask to the next normal control. -/
def ranks : List Nat := "{ranks}".splitOn "," |>.map fun s => (s.toNat?).getD 0

def rows : List Ranked := ranks.zip masks

'''
for i in range(parts):
    s += f'def rest{i} : List Ranked := ' + ('rows' if i == 0 else f'rest{i - 1}.drop {CHUNK}') + '\n'
s += '''
/-- The checks of a prefix and of the rest cover the whole list. -/
theorem join {f : Ranked → Bool} {l : List Ranked} {n : Nat} (h : (l.take n).all f = true) (h' : (l.drop n).all f = true) :
    l.all f = true := by
  rw [← List.take_append_drop n l, List.all_append, h, h']; rfl

end Smb.Bound.Sweep.Reload
'''
(out / 'SweepReloadMasks.lean').write_text(s)
for i in range(parts):
    src = f'rest{i}' if i == parts - 1 else f'(rest{i}.take {CHUNK})'
    (out / f'SweepReload{i}.lean').write_text(f'''import Smb.Bound.SweepReloadMasks

namespace Smb.Bound.Sweep.Reload

theorem checked{i} : {src}.all (rowOk rows) = true := by native_decide

end Smb.Bound.Sweep.Reload
''')
e = f'checked{parts - 1}'
for i in range(parts - 2, -1, -1):
    e = f'join checked{i} ' + (e if e.startswith('checked') else f'({e})')
(out / 'SweepReloadAll.lean').write_text(''.join(f'import Smb.Bound.SweepReload{i}\n' for i in range(parts)) + f'''
namespace Smb.Bound.Sweep.Reload

theorem valid : rows.all (rowOk rows) = true :=
  {e}

#print axioms valid

end Smb.Bound.Sweep.Reload
''')
