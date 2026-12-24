#!/usr/bin/env python3
"""Write lean/Smb/Bound/SweepOverMasks.lean and the check modules SweepOver<i>.lean and SweepTitle<i>.lean.

usage: make_over.py ROWS
ROWS: masks as `writeRows` prints them: 16 of the game over, its two ends (title, other player), the start of a new game,
and the title masks. Only a proposal: the generated files check it.
"""
import pathlib, sys
out = pathlib.Path(__file__).resolve().parents[2] / 'lean/Smb/Bound'
rows = pathlib.Path(sys.argv[1]).read_text().strip()
titles = rows.count('|') + 1 - 19
(out / 'SweepOverMasks.lean').write_text(f'''import Smb.Bound.SweepOverOrder
import Smb.Bound.SweepReloadMasks

/-!
# From the game over to the next level load: {titles + 19} proposed masks

A proposal only, written by tools/sweep/make_over.py. `SweepOver<i>` and `SweepTitle<i>` check the rows against each other.
-/
namespace Smb.Bound.Sweep.Over

def masks : List Node := readRows "{rows}"

/-- The screens of the game over, mode 3. -/
def screens : List Node := (masks.take 16).flatMap twoWays
/-- Mode 0, task 0: the next handler run clears the game. -/
def zeros : List Node := hushed ((masks.drop 16).headD default)
/-- The other player goes on: mode 1, task 0. -/
def turns : List Node := hushed ((masks.drop 17).headD default)
/-- Everything between the last life and the next level load, except the title. -/
def overs : List Node := screens ++ zeros ++ turns
/-- Start on the title: mode 1, task 0. -/
def news : List Node := (masks.drop 18).take 1
def titles : List Node := masks.drop 19

/-- The checks of a prefix and of the rest cover the whole list. -/
theorem join {{f : Node → Bool}} {{l : List Node}} {{n : Nat}} (h : (l.take n).all f = true) (h' : (l.drop n).all f = true) :
    l.all f = true := by
  rw [← List.take_append_drop n l, List.all_append, h, h']; rfl

end Smb.Bound.Sweep.Over
''')

def modules(name, count, size, all_, check):
    n = (count + size - 1) // size
    for i in range(n):
        src = f'({all_}.drop {i * size})' if i == n - 1 else f'(({all_}.drop {i * size}).take {size})'
        (out / f'{name}{i}.lean').write_text(f'''import Smb.Bound.SweepOverMasks

namespace Smb.Bound.Sweep.Over

theorem {all_}{i} : {src}.all ({check}) = true := by native_decide

end Smb.Bound.Sweep.Over
''')
    return n

a = modules('SweepOver', 32, 16, 'screens', 'overOk overs')
b = modules('SweepTitle', titles, (titles + 2) // 3, 'titles', 'clockOk titles news')
print(a, b)
