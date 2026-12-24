#!/usr/bin/env python3
"""Write the masks and the check files of the title screen and its demo.

usage: make_title.py DIR [title]
DIR holds what tools/sweep/propose_title.lean writes: titles.txt, news.txt, start<k>.txt, and tape<k>-<w>.txt, the masks behind
window w of the demo of class k. With `title` the
files of the demo are left alone. All of it is only a proposal: the generated files check it.
"""
import pathlib, sys
src = pathlib.Path(sys.argv[1])
out = pathlib.Path(__file__).resolve().parents[2] / 'lean/Smb/Bound'
WINDOW, WINDOWS = 280, 4
read = lambda name: (src / name).read_text().strip()

titles = read('titles.txt')
n = titles.count('|') + 1
ROWS = 28  # rows of the load of the title, each used once; the rest are the menu
assert n == 40
tags = [min(i + 1, 27) for i in range(ROWS)] + [0] * (n - ROWS)
s = f'''import Smb.Bound.SweepTape

/-!
# The title and its menu: {n} proposed masks

A proposal only, written by tools/sweep/make_title.py. `SweepTitles0` to `SweepTitles3` check it. The tag of a mask is its place
in the load of the title, or 0 in the menu.
-/
namespace Smb.Bound.Sweep.Titles

def masks : List Node := readRows "{titles}"

def tags : List Nat := {tags}

def rows : List (Nat × Node) := tags.zip masks

/-- A new game has been chosen. -/
def news : List Node := readRows "{read('news.txt')}"

/-- The first frame of the demo is over. One list for each value of `$09` mod 4. -/
def starts : List (List Node) := [
''' + ',\n'.join(f'  readRows "{read(f"start{k}.txt")}"' for k in range(4)) + ''']

end Smb.Bound.Sweep.Titles
'''
(out / 'SweepTitlesMasks.lean').write_text(s)
for i in range(4):
    (out / f'SweepTitles{i}.lean').write_text(f'''import Smb.Bound.SweepTitlesOrder

namespace Smb.Bound.Sweep.Titles

theorem checked{i} : ((rows.drop {10 * i}).take 10).all titleOk = true := by native_decide

end Smb.Bound.Sweep.Titles
''')
if len(sys.argv) > 2 and sys.argv[2] == 'title': sys.exit()  # the demo later

s = '''import Smb.Bound.SweepTitlesMasks

/-!
# The demo of the title: proposed masks between the windows of its checks

A proposal only, written by tools/sweep/make_title.py. `cut<k><w>` are the masks behind window `w` in class `k`.
-/
namespace Smb.Bound.Sweep.Titles

'''
for k in range(4):
    for w in range(1, WINDOWS):
        s += f'def cut{k}{w} : List Node := readRows "{read(f"tape{k}-{w}.txt")}"\n'
(out / 'SweepTapeMasks.lean').write_text(s + '\nend Smb.Bound.Sweep.Titles\n')
for k in range(4):
    for w in range(WINDOWS):
        a = f'(starts.getD {k} [])' if w == 0 else f'cut{k}{w}'
        b = '[]' if w == WINDOWS - 1 else f'cut{k}{w + 1}'
        (out / f'SweepTape{k}{w}.lean').write_text(f'''import Smb.Bound.SweepTapeMasks

namespace Smb.Bound.Sweep.Titles

theorem tape{k}{w} : runTape {b} {WINDOW} emptyDb {a} = true := by native_decide

end Smb.Bound.Sweep.Titles
''')
imports = ''.join(f'import Smb.Bound.SweepTape{k}{w}\n' for k in range(4) for w in range(WINDOWS))
def chain(k):
    e = '.done'
    for w in reversed(range(WINDOWS)): e = f'runTape_sound ({e}) tape{k}{w}' if e != '.done' else f'runTape_sound .done tape{k}{w}'
    return e
(out / 'SweepTapeAll.lean').write_text(imports + '''import Smb.Bound.SweepTapeLeg

/-!
# The demo, from its first frame to its end
-/
namespace Smb.Bound.Sweep.Titles

theorem tapes : ∀ k, k < 4 → Tape (starts.getD k [])
''' + '\n'.join(f'  | {k}, _ => {chain(k)}' for k in range(4)) + '''
  | k + 4, h => absurd h (by omega)

end Smb.Bound.Sweep.Titles
''')
