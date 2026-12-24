#!/usr/bin/env python3
"""Package the menu windows from charge 478 to 530.

Reads m-<cut>.txt from the proposal directory (written by propose_menu530.lean) and writes
SweepLateHint<cut>.lean and SweepLate<cut>.lean. The masks are untrusted: Lean checks each
window. Existing files are never overwritten with different contents.
"""
import argparse
from pathlib import Path
from make_batches import save
from make_zone import rows

DEMO = [491, 503]                                   # advancesDemo
STREAM = [511, 516, 519, 522, 525, 528, 530]        # advancesStream: title copies from 503 on

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('inputs', type=Path)
    p.add_argument('--out', type=Path, default=Path(__file__).resolve().parents[2] / 'lean/Smb/Bound')
    a = p.parse_args()
    def write(name, imports, body):
        text = ''.join(f'import Smb.Bound.Sweep{i}\n' for i in imports)
        save(a.out / f'Sweep{name}.lean',
             text + '\nnamespace Smb.Bound.Sweep.Late\n\n' + body + '\nend Smb.Bound.Sweep.Late\n', False)
    start, prev = 478, 'MenuHint478'
    for cut in DEMO + STREAM:
        ready, later = rows(a.inputs / f'm-{cut}.txt')
        hint = f'LateHint{cut}'
        write(hint, ['Checkpoint'], f'def front{cut} : Layer := checkpoint\n  "{ready}"\n  "{later}"\n')
        fn, mod = ('advancesDemo', 'Demo') if cut in DEMO else ('advancesStream', 'StreamDemo')
        write(f'Late{cut}', ['Zone', prev, hint, mod],
              f'theorem time{cut} : {fn} masks front{cut} {cut - start} front{start} = true := by\n'
              f'  native_decide\n\n#print axioms time{cut}\n')
        start, prev = cut, hint

if __name__ == '__main__':
    main()
