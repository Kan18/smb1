#!/usr/bin/env python3
"""Show diagnostic CPU RAM masks in a sweep proposal, not a proof.

Reads either raw output of SweepExport or a generated SweepHint*.lean.
Addresses and data are displayed in hex. Examples:
  python3 tools/sweep/show_frontier.py lean/Smb/Bound/SweepHint080.lean
  python3 tools/sweep/show_frontier.py lean/Smb/Bound/SweepHint163.lean --control 86 6d
"""
import argparse
from pathlib import Path
import re

BASE = Path(__file__).resolve().parents[2]
DEFAULT = "770 772 73c 77f 7a0 71e 0e 77a 7a2 773 300 340 6d 86 57 1d 725 726 71f"

def cold():
    src = (BASE / 'lean/Smb/Boot/Start.lean').read_text()
    items = src.partition('def entryCells')[2].partition(']')[0]
    cells = [frozenset({0})] * 2048
    for address, value in re.findall(r'\(0x([0-9A-Fa-f]+), 0x([0-9A-Fa-f]+)\)', items):
        cells[int(address,16)] = frozenset({int(value,16)})
    for addr in (0x6fc,0x74a):
        cells[addr] = None
    return cells


def decode(layer):
    cells = cold()
    if layer:
        for row in layer.split('|'):
            for cell in row.split(' '):
                if cell == 'r':
                    continue
                addr, vals = cell.split(':')
                cells[int(addr)] = (None if vals == '*' else frozenset() if vals == '-'
                                    else frozenset(int(v) for v in vals.split(',')))
            yield cells[:]


def read(path):
    text = path.read_text()
    if path.suffix == '.lean':
        lines = re.findall(r'^  "([0-9r: ,*|-]*)"$', text, re.MULTILINE)
    else:
        lines = text.split('\n')
    ready, later = lines
    return list(decode(ready)), list(decode(later))


def show(x):
    if x is None:
        return '*'
    if len(x) > 8:
        return f'<{len(x)}>'
    return '/'.join(f'{v:02x}' for v in sorted(x)) if x else '-'


def maybe_control(c):
    return all(c[a] is None or v in c[a] for a,v in ((0x770,1),(0x772,3),(0x0e,8)))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('path',type=Path)
    p.add_argument('addr',nargs='*')
    p.add_argument('--control',action='store_true', help='only masks permitting normal control')
    p.add_argument('--variable',action='store_true',help='show non-singleton bytes on each row')
    args = p.parse_intermixed_args()
    a = [int(s,16) for s in (args.addr or DEFAULT.split())]
    for name, rows in zip(('ready','later'), read(args.path)):
        print(f'{name} ({len(rows)})')
        if not args.variable:
            print('id  ' + ' '.join(f'{i:03x}' for i in a))
        for i, row in enumerate(rows):
            if args.control and not maybe_control(row):
                continue
            if args.variable:
                print(f'{i:2d}  ' + ' '.join(f'{j:03x}:{show(x)}' for j,x in enumerate(row)
                                            if x is None or len(x) != 1))
            else:
                print(f'{i:2d}  ' + ' '.join(f'{show(row[j]):>3}' for j in a))


if __name__ == '__main__':
    main()
