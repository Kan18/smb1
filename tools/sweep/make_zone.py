#!/usr/bin/env python3
"""Package a proposed pre-control invariant and timed menu cuts.

The rows, order and chunk boundaries are all untrusted data. The checking
modules run the certified Lean checker on every row. In particular, the
last chunk is the entire remaining list, not a fixed-size prefix.
"""
import argparse
from pathlib import Path
import re
from make_batches import save

def rows(path):
    text=path.read_text()
    if not re.fullmatch(r'[0-9r: ,*|\-]*\n[0-9r: ,*|\-]*',text):
        raise ValueError(f'Bad row text in {path}')
    return text.split('\n')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('inputs',type=Path)
    p.add_argument('zone',type=Path)
    p.add_argument('cuts',nargs='*',type=int)
    p.add_argument('--demo-at',type=int,default=478)
    p.add_argument('--stream-at',type=int,default=503)
    p.add_argument('--chunk',type=int,default=64)
    p.add_argument('--out',type=Path,default=Path(__file__).resolve().parents[2]/'lean/Smb/Bound')
    p.add_argument('--update',action='store_true')
    a=p.parse_args()
    if not 1<=a.chunk<=500:
        raise ValueError("Invalid chunk size")
    ready,todo=rows(a.zone)
    if not ready or todo:
        raise ValueError("Expected a completed proposal, not pending masks")
    count=ready.count('|')+1
    groups=(count+a.chunk-1)//a.chunk
    def write(name,s):
        save(a.out/f'Sweep{name}.lean',s+'\nend Smb.Bound.Sweep.Late\n',a.update)
    def hdr(*imports):
        return ''.join('import Smb.Bound.Sweep'+i+'\n' for i in imports)+'\nnamespace Smb.Bound.Sweep.Late\n\n'
    header=hdr('Menu')
    header+=f'/-! Proposed invariant: {count} masks, checked separately below. -/\n'
    header+=f'def masks : List Node := readRows "{ready}"\n\n'
    header+='def suffix000 : List Node := masks\n'
    for i in range(1,groups):
        header+=f'def suffix{i:03d} : List Node := suffix{i-1:03d}.drop {a.chunk}\n'
    header+='\ntheorem idle : masks.all preControl = true := by native_decide\n'
    write('Zone',header)
    imports=[]
    combo=''
    for i in reversed(range(groups)):
        name=f'Zone{i:03d}'
        source=f'suffix{i:03d}'
        if i+1!=groups: source=f'({source}.take {a.chunk})'
        test=f'checked{i:03d}'
        write(name,hdr('Zone')+f'theorem {test} : closesAll lateZone handed {source} masks = true := by\n  native_decide\n')
        imports.insert(0,name)
        combo=f'(join_closes {test} {combo})' if combo else test
    write('ZoneAll',hdr(*imports)+'theorem valid : closesAll lateZone handed masks masks = true :=\n  '+combo+'\n\n#print axioms valid\n')
    prev='Batches.at163'
    imp='Hint163'
    start=163
    for finish in a.cuts:
        if finish<=start:
            raise ValueError('Cuts must be strictly increasing after 163')
        if start<a.demo_at<finish:
            raise ValueError("Split the proof at demo expiry")
        if start<a.stream_at<finish:
            raise ValueError('Split the proof at the first unrestricted title upload')
        stream=(start>=a.stream_at)
        demo=(start>=a.demo_at)
        label='d' if demo else 'm'
        fn='advancesStream' if stream else 'advancesDemo' if demo else 'advancesMenu'
        left,right=rows(a.inputs/f'{label}-{finish}.txt')
        nextimp='MenuHint'+str(finish)
        this='front'+str(finish)
        write(nextimp,hdr('Checkpoint')+f'def {this} : Layer := checkpoint\n  "{left}"\n  "{right}"\n')
        sources=['Zone',imp,nextimp]+(['StreamDemo'] if stream else ['Demo'] if demo else [])
        write(f'Menu{finish}',hdr(*sources)+f'theorem time{finish} : {fn} masks {this} {finish-start} {prev} = true := by\n  native_decide\n\n#print axioms time{finish}\n')
        prev,imp,start=this,nextimp,finish
    print('Proposed',count,'masks;',groups,'chunks;',len(a.cuts),'menu windows.')

if __name__=='__main__':
    main()
