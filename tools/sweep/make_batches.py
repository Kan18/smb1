#!/usr/bin/env python3
"""Package already-emitted RAM proposals as independently checkable Lean batches.

The text is parsed by Lean; the Python code has no proof authority. Build
Smb.Bound.SweepAll in the project to check every exported statement.
"""
import argparse
from pathlib import Path
import re

DEFAULT_KEYS = '0x770,0x772,0x73C,0x71E,0x7A0,0x77F,0x0E,0x77A,0x7A2,0x773'


def save(target, body, allow_update=False):
    if target.exists():
        if target.read_text() == body:
            return
        if not allow_update:
            raise ValueError(f'Refusing to overwrite a different candidate {target}')
    target.write_text(body)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('inputs',type=Path)
    p.add_argument('cuts',nargs='+',type=int)
    p.add_argument('--label',default='a')
    p.add_argument('--keys',default=DEFAULT_KEYS)
    p.add_argument('--fuel', type=int, default=45000)
    p.add_argument('--play-at',type=int,default=161,
                   help='protect the buffer length and pause fields starting at this boundary')
    p.add_argument('--shuffle-at',type=int,default=100001,
                   help='also merge matching sprite-shuffle branches from this boundary')
    p.add_argument('--phased-at',type=int,default=161,
                   help='separate pause and sprite phases after controller polling')
    p.add_argument('--out',type=Path, default=Path(__file__).resolve().parents[2]/'lean/Smb/Bound')
    p.add_argument('--update-total',action='store_true')
    a = p.parse_args()
    if not 1 <= a.fuel <= 10**7 or not re.fullmatch('[a-z][a-z0-9]*',a.label):
        raise ValueError('Invalid budget or label')
    keys = ','.join(hex(int(v,0)) for v in a.keys.split(','))
    start = 0
    prev = 'initialLayer'
    imports, names, parts = ['import Smb.Bound.SweepFence'], [], []
    for cut in a.cuts:
        if not start < cut <= 10**5:
            raise ValueError('Cuts must be increasing positive numbers')
        suffix = f'{cut:03d}'
        inp = (a.inputs/f'{a.label}-{cut}.txt').read_text()
        if not re.fullmatch(r'[0-9r: ,*|-]*\n[0-9r: ,*|-]*',inp):
            raise ValueError('Expected two rows of generated decimal RAM masks')
        ready, later = inp.split('\n')
        current = 'at' + suffix
        name = 'seg' + suffix
        hint = f'''import Smb.Bound.SweepCheckpoint

/-! Proposed frontier at charge {cut}. This is data, not a theorem. -/
namespace Smb.Bound.Sweep.Batches
def {current} : Layer := checkpoint
  "{ready}"
  "{later}"
end Smb.Bound.Sweep.Batches
'''
        save(a.out/f'SweepHint{suffix}.lean',hint)
        prior = f'import Smb.Bound.SweepHint{start:03d}\n' if start else ''
        if any(start < edge < cut for edge in (a.play_at,a.shuffle_at,a.phased_at)):
            raise ValueError('Add a cut at each change of check profile')
        ord_name = 'phased' if start >= a.phased_at else 'shuffled' if start >= a.shuffle_at else 'pins'
        if start >= min(a.play_at,a.shuffle_at,a.phased_at):
            key_name = 'playKeys' if start >= a.play_at else f'[{keys}]'
            policy_code = f'profile {ord_name} {a.fuel} {key_name}'
            imp = 'SweepProfile'
        else:
            policy_code = f'policy {a.fuel} [{keys}]'
            imp = 'SweepSeal'
        proof = f'''import Smb.Bound.{imp}
{prior}import Smb.Bound.SweepHint{suffix}

/-! Every ready handler in [{start},{cut}) is checked. Preserve the delayed layer. -/
namespace Smb.Bound.Sweep.Batches

theorem check{suffix} :
    batch ({policy_code}) preControl {current} {cut-start} {prev} = true := by
  native_decide

#print axioms check{suffix}
end Smb.Bound.Sweep.Batches
'''
        save(a.out/f'SweepBatch{suffix}.lean',proof)
        imports.append('import Smb.Bound.SweepBatch'+suffix)
        names.append(name)
        parts.append(f'''theorem {name} : Segment NotControllable {prev} {current} {cut-start} :=
  segment_of_check (ord := {ord_name}) preControl_sound check{suffix}

theorem land{suffix} : Fence NotControllable {prev} {current} {cut-start} :=
  fence_of_check (ord := {ord_name}) preControl_sound check{suffix}
''')
        prev, start = current, cut
    expr = names[0]
    for name in names[1:]:
        expr = f'({expr}).comp {name}'
    singles = '\n'.join(parts)
    total = '\n'.join(imports) + f'''

/-! The cartridge prefix checked in independent, composable blocks. -/
namespace Smb.Bound.Sweep.Batches
open Smb.Plan Smb.Level Smb.Level.Pipe Smb.Goal

{singles}
theorem total : Segment NotControllable initialLayer {prev} {start} :=
  {expr}

theorem landTotal : Fence NotControllable initialLayer {prev} {start} :=
  {expr.replace('seg','land')}

theorem exact_control {{c d : Plan.Core}} {{k : Nat}} {{E : Cls}}
    (boot : Boot.Start c) (path : Until pipeSpec E 0 c k d)
    (early : k ≤ {start}) (hit : control d.p.ram) :
    k = {start} ∧ Admitted {prev}.ready d :=
  landTotal.equality_case boot path early hit

theorem handoff (deadline : Nat) :
    Leg pipeSpec deadline (Seed initialLayer) (Mature {prev} {start}) :=
  landTotal.leg (by decide) pipeSpec (fun _ z => z) deadline

theorem no_control {{c d : Plan.Core}} {{k : Nat}} {{E : Cls}}
    (boot : Boot.Start c) (path : Until pipeSpec E 0 c k d) (hit : control d.p.ram) :
    {start} ≤ k := total.before_control boot path hit

theorem pipe : pipeSpec.Bound {start+33} :=
  total.bound pipeSpec (fun _ z => z)

theorem exitBound : CpuCleanBound {start+33} :=
  (bound_oneOne _).mp (Pipe.Bound.oneOne pipe)

theorem every_input (l : List UInt8) (short : l.length < {start+33}) :
    left (NES.runFrames l initial) = false ∧
    pipeRam (ramOf (NES.runFrames l initial)) = false ∧ cpuFault l = false := by
  obtain ⟨q,f⟩ := total.bound every (fun _ z => z) l short (every_run l initial)
  obtain ⟨x,y⟩ := Bool.or_eq_false_iff.mp q
  exact ⟨x,y,f⟩

#print axioms every_input
#print axioms exitBound
#print axioms no_control
#print axioms exact_control
#print axioms handoff
end Smb.Bound.Sweep.Batches
'''
    save(a.out/'SweepAll.lean',total,a.update_total)
    print(f'Wrote {len(names)} batches. Run the Lean checker to verify {start} charges.')


if __name__ == '__main__':
    main()
