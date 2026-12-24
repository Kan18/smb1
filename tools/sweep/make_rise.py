#!/usr/bin/env python3
"""Write lean/Smb/Bound/SweepRiseMasks.lean, SweepRise<v><w><part>.lean and SweepRiseAll.lean.

usage: make_rise.py ROWS RANKS ARRIVAL
As make_room.py, for the way out of the bonus room and up the exit pipe: ROWS are masks as `writeRows` prints them, RANKS one number
for each, separated by commas, ARRIVAL one mask, the first control on the surface. All are only a proposal: the generated files
check them.
"""
import pathlib, sys
SIZES = [(v, w) for v in range(2) for w in range(3)]
LOAD = 92    # rows of the load; one costs about 0.2 s, a later one 0.27 s
CUTS = [0, 210, 395]
out = pathlib.Path(__file__).resolve().parents[2] / 'lean/Smb/Bound'
rows, ranks, fin = (pathlib.Path(p).read_text().strip() for p in sys.argv[1:4])
n = rows.count('|') + 1
assert n == ranks.count(',') + 1 and '|' not in fin and LOAD < CUTS[1] and CUTS[-1] < n
parts = [(p, a, b - a) for p, a, b in zip('ABC', CUTS, CUTS[1:] + [n])]
(out / 'SweepRiseMasks.lean').write_text(f'''import Smb.Bound.SweepRiseOrder

/-!
# Out of the bonus room and up the exit pipe: {n} proposed masks and their ranks

A proposal only, written by tools/sweep/make_rise.py. `SweepRise00A` to `SweepRise12C` check the rows against each other, three files
for each size (`$754`) and status (`$756`).
-/
namespace Smb.Bound.Sweep.Rise

def masks : List Node := readRows "{rows}"

/-- A lower bound on the charges from each mask to the first control on the surface. -/
def ranks : List Nat := "{ranks}".splitOn "," |>.map fun s => (s.toNat?).getD 0

def base : List Ranked := ranks.zip masks

/-- The first control on the surface, for any size and status. -/
def arrival : Node := (readRows "{fin}").headD default

end Smb.Bound.Sweep.Rise
''')
for v, w in SIZES:
    for p, k, m in parts:
        first = f'theorem first{v}{w} : exitOk arrival base 122 {v} {w} = true := by native_decide\n' if p == 'A' else ''
        (out / f'SweepRise{v}{w}{p}.lean').write_text(f'''import Smb.Bound.SweepRiseMasks

namespace Smb.Bound.Sweep.Rise

{first}theorem checked{v}{w}{p} : riseOk arrival base {k} {m} {v} {w} = true := by native_decide

end Smb.Bound.Sweep.Rise
''')
names = [f'SweepRise{v}{w}{p}' for v, w in SIZES for p, _, _ in parts]
join = lambda v, w: f'join (by decide) ' + ' '.join(f'checked{v}{w}{p}' for p, _, _ in parts)
(out / 'SweepRiseAll.lean').write_text(''.join(f'import Smb.Bound.{x}\n' for x in names) + f'''import Std.Tactic.BVDecide

namespace Smb.Bound.Sweep.Rise

theorem count : base.length = {n} := by native_decide

theorem join {{i j k : Nat}} {{v w : UInt8}} (all : i + j + k = {n}) (a : riseOk arrival base 0 i v w = true) (b : riseOk arrival base i j v w = true)
    (c : riseOk arrival base (i + j) k v w = true) : (sizedRows v w base).all (riseRowOk (sized v w arrival) (sizedRows v w base)) = true := by
  have len : (sizedRows v w base).length = {n} := by simp [sizedRows, count]
  simp only [riseOk, List.all_eq_true] at a b c
  refine List.all_eq_true.2 fun r hr => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hr
  rw [len] at hm
  have go {{s t : Nat}} (h1 : s ≤ m) (h2 : m < s + t) : (sizedRows v w base)[m] ∈ ((sizedRows v w base).drop s).take t :=
    List.mem_iff_getElem.2 ⟨m - s, by simp [len]; omega, by simp [Nat.add_sub_cancel' h1]⟩
  by_cases h1 : m < i
  · exact a _ (go (Nat.zero_le _) (by omega))
  by_cases h2 : m < i + j
  · exact b _ (go (by omega) h2)
  · exact c _ (go (by omega) (by omega))

theorem valid {{v w : UInt8}} (hv : v < 2) (hw : w < 3) : exitOk arrival base 122 v w = true ∧
    (sizedRows v w base).all (riseRowOk (sized v w arrival) (sizedRows v w base)) = true := by
  have a : v = 0 ∨ v = 1 := by revert hv; bv_decide
  have b : w = 0 ∨ w = 1 ∨ w = 2 := by revert hw; bv_decide
  rcases a with rfl | rfl <;> rcases b with rfl | rfl | rfl
{chr(10).join(f"  · exact ⟨first{v}{w}, {join(v, w)}⟩" for v, w in SIZES)}

#print axioms valid

end Smb.Bound.Sweep.Rise
''')
