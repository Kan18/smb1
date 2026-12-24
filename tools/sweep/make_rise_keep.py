#!/usr/bin/env python3
"""Write lean/Smb/Bound/SweepRiseDigit<cell><set>.lean, SweepRisePlay<part>.lean and SweepRiseKeepAll.lean: the checks of
SweepRiseKeep.lean in files of about a minute. No arguments.
"""
import pathlib
out = pathlib.Path(__file__).resolve().parents[2] / 'lean/Smb/Bound'
CELLS, SETS = [8, 9, 'A'], range(5)
UP, STEP = 480, 160    # masks in which he rises, and how many go in one file
head = 'import Smb.Bound.SweepRiseKeep\n\nnamespace Smb.Bound.Sweep.Rise\n\n'
names = []
for c in CELLS:
    for i in SETS:
        names.append(f'SweepRiseDigit{c}{i}')
        (out / f'{names[-1]}.lean').write_text(head + f'theorem digit{c}{i} : digitStays 0x7F{c} {i} = true := by native_decide\n\nend Smb.Bound.Sweep.Rise\n')
parts = range(0, UP, STEP)
for j, k in enumerate(parts):
    names.append(f'SweepRisePlay{j}')
    (out / f'{names[-1]}.lean').write_text(head + f'theorem play{j} : playStays {k} {STEP} = true := by native_decide\n\nend Smb.Bound.Sweep.Rise\n')
(out / 'SweepRiseKeepAll.lean').write_text(''.join(f'import Smb.Bound.{x}\n' for x in names) + f'''
namespace Smb.Bound.Sweep.Rise

theorem digits_stay {{a : UInt16}} (ha : a ∈ ([0x7F8, 0x7F9, 0x7FA] : List UInt16)) {{i : Nat}} (hi : i < 5) : digitStays a i = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases this with rfl | rfl | rfl | rfl | rfl
{chr(10).join(f"  · exact digit{c}{i}" for c in CELLS for i in SETS)}

theorem up_count : (base.filter goesUp).length = {UP} := by native_decide

theorem play_stays : ∀ r ∈ base.filter goesUp, stayOk [(0x772, .set [3])] r.2 = true := by
  intro r hr
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hr
  have lt := hm
  rw [up_count] at lt
  have go {{k : Nat}} (h : playStays k {STEP} = true) (h1 : k ≤ m) (h2 : m < k + {STEP}) : stayOk [(0x772, .set [3])] ((base.filter goesUp)[m]).2 = true := by
    refine List.all_eq_true.1 h _ (List.mem_iff_getElem.2 ⟨m - k, ?_, ?_⟩)
    · simp only [List.length_take, List.length_drop, up_count]; omega
    · simp [Nat.add_sub_cancel' h1]
  have : {" ∨ ".join(f"({k} ≤ m ∧ m < {k + STEP})" for k in parts)} := by omega
  rcases this with {" | ".join("⟨h1, h2⟩" for _ in parts)}
{chr(10).join(f"  · exact go play{j} h1 h2" for j, _ in enumerate(parts))}

#print axioms digits_stay
#print axioms play_stays

end Smb.Bound.Sweep.Rise
''')
print(' '.join('Smb.Bound.' + x for x in names))
