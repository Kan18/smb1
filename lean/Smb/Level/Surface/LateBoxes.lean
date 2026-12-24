import Smb.Level.Surface.LateContact
import Smb.Routine.EnemyBox0
import Smb.Routine.EnemyBox1

/-! # The enemy's box in `late`: the call at `$C8EE`, for the slots 0 and 1 (plain machine, up to the return at `$C8F1`) -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Routine Smb.Routine.EnemyBox

set_option maxRecDepth 100000 in
theorem foe_box {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {c : Plan.Core} (h : Here 0xC8EE 0xF7 (.set [k.x]) c) (h8 : c.p.ram 8 = k.x)
    (s : Smb.Routine.EnemyBox.Seen c.p.ram (k.x + 1)) : Boxed c.p.ram (k.x + 1) (unseen k) (boxLeft k) (boxRight k) (boxRun c.p) := by
  have c1 := codeAt_rom h.here.code box_rom.1 (by simp [boxCode, boxData, callCode])
  have c2 := codeAt_rom h.here.code box_rom.2.1 (by simp [boxCode, boxData, callCode])
  have c3 := codeAt_rom h.here.code box_rom.2.2 (by simp [boxCode, boxData, callCode])
  have rows := box_rows
  simp only [Bool.and_eq_true] at rows
  have r0 := VS.sub_sound rows.1.2 (h.mem.glob 0x49A)
  have r1 := VS.sub_sound rows.2 (h.mem.glob 0x49B)
  have e1 := h.here.pc; have e2 := h.here.bad; have e3 := h.here.i; have e4 := h.here.sp; have hx := h.x
  clear h rows
  generalize c.p = p at *
  obtain ⟨⟨_, a, x, y, sp, fl⟩, r, prg, cyc, _⟩ := p
  simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at e1 e2 e3 e4 hx r0 r1 h8 hk
  subst e1 e2 e4 hx
  have hI : (fl &&& 4 == 0) = false := by simpa using e3
  rcases hk with rfl | rfl
  · rcases r0 with b | b | b
    · exact box0_0 a y fl r prg cyc c1 c2 c3 hI h8 b s
    · exact box0_3 a y fl r prg cyc c1 c2 c3 hI h8 b s
    · exact box0_9 a y fl r prg cyc c1 c2 c3 hI h8 b s
  · rcases r1 with b | b | b
    · exact box1_0 a y fl r prg cyc c1 c2 c3 hI h8 b s
    · exact box1_3 a y fl r prg cyc c1 c2 c3 hI h8 b s
    · exact box1_9 a y fl r prg cyc c1 c2 c3 hI h8 b s

#print axioms foe_box
end Smb.Level.Surface
