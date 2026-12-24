import Smb.Level.Surface.LateNear
import Smb.Routine.HisBox

/-! # His box, from `$B152` to `$B15A`: made for the place he has there -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Routine Smb.Routine.EnemyBox

/-- All that is written there. -/
def boxW : List (UInt16 × UInt16) := [(0, 2), (0x1E0, 0x1F7), (0x3AD, 0x3AD), (0x3B8, 0x3B8), (0x4AC, 0x4AF)]
def boxFam : List Family := [⟨boxW, [⟨[], [[]]⟩]⟩]
theorem box_ok : late.familiesOk headHints .top 0xB152 0xB15A 0xF7 boxFam = true := by native_decide

theorem his_rom : (codeMatches (fun a => Slice.rom (a + 0x8000)) 0x3152 hisCalls && codeMatches (fun a => Slice.rom (a + 0x8000)) 0x712A relativePlayerPositionCode &&
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x7142 relWOfsCode && codeMatches (fun a => Slice.rom (a + 0x8000)) 0x7171 getObjRelativePositionCode &&
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x629C boundingBoxCoreCode && codeMatches (fun a => Slice.rom (a + 0x8000)) 0x61FD boxData) = true := by native_decide

set_option maxRecDepth 100000 in
theorem his_at {c : Plan.Core} (h : Here 0xB152 0xF7 .top c) : HisAt c.p.ram (hisRun c.p) := by
  have m := his_rom
  simp only [Bool.and_eq_true] at m
  obtain ⟨⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩ := m
  have hc := h.here.code
  have c1 := codeAt_rom hc m1 (by simp [hisCalls])
  have c2 := codeAt_rom hc m2 (by simp [relativePlayerPositionCode])
  have c3 := codeAt_rom hc m3 (by simp [relWOfsCode])
  have c4 := codeAt_rom hc m4 (by simp [getObjRelativePositionCode])
  have c5 := codeAt_rom hc m5 (by simp [boundingBoxCoreCode])
  have c6 := codeAt_rom hc m6 (by simp [boxData])
  have rows := box_rows
  simp only [Bool.and_eq_true] at rows
  have hb := VS.sub_sound rows.1.1 (h.mem.glob 0x499)
  have e1 := h.here.pc; have e2 := h.here.bad; have e3 := h.here.i; have e4 := h.here.sp
  clear h hc rows
  generalize c.p = p at *
  obtain ⟨⟨_, a, x, y, sp, fl⟩, r, prg, cyc, _⟩ := p
  simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at e1 e2 e3 e4 hb
  subst e1 e2 e4
  exact his_run _ hb a x y fl r prg cyc c1 c2 c3 c4 c5 c6 (by simpa using e3) rfl

theorem at16_low (a b c d : UInt8) : (at16 a b - at16 c d).toUInt8 = b - d := by unfold at16; bv_decide

theorem boxed_with {c : Plan.Core} (h : Here 0xB152 0xF7 .top c) {F : Nat} {Z : Plain → Prop}
    (v : ((CPU.runTo (σ := Plain) 0xB15A F).run c.p).2.regs.pc = 0xB15A ∧ ((CPU.runTo (σ := Plain) 0xB15A F).run c.p).2.bad = false ∧
      Z ((CPU.runTo (σ := Plain) 0xB15A F).run c.p).2) :
    Thru late.spec V c fun c' => Here 0xB15A 0xF7 .top c' ∧ (∀ a < 0x800, inRanges boxW a = false → c'.p.ram a = c.p.ram a) ∧ Z c'.p := by
  have run := did_at box_ok (List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) h.here h.flags rfl (fun _ h => absurd h List.not_mem_nil) h.mem
  refine ((run.value (b := 0xB15A) List.mem_cons_self (fun _ a => a.1.here.pc) ⟨_, rfl, v⟩).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
  rintro c' ⟨⟨a, _, _⟩, z⟩
  exact ⟨⟨a.here, a.flags, a.mem, rfl⟩, a.same, z⟩

/-- **His box**, made for the place `m` he has at `$B152`. -/
theorem boxed {c : Plan.Core} (h : Here 0xB152 0xF7 .top c) :
    Thru late.spec V c fun c' => Here 0xB15A 0xF7 .top c' ∧ HisBox c'.p.ram (at16 (c.p.ram 0x6D) (c.p.ram 0x86)) (edge16 c.p.ram) ∧
      ∀ a < 0x800, inRanges boxW a = false → c'.p.ram a = c.p.ram a := by
  refine (boxed_with h (F := 120) (Z := fun f => f.ram 0x4AC = c.p.ram 0x86 - c.p.ram 0x71C + 2 ∧ f.ram 0x4AE = c.p.ram 0x86 - c.p.ram 0x71C + 14 ∨
      f.ram 0x4AC = c.p.ram 0x86 - c.p.ram 0x71C + 3 ∧ f.ram 0x4AE = c.p.ram 0x86 - c.p.ram 0x71C + 13) (his_at h)).mono ?_
  rintro c' ⟨a, s, z⟩
  refine ⟨a, ?_, s⟩
  unfold HisBox edge16
  rw [at16_low]; exact z

/-- `Stands` from his place `p` at the enemies, if it is at most a pixel from the one his box was made for, and inside the screen by a pixel. -/
theorem Stands.of_near {r : Ram} {m : UInt16} (b : HisBox r m (edge16 r)) (right : at16 (r 0x71B) (r 0x71D) = edge16 r + 255)
    (mv : at16 (r 0x6D) (r 0x86) = m ∨ at16 (r 0x6D) (r 0x86) = m + 1 ∨ at16 (r 0x6D) (r 0x86) = m - 1)
    (lo : edge16 r < at16 (r 0x6D) (r 0x86)) (hi : at16 (r 0x6D) (r 0x86) - edge16 r ≤ 238) (lv : at16 (r 0x6D) (r 0x86) < 0x3FFF) : Stands r m := by
  refine ⟨b, ?_, ?_, right, ?_⟩ <;> generalize at16 (r 0x6D) (r 0x86) = p at * <;> generalize edge16 r = e at * <;> clear b right
  · bv_decide
  · bv_decide
  · bv_decide

#print axioms boxed
end Smb.Level.Surface
