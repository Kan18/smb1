import Smb.Slice.Tables
import Smb.Slice.Tail
import Smb.Slice.Region
import Smb.Hardware.Reg
import Smb.Routine.InitMemCycles

/-!
# The frame-41 slice: one handler run, on `Mach δ`, for every device

The run that the TAS enters in frame 41 loads the first area: it calls `InitializeMemory` at `$90CC` with `Y = $4B`,
crosses a video-frame boundary, and returns about 13,700 instructions later. This file proves, for every entry state in
the class `Entry` (not only the TAS's), every device, and every prefix inside the run:

* the `Plain` component is not `bad`;
* RAM does not show the level as left;
* `Smb.Hardware.Reg`;
* if the run has returned: `Clears`, and the next entry state is in the class `Exit`.

Nothing depends on what `$2002`, `$2007`, `$4016` or `$4017` return: the device is arbitrary.

The proof: three box tables checked by `checkM` (`Smb.Slice.Tables`), carried along the run by `minv_run`; the tail
`lda $2002; pla; ora #$80; sta $2000; rti` by hand (`Smb.Slice.Tail`); and the cycle count of `InitializeMemory`
(`Smb.Routine.InitMemCycles`, ported) for the second clause of `Reg`.
-/
namespace Smb.Slice
open Smb.Abs Smb.Mach Smb.Plan Smb.Routine

variable {δ : Type} [Device δ]

/-! ## The entry and exit classes -/

/-- I and U set, B clear: what the stack copy of P and the entry P look like. -/
def POk (v : UInt8) : Prop := v &&& 0x34 = 0x24

/-- What an entry state of the handler looks like at `$8082` while 1-1 is being played. -/
structure Frame (c : Plan.Core) : Prop where
  code : Code rom c.p
  bad : c.p.bad = false
  pc : c.p.regs.pc = 0x8082
  sp : c.p.regs.s = 0xFC
  pFlags : POk c.p.regs.p
  /-- The NMI's stack frame: P, and the return address `$8057`. -/
  stackP : POk (c.p.ram 0x1FD)
  retLo : c.p.ram 0x1FE = 0x57
  retHi : c.p.ram 0x1FF = 0x80
  /-- `OperMode`: the game is being played. -/
  mode : c.p.ram 0x770 = 1
  /-- `GamePauseStatus`. -/
  pause : c.p.ram 0x776 = 0
  /-- `LevelNumber`, `WorldNumber`: 1-1. -/
  level : c.p.ram 0x75C = 0
  world : c.p.ram 0x75F = 0

/-- **The entry class of the slice.** `OperMode_Task` 0: the handler run that initializes the area. Nothing is assumed
about `A`, `X`, `Y`, the device, PPU register 0, or any other RAM byte. -/
structure Entry (c : Plan.Core) : Prop extends Frame c where
  /-- `OperMode_Task`. -/
  task : c.p.ram 0x772 = 0
  /-- `VRAM_Buffer_AddrCtrl` selects `VRAM_Buffer1`, and that buffer is empty. `UpdateScreen` walks the buffer
  through `($00),Y` until it reads a zero: with garbage there and a device that answers PPU-register reads with
  non-zero values, the pointer can reach `$4015`, whose read `Mach` counts as `bad`. -/
  vramCtrl : c.p.ram 0x773 = 0
  buffer : c.p.ram 0x301 = 0
  /-- `MusicData` high byte: the sound engine reads through `($F5),Y`, so the pointer must not be able to reach
  `$4015`. `$00` (no music) and anything in ROM qualify. -/
  music : c.p.ram 0xF6 < 0x3F ∨ 0x80 ≤ c.p.ram 0xF6
  /-- The sound engine's state. `$F6` is written only at `$F706`, from `$F90F[$F90C[Y]]`, with Y found by the
  loop `$F6F1 iny / lsr / bcc` over the queued tune (from `$FB`, `$FC`, `$F4 & $5F`, `$7C5`) or taken from
  `$7C7`. The box checker cannot exclude A = 0 at that loop unless these cells have known values, and then Y
  and `$F6` are unbounded. The game keeps `$7C7` in `$10`–`$31`. -/
  soundCtr : c.p.ram 0x7C7 ≤ 0x31
  eventMusic : c.p.ram 0xFB = 0 ∨ c.p.ram 0xFB = 0x80
  areaMusic : c.p.ram 0xFC = 0
  eventBuf : c.p.ram 0xF4 = 0
  musicSel : c.p.ram 0x7B1 = 0
  musicSave : c.p.ram 0x7C5 = 0

/-- **The exit class.** The entry state of the next handler run: `OperMode_Task` 1 (`ScreenRoutines`), with the
buffer and timer bytes that run starts from. -/
structure Exit (c : Plan.Core) : Prop extends Frame c where
  task : c.p.ram 0x772 = 1
  x : c.p.regs.x = 0xFF
  y : c.p.regs.y = 1
  /-- `VRAM_Buffer_AddrCtrl`. -/
  vramCtrl : c.p.ram 0x773 = 0
  /-- `ScreenRoutineTask`. -/
  screenTask : c.p.ram 0x774 = 1
  /-- `ScreenTimer`. -/
  timer : c.p.ram 0x7A0 = 0
  /-- `Mirror_PPU_CTRL_REG1`, NMI bit clear. -/
  ctrlMirror : c.p.ram 0x778 < 0x80

/-! ## Facts about the cartridge -/

theorem rom_facts : rom 0x8178 = 0xAD ∧ rom 0x8179 = 0x02 ∧ rom 0x817A = 0x20 ∧ rom 0x817B = 0x68 ∧
    rom 0x817C = 0x09 ∧ rom 0x817D = 0x80 ∧ rom 0x817E = 0x8D ∧ rom 0x817F = 0x00 ∧ rom 0x8180 = 0x20 ∧
    rom 0x8181 = 0x40 ∧ rom 0xFFFA = 0x82 ∧ rom 0xFFFB = 0x80 := by native_decide

theorem rom_initMem : codeMatches (fun a => rom (a + 0x8000)) 0x10CC initMemCode = true := by native_decide

theorem p32_mem_all : (List.range 256).all (fun n => P32.mem n.toUInt8 == (n.toUInt8 &&& 0x34 == 0x24)) = true := by
  native_decide

theorem p32_mem (v : UInt8) : P32.mem v = true ↔ POk v := by
  have h := List.all_eq_true.mp p32_mem_all v.toNat (List.mem_range.mpr v.toNat_lt)
  have e : v.toNat.toUInt8 = v := UInt8.ofNat_toNat
  rw [e, beq_iff_eq] at h
  rw [h, POk]
  simp

theorem add8000 (a : UInt16) (ha : a < 0x8000) : 0x8000 ≤ a + 0x8000 ∧ a + 0x8000 &&& 0x7FFF = a := by
  revert ha; bv_decide

theorem below80_all : (List.range 256).all (fun n => !below80.mem n.toUInt8 || n.toUInt8 < 0x80) = true := by
  native_decide

theorem below80_lt (v : UInt8) (h : below80.mem v = true) : v < 0x80 := by
  have h' := List.all_eq_true.mp below80_all v.toNat (List.mem_range.mpr v.toNat_lt)
  have e : v.toNat.toUInt8 = v := UInt8.ofNat_toNat
  rw [e, h] at h'
  simpa using h'

theorem musicHi_all :
    (List.range 256).all (fun n => !(n.toUInt8 < 0x3F || 0x80 ≤ n.toUInt8) || musicHi.mem n.toUInt8) = true := by
  native_decide

theorem upTo31_all : (List.range 256).all (fun n => !(n.toUInt8 ≤ 0x31) || upTo31.mem n.toUInt8) = true := by
  native_decide

theorem upTo31_mem (v : UInt8) (h : v ≤ 0x31) : upTo31.mem v = true := by
  have h' := List.all_eq_true.mp upTo31_all v.toNat (List.mem_range.mpr v.toNat_lt)
  have e : v.toNat.toUInt8 = v := UInt8.ofNat_toNat
  rw [e] at h'
  simpa [h] using h'

theorem musicHi_mem (v : UInt8) (h : v < 0x3F ∨ 0x80 ≤ v) : musicHi.mem v = true := by
  have h' := List.all_eq_true.mp musicHi_all v.toNat (List.mem_range.mpr v.toNat_lt)
  have e : v.toNat.toUInt8 = v := UInt8.ofNat_toNat
  rw [e] at h'
  have h'' : (decide (v < 0x3F) || decide (0x80 ≤ v)) = true := by
    rcases h with h | h <;> simp [h]
  rw [h''] at h'
  simpa using h'

theorem pok_exit (r : UInt8) (h : POk r) : POk (((r &&& 0xEF) ||| 0x20) ||| 4) ∧ POk ((((r &&& 0xEF) ||| 0x20) &&& 0xEF) ||| 0x20) := by
  simp only [POk] at h ⊢; revert h; bv_decide

theorem code_prg {s : Plain} (hc : Code rom s) (a : UInt16) (ha : a < 0x8000) : s.prg a = rom (a + 0x8000) := by
  have e := add8000 a ha
  have h := hc (a + 0x8000) e.1
  rw [e.2] at h
  exact h

theorem tailCode {s : Plain} (hc : Code rom s) : TailCode s.prg := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, -, -⟩ := rom_facts
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [code_prg hc _ (by decide)] <;> assumption

theorem initMemCode_at {s : Plain} (hc : Code rom s) : CodeAt s.prg 0x10CC initMemCode := by
  have h := codeAt_of_matches _ _ _ rom_initMem
  simp only [CodeAt, initMemCode, UInt16.reduceAdd] at h ⊢
  simp (disch := decide) only [code_prg hc, UInt16.reduceAdd]
  exact h

/-! ## The entry box -/

theorem entry_holds {prot : UInt16 → Bool} {c : Plan.Core} (he : Entry c) : Holds prot G0 c.p.ram entryBox c.p where
  pc := he.pc
  sp := he.sp
  a := rfl
  x := rfl
  y := rfl
  p := (p32_mem _).mpr he.pFlags
  i := by have := he.pFlags; simp only [POk] at this; revert this; bv_decide
  bad := he.bad
  cells := by
    intro d hd
    simp only [entryBox, List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (p32_mem _).mpr he.stackP
    all_goals
      first
      | exact musicHi_mem _ he.music
      | exact upTo31_mem _ he.soundCtr
      | simp [single, VS.mem, he.retLo, he.retHi, he.mode, he.task, he.pause, he.level, he.world, he.vramCtrl,
          he.buffer, he.areaMusic, he.eventBuf, he.musicSel, he.musicSave, he.eventMusic]
      | (rcases he.eventMusic with h | h <;> simp [h, VS.mem])
  glob := fun _ => rfl
  frame := fun _ _ => rfl

/-! ## The three tables, unpacked -/

section Checks
variable (hT : checkT = true) (hT1 : checkT1 = true) (hT3 : checkT3 = true)
include hT

theorem T_parts :
    checkM rom cT.exitFn cT.protFn G0 tabT = true ∧ (∀ a, a ≠ 0x8178 → cT.exitFn a = false) ∧
    cT.protFn 0x075C = true ∧ cT.protFn 0x075F = true ∧ entryIn G0 tabT entryBox = true ∧ tabT.at 0x8057 = [] ∧
    (∀ b ∈ tabT.at 0x8178, tailBoxOk b = true) ∧ (∀ b ∈ tabT.at 0x90CC, b.y.mem 0x4B = true → Box.le G0 b clearBox = true) ∧
    allBoxes tabT rmwOkBox = true := by
  simp only [checkT, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hT
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h7 h8
  refine ⟨h1, fun a ha => ?_, h3, h4, h5, h6, h7, fun b hb hy => ?_, h9⟩
  · simp [Config.C.exitFn, h2, ha]
  · rcases h8 b hb with h | h
    · rw [h] at hy; cases hy
    · exact h

omit hT
include hT1

theorem T1_parts :
    checkM rom cT1.exitFn cT1.protFn G0 tabT1 = true ∧ (∀ a, a ≠ 0x90CC → cT1.exitFn a = false) ∧
    entryIn G0 tabT1 entryBox = true ∧ tabT1.at 0x8178 = [] ∧ (∀ b ∈ tabT1.at 0x90CC, b.y.sub (single 0x4B) = true) := by
  simp only [checkT1, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true] at hT1
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hT1
  exact ⟨h1, fun a ha => by simp [Config.C.exitFn, h2, ha], h3, h4, h5⟩

omit hT1
include hT3

theorem T3_parts :
    checkM rom cT3.exitFn cT3.protFn G0 tabT3 = true ∧ (∀ a, a ≠ 0x90E6 → cT3.exitFn a = false) ∧
    entryIn G0 tabT3 clearBox = true ∧ tabT3.at 0x8178 = [] := by
  simp only [checkT3, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hT3
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hT3
  exact ⟨h1, fun a ha => by simp [Config.C.exitFn, h2, ha], h3, h4⟩

end Checks

/-! ## Pieces of the run -/

/-- An invariant state's protected bytes and `bad` flag. -/
theorem minv_bad {prot : UInt16 → Bool} {ram0 : UInt16 → UInt8} {T : Table} {t : Plan.Mach δ}
    (h : MInv rom prot G0 ram0 T t) : t.p.bad = false := by
  obtain ⟨_, b, _, hh⟩ := h
  exact hh.bad

theorem minv_frame {prot : UInt16 → Bool} {ram0 : UInt16 → UInt8} {T : Table} {t : Plan.Mach δ}
    (h : MInv rom prot G0 ram0 T t) (i : UInt16) (hi : prot i = true) : t.p.ram i = ram0 i := by
  obtain ⟨_, b, _, hh⟩ := h
  exact hh.frame i hi

theorem minv_pc_ne {prot : UInt16 → Bool} {ram0 : UInt16 → UInt8} {T : Table} {t : Plan.Mach δ}
    (h : MInv rom prot G0 ram0 T t) {pc : UInt16} (hT : T.at pc = []) : t.p.regs.pc ≠ pc := by
  obtain ⟨_, b, hb, _⟩ := h
  intro e
  rw [e, hT] at hb
  cases hb

/-- A step that keeps `ctrl`, or leaves NMIs off, is not an `Enables`. -/
theorem not_enables {t : Plan.Mach δ} {j : Nat}
    (h : (Plan.Mach.run (j + 1) t).ctrl = (Plan.Mach.run j t).ctrl ∨ (Plan.Mach.run (j + 1) t).ctrl &&& 0x80 = 0) :
    ¬ Hardware.Enables t j := by
  rintro ⟨h0, h1⟩
  simp only [Hardware.nmiOn] at h0 h1
  rw [not_on h h0] at h1
  cases h1

/-! ## `Reg`, clause 3 -/

theorem memAt_rom {t : Plan.Mach δ} (hc : Code rom t.p) (a : UInt16) (ha : 0x8000 ≤ a) : Hardware.memAt t a = rom a := by
  have hr : Plain.inRam a = false := by simp only [Plain.inRam, decide_eq_false_iff_not]; revert ha; bv_decide
  simp only [Hardware.memAt, Plain.memRead, hr, cond_false]
  exact hc a ha

/-- An instruction whose opcode is not a read-modify-write is not one on PPU register 0. -/
theorem not_rmw_of_op {t : Plan.Mach δ} {j : Nat} {v : UInt8}
    (hop : Hardware.memAt (Plan.Mach.run j t) (Plan.Mach.run j t).p.regs.pc = v)
    (ha : Hardware.rmwAbs v = false) (hx : Hardware.rmwAbsX v = false) : ¬ Hardware.RmwCtrl t j := by
  intro h
  simp only [Hardware.RmwCtrl, hop, ha, hx, Bool.false_eq_true, false_and, or_self] at h

theorem pc_hi1 {a : UInt16} (h1 : 0x8000 ≤ a) (h2 : a ≤ 0xFFF0) : 0x8000 ≤ a + 1 := by revert h1 h2; bv_decide
theorem pc_hi2 {a : UInt16} (h1 : 0x8000 ≤ a) (h2 : a ≤ 0xFFF0) : 0x8000 ≤ a + 2 := by revert h1 h2; bv_decide

/-- A state some box allows, with `rmwOkBox`, is not at a read-modify-write of PPU register 0. -/
theorem not_rmw_of_box {t : Plan.Mach δ} {j : Nat} {prot : UInt16 → Bool} {ram0 : UInt16 → UInt8} {b : Box}
    (hc : Code rom (Plan.Mach.run j t).p) (hh : Holds prot G0 ram0 b (Plan.Mach.run j t).p) (hok : rmwOkBox b = true) :
    ¬ Hardware.RmwCtrl t j := by
  simp only [rmwOkBox, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true, List.all_eq_true,
    List.mem_range] at hok
  obtain ⟨⟨⟨h8, hle⟩, hA⟩, hX⟩ := hok
  have hpc := hh.pc
  have e0 := memAt_rom (t := Plan.Mach.run j t) hc b.pc h8
  have e1 := memAt_rom (t := Plan.Mach.run j t) hc (b.pc + 1) (pc_hi1 h8 hle)
  have e2 := memAt_rom (t := Plan.Mach.run j t) hc (b.pc + 2) (pc_hi2 h8 hle)
  intro h
  simp only [Hardware.RmwCtrl, hpc, e0, e1, e2] at h
  have hxm := hh.x
  generalize rom b.pc = o at h hA hX
  generalize rom (b.pc + 1) = lo at h hA hX
  generalize rom (b.pc + 2) = hi at h hA hX
  generalize (Plan.Mach.run j t).p.regs.x = x at h hxm
  simp only [base] at hA hX
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at hA; cases hA
  · rcases hX with hX | hX
    · rw [hX] at h1; cases h1
    · have hx := hX x.toNat (UInt8.toNat_lt _)
      have ex : x.toNat.toUInt8 = x := UInt8.ofNat_toNat
      rw [ex] at hx
      rcases hx with hx | hx
      · rw [hxm] at hx; cases hx
      · rw [hx] at h2; cases h2

/-- `InRom`: a state some box allows, with `rmwOkBox`, is at a PC in ROM. -/
theorem pc_of_box {s : Plain} {prot : UInt16 → Bool} {ram0 : UInt16 → UInt8} {b : Box}
    (hh : Holds prot G0 ram0 b s) (hok : rmwOkBox b = true) : 0x8000 ≤ s.regs.pc := by
  simp only [rmwOkBox, Bool.and_eq_true, decide_eq_true_eq] at hok
  rw [hh.pc]; exact hok.1.1.1

theorem allBoxes_at {T : Table} {f : Box → Bool} (h : allBoxes T f = true) {pc : UInt16} {b : Box} (hb : b ∈ T.at pc) :
    f b = true := by
  simp only [allBoxes, List.all_eq_true, List.mem_range] at h
  exact h _ (table_at_lt pc) b hb

/-- **The area clear's cost.** A run at `InitializeMemory` with `Y = $4B`, inside table `T3`'s invariant, spends
33,654 cycles before it gets back to `$90E6`, and does not visit `$8178` on the way. -/
theorem clear_cost (hT3 : checkT3 = true) (t : Plan.Mach δ) (i jT : Nat) (hi : i < jT)
    (hm : MInv rom cT3.protFn G0 (Plan.Mach.run i t).p.ram tabT3 (Plan.Mach.run i t))
    (hpc : (Plan.Mach.run i t).p.regs.pc = 0x90CC) (hy : (Plan.Mach.run i t).p.regs.y = 0x4B)
    (hjT : (Plan.Mach.run jT t).p.regs.pc = 0x8178) :
    ∃ m, i ≤ m ∧ m ≤ jT ∧ Hardware.clearCost ≤ Hardware.cycles t i m := by
  obtain ⟨hchk, hx, -, h8178⟩ := T3_parts hT3
  have hm0 := hm
  have hcode := hm.1
  have hbad := minv_bad hm
  obtain ⟨-, b, -, hh⟩ := hm
  generalize hu : (Plan.Mach.run i t).p = u at hcode hbad hh hpc hy
  obtain ⟨⟨pc, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩ := u
  simp only at hpc hy hbad
  subst hpc hy hbad
  have hI : (p &&& 4 == 0) = false := by simpa using hh.i
  obtain ⟨j, p', he, -⟩ := InitMemCycles.initMem_callC 0x90E6 (by intro a ha; revert ha; bv_decide) 0 a x 0x4B sp p
    ram prg cyc false (initMemCode_at hcode) hI
  have he' : ((CPU.runTo (σ := Plain) 0x90E6 (0 + 16411)).run ⟨⟨0x90CC, a, x, 0x4B, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ⟨⟨0x90E6, 0, 0xFF, 0xFF, sp, p'⟩, initMemRam 0x4B ram, prg, cyc + InitMemCycles.initMemCyc 0x4B, false⟩ := by
    rw [he]; exact runTo_at _ _ _ rfl
  obtain ⟨r, -, hr, hne⟩ := runTo_eq_run 0x90E6 (0 + 16411) ⟨⟨0x90CC, a, x, 0x4B, sp, p⟩, ram, prg, cyc, false⟩
  rw [hr] at he'
  -- the `Mach` run follows the `Plain` one
  have hbr : (Plain.run r (Plan.Mach.run i t).p).bad = false := by rw [hu, he']
  have hpr : ∀ q, q ≤ r → (Plan.Mach.run q (Plan.Mach.run i t)).p = Plain.run q (Plan.Mach.run i t).p ∧
      (Plan.Mach.run q (Plan.Mach.run i t)).p.bad = false := fun q hq => run_p_le (j := q) (Plan.Mach.run i t) hbr hq
  have hm' : (Plan.Mach.run (i + r) t).p = Plain.run r (Plan.Mach.run i t).p := by rw [mach_run_add]; exact (hpr r (Nat.le_refl r)).1
  rw [hu, he'] at hm'
  -- `$8178` is not visited before `$90E6`
  have hreg := minv_run hchk rfl rfl (Plan.Mach.run i t) hm0
  have hlt : i + r < jT := by
    apply Nat.lt_of_not_le
    intro hle
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hi)
    have hdr : d ≤ r := by omega
    have hmd := (hreg d (fun q hq => hx _ (by
      rw [(hpr q (by omega)).1, hu]
      exact hne q (by omega)))).1
    have := minv_pc_ne hmd h8178
    rw [← mach_run_add, ← hd] at this
    exact this hjT
  refine ⟨i + r, Nat.le_add_right _ _, Nat.le_of_lt hlt, ?_⟩
  simp only [Hardware.cycles, Hardware.clearCost, hm', hu, InitMemCycles.initMemCyc_4B]
  have : cyc + 33654 - cyc = 33654 := by bv_decide
  rw [this]
  decide

/-- **`Clears`.** Table `T1` has no box at `$8178`: a run from an entry state that reaches the tail has called
`InitializeMemory` with `Y = $4B` before. -/
theorem clears_before (hT1 : checkT1 = true) (t : Plan.Mach δ) (he : Entry t.core) (jT : Nat)
    (hjT : (Plan.Mach.run jT t).p.regs.pc = 0x8178) :
    ∃ i, i ≤ jT ∧ (Plan.Mach.run i t).p.regs.pc = 0x90CC ∧ (Plan.Mach.run i t).p.regs.y = 0x4B := by
  obtain ⟨hchk, hx, hent, h8178, h90⟩ := T1_parts hT1
  have hm0 : MInv rom cT1.protFn G0 t.p.ram tabT1 t := ⟨he.code, inv_of_entry hent (entry_holds he)⟩
  have hreg := minv_run hchk rfl rfl t hm0
  by_cases hex : ∃ i, i ≤ jT ∧ (Plan.Mach.run i t).p.regs.pc = 0x90CC
  · obtain ⟨i, hi, hpc, hmin⟩ := first_hit jT hex
    refine ⟨i, hi, hpc, ?_⟩
    have hm := (hreg i (fun q hq => hx _ (hmin q hq))).1
    obtain ⟨hc, b, hb, hh⟩ := hm
    rw [hpc] at hb
    have := VS.sub_sound (h90 b hb) hh.y
    simpa [single, VS.mem] using this
  · have hm := (hreg jT (fun q hq => hx _ (fun e => hex ⟨q, Nat.le_of_lt hq, e⟩))).1
    exact absurd hjT (minv_pc_ne hm h8178)

/-- The NMI sequence after the tail: the next entry state. -/
theorem exit_of_tail (c : Plan.Core) (hc : Code rom c.p) (hpc : c.p.regs.pc = 0x8057) (hs : c.p.regs.s = 0xFF)
    (hb : c.p.bad = false) :
    let e := enterCore c
    e.p.regs.pc = 0x8082 ∧ e.p.regs.x = c.p.regs.x ∧ e.p.regs.y = c.p.regs.y ∧ e.p.regs.s = 0xFC ∧
      e.p.regs.p = c.p.regs.p ||| 4 ∧ e.p.ram 0x1FF = 0x80 ∧ e.p.ram 0x1FE = 0x57 ∧
      e.p.ram 0x1FD = (c.p.regs.p &&& 0xEF) ||| 0x20 ∧
      (∀ i, i ≠ 0x1FD → i ≠ 0x1FE → i ≠ 0x1FF → e.p.ram i = c.p.ram i) ∧ e.p.prg = c.p.prg ∧ e.p.bad = false := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, v0, v1⟩ := rom_facts
  have h := nmi_8057 c.p hpc hs hb (by rw [code_prg hc _ (by decide)]; exact v0) (by rw [code_prg hc _ (by decide)]; exact v1)
  obtain ⟨e1, -⟩ := enterCore_p c h.2.2.2.2.2.2.2.2.2.2.2
  intro e
  show (enterCore c).p.regs.pc = _ ∧ _
  rw [e1]
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ## The slice -/

/-- The tail's precondition, from a box of `T` at `$8178`. -/
theorem tailPre_of_box {s : Plan.Mach δ} {ram0 : UInt16 → UInt8} {b : Box} (hc : Code rom s.p)
    (hh : Holds cT.protFn G0 ram0 b s.p) (hpc : s.p.regs.pc = 0x8178) (hok : tailBoxOk b = true) : TailPre s := by
  simp only [tailBoxOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, -⟩, -⟩, hfd⟩, hfe⟩, hff⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hok
  have hp := (p32_mem _).mp (cell_mem hc hh (by decide) hfd)
  exact {
    pc := hpc
    s := hh.sp.trans hs
    bad := hh.bad
    i := hh.i
    code := tailCode hc
    r1fd := by simp only [POk] at hp; revert hp; bv_decide
    r1fe := cell_eq hc hh (by decide) hfe
    r1ff := cell_eq hc hh (by decide) hff }

/-- **The frame-41 slice**, from the three table checks. -/
theorem slice_of_checks (hT : checkT = true) (hT1 : checkT1 = true) (hT3 : checkT3 = true)
    (t : Plan.Mach δ) (he : Entry t.core) (k : Nat) (hin : t.Inside k) :
    (Plan.Mach.run k t).p.bad = false ∧ leftRam (Plan.Mach.run k t).p.ram = false ∧ Hardware.RegPc δ t k ∧
    ((Plan.Mach.run k t).p.regs.pc = Plan.idlePC → t.Clears k ∧ Exit (enterCore (Plan.Mach.run k t).core)) := by
  obtain ⟨hchk, hx, h75c, h75f, hent, h8057, htail, h90, hrmw⟩ := T_parts hT
  have hm0 : MInv rom cT.protFn G0 t.p.ram tabT t := ⟨he.code, inv_of_entry hent (entry_holds he)⟩
  have hreg := minv_run hchk rfl rfl t hm0
  -- the region of `T`: before the first visit to `$8178`
  have regT : ∀ j, (∀ i, i < j → (Plan.Mach.run i t).p.regs.pc ≠ 0x8178) →
      MInv rom cT.protFn G0 t.p.ram tabT (Plan.Mach.run j t) ∧
      ∀ i, i < j → ¬ Hardware.Enables t i := by
    intro j hj
    obtain ⟨hm, hc⟩ := hreg j (fun i hi => hx _ (hj i hi))
    exact ⟨hm, fun i hi => not_enables (hc i hi)⟩
  have hlev : t.p.ram 0x75C = 0 := he.level
  have hwor : t.p.ram 0x75F = 0 := he.world
  have notLeft : ∀ s : Plan.Mach δ, MInv rom cT.protFn G0 t.p.ram tabT s → leftRam s.p.ram = false := by
    intro s hm
    have e1 := minv_frame hm _ h75c
    have e2 := minv_frame hm _ h75f
    simp [leftRam, e1, e2, hlev, hwor]
  by_cases hc : ∃ j, j ≤ k ∧ (j < k ∧ (Plan.Mach.run j t).p.regs.pc = 0x8178)
  · -- the run reaches the tail at `jT`
    obtain ⟨jT, -, ⟨hjTk, hjT⟩, hmin⟩ := first_hit k hc
    have hbefore : ∀ i, i < jT → (Plan.Mach.run i t).p.regs.pc ≠ 0x8178 :=
      fun i hi e => hmin i hi ⟨Nat.lt_trans hi hjTk, e⟩
    obtain ⟨hmT, hnoT⟩ := regT jT hbefore
    have hcodeT := hmT.1
    obtain ⟨-, b, hb, hh⟩ := hmT
    rw [hjT] at hb
    have hpre := tailPre_of_box hcodeT hh hjT (htail b hb)
    obtain ⟨hq, p1, p2, p3, p4, p5, c1, c2, c3, c5, s5, x5, y5, pp5⟩ := tail_run _ hpre
    have hrun : ∀ q, Plan.Mach.run (jT + q) t = Plan.Mach.run q (Plan.Mach.run jT t) := fun q => mach_run_add jT q t
    -- the run is inside up to the return
    have hk5 : k ≤ jT + 5 := by
      apply Nat.le_of_not_lt
      intro hlt
      exact hin (jT + 5) hlt (by rw [hrun]; exact p5)
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt hjTk
    have hq5 : q + 1 ≤ 5 := by omega
    rw [show jT + q + 1 = jT + (q + 1) from rfl] at *
    -- RAM is the RAM at `$8178`
    have hram : ∀ d, d ≤ 5 → (Plan.Mach.run (jT + d) t).p.ram = (Plan.Mach.run jT t).p.ram := fun d hd => by
      rw [hrun]; exact (hq d hd).2.1
    have hleft : leftRam (Plan.Mach.run (jT + (q + 1)) t).p.ram = false := by
      rw [hram _ hq5]
      have e1 := hh.frame _ h75c
      have e2 := hh.frame _ h75f
      simp [leftRam, e1, e2, hlev, hwor]
    -- the only `Enables` is the tail's store
    have hen : ∀ j, j < jT + (q + 1) → Hardware.Enables t j → j = jT + 3 := by
      intro j hj hE
      rcases Nat.lt_or_ge j jT with hlt | hge
      · exact absurd hE (hnoT j hlt)
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
        have hd : d < 5 := by omega
        rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl | rfl | rfl
        · exact absurd hE (not_enables (by rw [hrun 1, hrun 0]; exact c1))
        · exact absurd hE (not_enables (by rw [show jT + 1 + 1 = jT + 2 from rfl, hrun 2, hrun 1]; exact Or.inl c2))
        · exact absurd hE (not_enables (by rw [show jT + 2 + 1 = jT + 3 from rfl, hrun 3, hrun 2]; exact Or.inl c3))
        · rfl
        · exact absurd hE (not_enables (by rw [show jT + 4 + 1 = jT + 5 from rfl, hrun 5, hrun 4]; exact Or.inl c5))
    have tailNoRmw : ∀ d, d ≤ 4 → ¬ Hardware.RmwCtrl t (jT + d) := by
      intro d hd
      have hcd : Code rom (Plan.Mach.run (jT + d) t).p := by
        intro a ha; rw [hrun, (hq d (by omega)).2.2]; exact hcodeT a ha
      obtain ⟨r0, -, -, r3, r4, -, r6, -, -, r9, -, -⟩ := rom_facts
      have hm := fun a ha => memAt_rom (t := Plan.Mach.run (jT + d) t) hcd a ha
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl | rfl | rfl
      · exact not_rmw_of_op (by rw [hm _ (by rw [show jT + 0 = jT from rfl, hjT]; decide), show jT + 0 = jT from rfl, hjT, r0]) rfl rfl
      · exact not_rmw_of_op (by rw [hm _ (by rw [hrun, p1]; decide), hrun, p1, r3]) rfl rfl
      · exact not_rmw_of_op (by rw [hm _ (by rw [hrun, p2]; decide), hrun, p2, r4]) rfl rfl
      · exact not_rmw_of_op (by rw [hm _ (by rw [hrun, p3]; decide), hrun, p3, r6]) rfl rfl
      · exact not_rmw_of_op (by rw [hm _ (by rw [hrun, p4]; decide), hrun, p4, r9]) rfl rfl
    refine ⟨by rw [hrun]; exact (hq _ hq5).1, hleft, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · -- `Reg`, clause 1
      intro j _ hj hE
      have := hen j hj hE
      subst this
      refine ⟨by omega, ?_, fun _ => ?_⟩
      · show (Plan.Mach.run (jT + 3 - 3) t).p.regs.pc = _
        rw [Nat.add_sub_cancel]; exact hjT
      · show (Plan.Mach.run (jT + 3 + 2) t).p.regs.pc = _
        rw [show jT + 3 + 2 = jT + 5 from rfl, hrun]; exact p5
    · -- `Reg`, clause 2
      intro i j hij hj hcc hE
      have := hen j hj hE
      subst this
      obtain ⟨hpci, hyi⟩ := hcc
      have hiT : i < jT := by
        apply Nat.lt_of_not_le
        intro hle
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
        have hpci' : (Plan.Mach.run (jT + d) t).p.regs.pc = 0x90CC := hpci
        rw [hrun] at hpci'
        rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
        · rw [show Plan.Mach.run 0 (Plan.Mach.run jT t) = Plan.Mach.run jT t from rfl, hjT] at hpci'; cases hpci'
        · rw [p1] at hpci'; cases hpci'
        · rw [p2] at hpci'; cases hpci'
      obtain ⟨hmi, -⟩ := regT i (fun i' hi' => hbefore i' (Nat.lt_trans hi' hiT))
      have hcodei := hmi.1
      obtain ⟨-, bi, hbi, hhi⟩ := hmi
      have hpci' : (Plan.Mach.run i t).p.regs.pc = 0x90CC := hpci
      rw [hpci'] at hbi
      have hle := h90 bi hbi (by have := hhi.y; rw [hyi] at this; exact this)
      have hm3 : MInv rom cT3.protFn G0 (Plan.Mach.run i t).p.ram tabT3 (Plan.Mach.run i t) :=
        ⟨hcodei, inv_of_entry (T3_parts hT3).2.2.1 (by
          have := holds_le hle hhi
          exact { this with frame := fun _ _ => rfl })⟩
      obtain ⟨m, him, hmj, hcost⟩ := clear_cost hT3 t i jT hiT hm3 hpci' hyi hjT
      exact ⟨m, him, by omega, hcost⟩
    · -- `Reg`, clause 3
      intro j hj
      rcases Nat.lt_or_ge j jT with hlt | hge
      · obtain ⟨hmj, -⟩ := regT j (fun i' hi' => hbefore i' (Nat.lt_trans hi' hlt))
        obtain ⟨hcj, bj, hbj, hhj⟩ := hmj
        exact not_rmw_of_box hcj hhj (allBoxes_at hrmw hbj)
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
        exact tailNoRmw d (by omega)
    · -- `InRom`
      intro j hj
      show 0x8000 ≤ (Plan.Mach.run j t).p.regs.pc
      rcases Nat.lt_or_ge j jT with hlt | hge
      · obtain ⟨hmj, -⟩ := regT j (fun i' hi' => hbefore i' (Nat.lt_trans hi' hlt))
        obtain ⟨-, bj, hbj, hhj⟩ := hmj
        exact pc_of_box hhj (allBoxes_at hrmw hbj)
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
        rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl | rfl | rfl
        · rw [show jT + 0 = jT from rfl, hjT]; decide
        · rw [hrun, p1]; decide
        · rw [hrun, p2]; decide
        · rw [hrun, p3]; decide
        · rw [hrun, p4]; decide
    · -- the return
      intro hret
      have hq4 : q = 4 := by
        rw [hrun] at hret
        rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4) with rfl | rfl | rfl | rfl | rfl
        · rw [p1] at hret; cases hret
        · rw [p2] at hret; cases hret
        · rw [p3] at hret; cases hret
        · rw [p4] at hret; cases hret
        · rfl
      subst hq4
      obtain ⟨i0, hi0, hpc0, hy0⟩ := clears_before hT1 t he jT hjT
      refine ⟨⟨i0, by omega, hpc0, hy0⟩, ?_⟩
      -- the next entry state
      have hw := hq 5 (Nat.le_refl 5)
      rw [← hrun] at hw p5 s5 x5 y5 pp5
      have hcw : Code rom (Plan.Mach.run (jT + 5) t).p := by
        intro a ha; rw [hw.2.2]; exact hcodeT a ha
      obtain ⟨e1, ex, ey, es, ep, eff, efe, efd, eram, eprg, ebad⟩ :=
        exit_of_tail (Plan.Mach.run (jT + 5) t).core hcw p5 s5 hw.1
      have ex' : (enterCore (Plan.Mach.run (jT + 5) t).core).p.regs.x = (Plan.Mach.run (jT + 5) t).p.regs.x := ex
      have ey' : (enterCore (Plan.Mach.run (jT + 5) t).core).p.regs.y = (Plan.Mach.run (jT + 5) t).p.regs.y := ey
      have ep' : (enterCore (Plan.Mach.run (jT + 5) t).core).p.regs.p = (Plan.Mach.run (jT + 5) t).p.regs.p ||| 4 := ep
      have efd' : (enterCore (Plan.Mach.run (jT + 5) t).core).p.ram 0x1FD =
          ((Plan.Mach.run (jT + 5) t).p.regs.p &&& 0xEF) ||| 0x20 := efd
      have eram' : ∀ i, i ≠ 0x1FD → i ≠ 0x1FE → i ≠ 0x1FF →
          (enterCore (Plan.Mach.run (jT + 5) t).core).p.ram i = (Plan.Mach.run (jT + 5) t).p.ram i := eram
      have eprg' : (enterCore (Plan.Mach.run (jT + 5) t).core).p.prg = (Plan.Mach.run (jT + 5) t).p.prg := eprg
      show Exit (enterCore (Plan.Mach.run (jT + 5) t).core)
      simp only [tailBoxOk, Bool.and_eq_true, beq_iff_eq] at htail
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hbx⟩, hby⟩, hfd⟩, -⟩, -⟩, h770⟩, h772⟩, h773⟩, h774⟩, h776⟩, h7a0⟩, h778⟩ := htail b hb
      have r1fd := (p32_mem _).mp (cell_mem hcodeT hh (by decide) hfd)
      have cellE : ∀ a, a < 0x800 → a ≠ 0x1FD → a ≠ 0x1FE → a ≠ 0x1FF →
          (enterCore (Plan.Mach.run (jT + 5) t).core).p.ram a = (Plan.Mach.run jT t).p.ram a := by
        intro a _ h1 h2 h3
        rw [eram' a h1 h2 h3]; exact congrFun hw.2.1 a
      have v := fun a ha h1 h2 h3 {w : UInt8} (hs : (readVS rom G0 b a).sub (single w) = true) =>
        (cellE a ha h1 h2 h3).trans (cell_eq hcodeT hh ha hs)
      have pk := pok_exit _ r1fd
      exact {
        code := by intro a ha; rw [eprg']; exact hcw a ha
        bad := ebad
        pc := e1
        sp := es
        pFlags := by rw [ep', pp5]; exact pk.1
        stackP := by rw [efd', pp5]; exact pk.2
        retLo := efe
        retHi := eff
        mode := v _ (by decide) (by decide) (by decide) (by decide) h770
        pause := v _ (by decide) (by decide) (by decide) (by decide) h776
        level := by
          rw [cellE _ (by decide) (by decide) (by decide) (by decide), hh.frame _ h75c]; exact hlev
        world := by
          rw [cellE _ (by decide) (by decide) (by decide) (by decide), hh.frame _ h75f]; exact hwor
        task := v _ (by decide) (by decide) (by decide) (by decide) h772
        x := by rw [ex', x5]; have := VS.sub_sound hbx hh.x; simpa [single, VS.mem] using this
        y := by rw [ey', y5]; have := VS.sub_sound hby hh.y; simpa [single, VS.mem] using this
        vramCtrl := v _ (by decide) (by decide) (by decide) (by decide) h773
        screenTask := v _ (by decide) (by decide) (by decide) (by decide) h774
        timer := v _ (by decide) (by decide) (by decide) (by decide) h7a0
        ctrlMirror := by
          rw [cellE _ (by decide) (by decide) (by decide) (by decide)]
          exact below80_lt _ (cell_mem hcodeT hh (by decide) h778) }
  · -- the run stays before the tail
    have hA : ∀ i, i < k → (Plan.Mach.run i t).p.regs.pc ≠ 0x8178 :=
      fun i hi e => hc ⟨i, Nat.le_of_lt hi, hi, e⟩
    obtain ⟨hm, hno⟩ := regT k hA
    refine ⟨minv_bad hm, notLeft _ hm, ⟨⟨fun j _ hj hE => absurd hE (hno j hj),
      fun _ j _ hj _ hE => absurd hE (hno j hj), fun j hj => ?_⟩, fun j hj => ?_⟩, fun hret => ?_⟩
    · obtain ⟨hmj, -⟩ := regT j (fun i' hi' => hA i' (Nat.lt_trans hi' hj))
      obtain ⟨hcj, bj, hbj, hhj⟩ := hmj
      exact not_rmw_of_box hcj hhj (allBoxes_at hrmw hbj)
    · obtain ⟨hmj, -⟩ := regT j (fun i' hi' => hA i' (Nat.lt_trans hi' hj))
      obtain ⟨-, bj, hbj, hhj⟩ := hmj
      exact pc_of_box hhj (allBoxes_at hrmw hbj)
    exact absurd hret (minv_pc_ne hm h8057)

end Smb.Slice
