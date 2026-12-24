import Smb.Nes

/-!
# What the PPU side of a bus cycle leaves alone

`kp s` is the part of an NES state the CPU-side simulation (`Smb.Hardware.Tape`) relates: RAM,
ROM, PPU register 0 and the sprite-DMA latch. The PPU's events, the register reads and the
cycle boundaries keep it; a register write keeps it except `ctrl`. `dead = 0` (the PPU has
passed its first pre-render line, after which writes to `$2000` take effect) is kept by
everything.

No assumption about PPU state or the `unmodelled` flag is made anywhere in this file.
-/
namespace Smb.Hardware.Keep
open Smb NES
set_option maxRecDepth 20000

/-- RAM, ROM, PPU register 0, and the sprite-DMA latch. -/
def kp (s : NES) : Regs × ByteArray × ByteArray × UInt8 × Bool × UInt8 :=
  (Bus.regs s, s.ram, s.prg, s.ctrl, s.dmaPending, s.dmaPage)

theorem kp_f {s s' : NES} (h : kp s' = kp s) : s'.ram = s.ram ∧ s'.prg = s.prg ∧ s'.ctrl = s.ctrl ∧
    s'.dmaPending = s.dmaPending ∧ s'.dmaPage = s.dmaPage := by
  simp only [kp, Prod.mk.injEq] at h
  exact h.2

theorem kp_regs {s s' : NES} (h : kp s' = kp s) : Bus.regs s' = Bus.regs s := by
  simp only [kp, Prod.mk.injEq] at h
  exact h.1

/-- `dead = 0` is kept. -/
def DK (s s' : NES) : Prop := s.dead = 0 → s'.dead = 0

theorem dk_refl (s : NES) : DK s s := id
theorem dk_trans {a b c : NES} (h1 : DK a b) (h2 : DK b c) : DK a c := fun h => h2 (h1 h)

theorem sched_go (n : Nat) (y : NES) : kp (sched.go n y) = kp y ∧ (sched.go n y).dead = y.dead := by
  induction n generalizing y with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [sched.go]
    split
    · exact ⟨rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl⟩
      · exact ih _

theorem sched (y : NES) : kp (NES.sched y) = kp y ∧ (NES.sched y).dead = y.dead := by
  have := sched_go 9 y
  simp only [NES.sched, kp] at this ⊢
  exact this

theorem fetchSprite0 (s : NES) : kp (NES.fetchSprite0 s) = kp s ∧ (NES.fetchSprite0 s).dead = s.dead := by
  unfold NES.fetchSprite0; dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem fetchSprite0_f (s : NES) : (NES.fetchSprite0 s).ram = s.ram ∧ (NES.fetchSprite0 s).prg = s.prg ∧
    (NES.fetchSprite0 s).ctrl = s.ctrl ∧ (NES.fetchSprite0 s).dmaPending = s.dmaPending ∧
    (NES.fetchSprite0 s).dmaPage = s.dmaPage ∧ (NES.fetchSprite0 s).dead = s.dead ∧
    (NES.fetchSprite0 s).pc = s.pc ∧ (NES.fetchSprite0 s).a = s.a ∧ (NES.fetchSprite0 s).x = s.x ∧
    (NES.fetchSprite0 s).y = s.y ∧ (NES.fetchSprite0 s).s = s.s ∧ (NES.fetchSprite0 s).p = s.p := by
  unfold NES.fetchSprite0; dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sched_kp (y : NES) : kp (NES.sched y) = kp y := (sched y).1
theorem sched_dead (y : NES) : (NES.sched y).dead = y.dead := (sched y).2

theorem handleEv_kp (s : NES) : kp (NES.handleEv s) = kp s := by
  unfold NES.handleEv; dsimp only
  repeat' split
  all_goals (try rw [sched_kp])
  all_goals simp only [kp, Bus.regs, fetchSprite0_f]

theorem handleEv_dead (s : NES) : (NES.handleEv s).dead = s.dead ∨ (NES.handleEv s).dead = 0 := by
  unfold NES.handleEv; dsimp only
  repeat' split
  all_goals (try rw [sched_dead])
  all_goals simp only [fetchSprite0_f, true_or, or_true]

theorem handleEv (s : NES) : kp (NES.handleEv s) = kp s ∧ DK s (NES.handleEv s) :=
  ⟨handleEv_kp s, fun h => by rcases handleEv_dead s with e | e <;> rw [e] <;> first | exact h | rfl⟩

theorem ppuEvents_go (n : Nat) (s : NES) : kp (ppuEvents.go n s) = kp s ∧ DK s (ppuEvents.go n s) := by
  induction n generalizing s with
  | zero => exact ⟨rfl, id⟩
  | succ n ih =>
    simp only [ppuEvents.go]
    split
    · have h1 := handleEv s
      have h2 := ih (NES.handleEv s)
      exact ⟨h2.1.trans h1.1, dk_trans h1.2 h2.2⟩
    · exact ⟨rfl, id⟩

theorem advancePpu (s : NES) (d : UInt32) : kp (NES.advancePpu s d) = kp s ∧ DK s (NES.advancePpu s d) := by
  simp only [NES.advancePpu, ppuEvents]
  split
  · exact ppuEvents_go 64 _
  · exact ⟨rfl, id⟩

theorem beginCycle (s : NES) : kp (NES.beginCycle s) = kp s ∧ DK s (NES.beginCycle s) := by
  unfold NES.beginCycle; dsimp only
  split
  · exact advancePpu _ _
  · exact advancePpu _ _

theorem endCycle (s : NES) : kp (NES.endCycle s) = kp s ∧ DK s (NES.endCycle s) := by
  unfold NES.endCycle; dsimp only
  have h1 := advancePpu s 1
  have h2 := advancePpu { NES.advancePpu s 1 with
    nmiPolled := (NES.advancePpu s 1).nmiPending,
    nmiPending := (NES.advancePpu s 1).nmiPending ||
      ((NES.advancePpu s 1).vbl && (NES.advancePpu s 1).ctrl &&& 0x80 != 0 && !(NES.advancePpu s 1).nmiLine),
    nmiLine := (NES.advancePpu s 1).vbl && (NES.advancePpu s 1).ctrl &&& 0x80 != 0 } 1
  exact ⟨h2.1.trans h1.1, fun h => h2.2 (h1.2 h)⟩

theorem tickS (s : NES) : kp (NES.tickS s) = kp s ∧ DK s (NES.tickS s) := by
  have h1 := beginCycle s
  have h2 := endCycle (NES.beginCycle s)
  exact ⟨h2.1.trans h1.1, dk_trans h1.2 h2.2⟩

theorem ppuRegRead (s : NES) (a : UInt16) : kp (NES.ppuRegRead s a).2 = kp s ∧ (NES.ppuRegRead s a).2.dead = s.dead := by
  unfold NES.ppuRegRead ioDecay; dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem ppuMemWrite (x : NES) (a : UInt16) (b : UInt8) :
    kp (NES.ppuMemWrite x a b) = kp x ∧ (NES.ppuMemWrite x a b).dead = x.dead := by
  unfold NES.ppuMemWrite setNt setPal
  dsimp only
  repeat' first | exact ⟨rfl, rfl⟩ | split

theorem sched_f (y : NES) : (NES.sched y).ram = y.ram ∧ (NES.sched y).prg = y.prg ∧
    (NES.sched y).ctrl = y.ctrl ∧ (NES.sched y).dmaPending = y.dmaPending ∧
    (NES.sched y).dmaPage = y.dmaPage ∧ (NES.sched y).dead = y.dead := by
  have := sched y
  have k := kp_f this.1
  exact ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2, this.2⟩

theorem ppuMemWrite_f (y : NES) (a : UInt16) (b : UInt8) : (NES.ppuMemWrite y a b).ram = y.ram ∧
    (NES.ppuMemWrite y a b).prg = y.prg ∧
    (NES.ppuMemWrite y a b).ctrl = y.ctrl ∧ (NES.ppuMemWrite y a b).dmaPending = y.dmaPending ∧
    (NES.ppuMemWrite y a b).dmaPage = y.dmaPage ∧ (NES.ppuMemWrite y a b).dead = y.dead := by
  have := ppuMemWrite y a b
  have k := kp_f this.1
  exact ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2, this.2⟩

theorem ppuRegWrite_ram (y : NES) (a : UInt16) (b : UInt8) : (NES.ppuRegWrite y a b).ram = y.ram := by
  unfold NES.ppuRegWrite
  simp only [apply_ite NES.ram, (sched_f _).1, (ppuMemWrite_f _ _ _).1, setOam, ite_self]

theorem ppuRegWrite_prg (y : NES) (a : UInt16) (b : UInt8) : (NES.ppuRegWrite y a b).prg = y.prg := by
  unfold NES.ppuRegWrite
  simp only [apply_ite NES.prg, (sched_f _).2.1, (ppuMemWrite_f _ _ _).2.1, setOam, ite_self]

theorem ppuRegWrite_dmaPending (y : NES) (a : UInt16) (b : UInt8) :
    (NES.ppuRegWrite y a b).dmaPending = y.dmaPending := by
  unfold NES.ppuRegWrite
  simp only [apply_ite NES.dmaPending, (sched_f _).2.2.2.1, (ppuMemWrite_f _ _ _).2.2.2.1, setOam, ite_self]

theorem ppuRegWrite_dmaPage (y : NES) (a : UInt16) (b : UInt8) :
    (NES.ppuRegWrite y a b).dmaPage = y.dmaPage := by
  unfold NES.ppuRegWrite
  simp only [apply_ite NES.dmaPage, (sched_f _).2.2.2.2.1, (ppuMemWrite_f _ _ _).2.2.2.2.1, setOam, ite_self]

theorem ppuRegWrite_dead (y : NES) (a : UInt16) (b : UInt8) :
    (NES.ppuRegWrite y a b).dead = y.dead := by
  unfold NES.ppuRegWrite
  simp only [apply_ite NES.dead, (sched_f _).2.2.2.2.2, (ppuMemWrite_f _ _ _).2.2.2.2.2, setOam, ite_self]

/-- Once the PPU is past its first pre-render line, a write to register 0 sets `ctrl`, and no
other register write changes it. -/
theorem ppuRegWrite_ctrl (y : NES) (a : UInt16) (b : UInt8) (hd : y.dead = 0) :
    (NES.ppuRegWrite y a b).ctrl = if a &&& 7 = 0 then b else y.ctrl := by
  unfold NES.ppuRegWrite
  simp only [hd, apply_ite NES.ctrl, (sched_f _).2.2.1, (ppuMemWrite_f _ _ _).2.2.1, setOam, ite_self]
  by_cases h : a &&& 7 = 0 <;> simp [h]


/-- A write to a PPU register other than register 0 keeps `ctrl`. -/
theorem ppuRegWrite_ctrl_ne (y : NES) (a : UInt16) (b : UInt8) (h : a &&& 7 ≠ 0) :
    (NES.ppuRegWrite y a b).ctrl = y.ctrl := by
  have h' : (a &&& 7 == 0) = false := by simpa using h
  unfold NES.ppuRegWrite
  simp only [h', apply_ite NES.ctrl, (sched_f _).2.2.1, (ppuMemWrite_f _ _ _).2.2.1, setOam, ite_self,
    Bool.false_eq_true, ↓reduceIte]

theorem sched_regs (y : NES) : Bus.regs (NES.sched y) = Bus.regs y := kp_regs (sched y).1
theorem ppuMemWrite_regs (y : NES) (a : UInt16) (b : UInt8) : Bus.regs (NES.ppuMemWrite y a b) = Bus.regs y :=
  kp_regs (ppuMemWrite y a b).1

theorem ppuMemWrite_rf (y : NES) (a : UInt16) (b : UInt8) :
    (NES.ppuMemWrite y a b).pc = y.pc ∧ (NES.ppuMemWrite y a b).a = y.a ∧
    (NES.ppuMemWrite y a b).x = y.x ∧ (NES.ppuMemWrite y a b).y = y.y ∧
    (NES.ppuMemWrite y a b).s = y.s ∧ (NES.ppuMemWrite y a b).p = y.p := by
  have h := ppuMemWrite_regs y a b
  simp only [Bus.regs, Regs.mk.injEq] at h
  exact h

theorem ppuRegWrite_regs (y : NES) (a : UInt16) (b : UInt8) : Bus.regs (NES.ppuRegWrite y a b) = Bus.regs y := by
  unfold NES.ppuRegWrite
  simp only [apply_ite (Bus.regs (σ := NES)), sched_regs, setOam]
  simp only [Bus.regs, apply_ite NES.pc, apply_ite NES.a, apply_ite NES.x, apply_ite NES.y,
    apply_ite NES.s, apply_ite NES.p]
  simp only [(ppuMemWrite_rf _ _ _).1, (ppuMemWrite_rf _ _ _).2.1, (ppuMemWrite_rf _ _ _).2.2.1,
    (ppuMemWrite_rf _ _ _).2.2.2.1, (ppuMemWrite_rf _ _ _).2.2.2.2.1, (ppuMemWrite_rf _ _ _).2.2.2.2.2,
    ite_self]

end Smb.Hardware.Keep
