import Smb.Nes
import Std.Tactic.BVDecide

/-!
# How the NES counts CPU cycles

`cyc` changes only in `beginCycle`, by one. A read, a write and an idle cycle each add one; a read
that finds a sprite DMA pending adds 514 or 515 (the halt, the alignment cycle if any, and 256
read/write pairs, then the read itself). Nothing else changes `cyc`.
-/
namespace Smb.Hardware.NesCyc
open Smb NES
set_option maxRecDepth 20000

theorem sched_go (n : Nat) (y : NES) : (sched.go n y).cyc = y.cyc := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    simp only [sched.go]
    split
    · rfl
    · split
      · rfl
      · exact ih _

theorem sched (y : NES) : (NES.sched y).cyc = y.cyc := by
  simp only [NES.sched]; exact sched_go _ _

theorem fetchSprite0 (s : NES) : (NES.fetchSprite0 s).cyc = s.cyc := by
  unfold NES.fetchSprite0; dsimp only
  repeat' split
  all_goals rfl

theorem handleEv (s : NES) : (NES.handleEv s).cyc = s.cyc := by
  unfold NES.handleEv; dsimp only
  repeat' split
  all_goals (try rw [sched])
  all_goals (try rw [fetchSprite0])
  all_goals rfl

theorem ppuEvents_go (n : Nat) (s : NES) : (ppuEvents.go n s).cyc = s.cyc := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [ppuEvents.go]
    split
    · rw [ih, handleEv]
    · rfl

theorem advancePpu (s : NES) (d : UInt32) : (NES.advancePpu s d).cyc = s.cyc := by
  simp only [NES.advancePpu, ppuEvents]
  split
  · exact ppuEvents_go 64 _
  · rfl

theorem beginCycle (s : NES) : (NES.beginCycle s).cyc = s.cyc + 1 := by
  unfold NES.beginCycle; dsimp only
  split
  · rw [advancePpu]
  · rw [advancePpu]

theorem endCycle (s : NES) : (NES.endCycle s).cyc = s.cyc := by
  unfold NES.endCycle; dsimp only
  rw [advancePpu]; show (NES.advancePpu s 1).cyc = s.cyc; rw [advancePpu]

theorem tickS (s : NES) : (NES.tickS s).cyc = s.cyc + 1 := by
  unfold NES.tickS; rw [endCycle, beginCycle]

theorem ppuRegRead (s : NES) (a : UInt16) : (NES.ppuRegRead s a).2.cyc = s.cyc := by
  unfold NES.ppuRegRead ioDecay; dsimp only
  split <;> rfl

theorem ppuMemWrite (x : NES) (a : UInt16) (b : UInt8) : (NES.ppuMemWrite x a b).cyc = x.cyc := by
  unfold NES.ppuMemWrite setNt setPal
  dsimp only
  repeat' first | rfl | split

theorem ppuRegWrite (y : NES) (a : UInt16) (b : UInt8) : (NES.ppuRegWrite y a b).cyc = y.cyc := by
  unfold NES.ppuRegWrite
  simp only [apply_ite NES.cyc, sched, ppuMemWrite, setOam, ite_self]

theorem readCycle (s : NES) (a : UInt16) : (NES.readCycle s a).2.cyc = s.cyc + 1 := by
  unfold NES.readCycle; dsimp only
  have hb := beginCycle s
  generalize NES.beginCycle s = t at hb
  split <;> simp only [endCycle, apply_ite Prod.snd, apply_ite NES.cyc, ppuRegRead, ite_self, hb]

/-- `2 n`, as `UInt64`. -/
def two : Nat → UInt64
  | 0 => 0
  | n + 1 => two n + 2

theorem oamDma_go (n : Nat) (i : UInt16) (s : NES) : (oamDma.go n i s).cyc = s.cyc + two n := by
  induction n generalizing i s with
  | zero => simp [oamDma.go, two]
  | succ n ih =>
    simp only [oamDma.go]
    rw [ih]
    show (NES.endCycle _).cyc + _ = _
    rw [endCycle]
    show (NES.ppuRegWrite _ _ _).cyc + _ = _
    rw [ppuRegWrite, beginCycle, readCycle, two]
    generalize two n = k
    bv_decide

theorem two_256 : two 256 = 512 := by decide

theorem oamDma (s : NES) (h : UInt16) :
    (NES.oamDma s h).cyc = s.cyc + 513 ∨ (NES.oamDma s h).cyc = s.cyc + 514 := by
  unfold NES.oamDma; dsimp only
  rw [oamDma_go, two_256]
  split
  · right; rw [readCycle, readCycle]; show s.cyc + 1 + 1 + 512 = _; bv_decide
  · left; rw [readCycle]; show s.cyc + 1 + 512 = _; bv_decide

theorem rdS (s : NES) (a : UInt16) :
    (NES.rdS s a).2.cyc = s.cyc + 1 ∨ (NES.rdS s a).2.cyc = s.cyc + 514 ∨ (NES.rdS s a).2.cyc = s.cyc + 515 := by
  unfold NES.rdS
  rw [readCycle]
  split
  · rcases oamDma s a with h | h <;> rw [h]
    · right; left; bv_decide
    · right; right; bv_decide
  · left; rfl

theorem wrS (s : NES) (a : UInt16) (b : UInt8) : (NES.wrS s a b).cyc = s.cyc + 1 := by
  unfold NES.wrS; dsimp only
  rw [endCycle]
  repeat' split
  all_goals (try rw [ppuRegWrite])
  all_goals (try simp only [setRam])
  all_goals (try rw [beginCycle])

end Smb.Hardware.NesCyc
