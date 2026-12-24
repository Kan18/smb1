import Smb.Plan.Interface

/-!
# `Reg`: what the NES-side proof needs from one handler run

`Reg δ t k` is a property of the first `k` instructions of a handler run on `Mach δ`, for any
device. `Simulates` has to prove it on every clean prefix of a run from a state `Ok` accepts;
`Hardware` uses it with `δ = NES`.

It has three clauses. They speak only about the program counter, `Y`, the cycle counter `p.cyc`
and the machine's copy of PPU register 0 (`ctrl`), at instruction boundaries of the run.

1. **NMIs stay off until the tail.** After the handler's first five instructions
   (`$8082`: `lda $0778; and #$7F; sta $0778; and #$7E; sta $2000`, which leave bit 7 of `ctrl`
   clear), the only instruction that turns bit 7 of `ctrl` on is the store four instructions
   after the tail's `lda $2002` at `$8178` (`lda $2002; pla; ora #$80; sta $2000; rti`), and the
   instruction after that store, if it is part of the prefix, returns to the idle loop.
2. **The area clear swallows a vertical blank.** If the run passes `$90CC` with `Y = $4B` (the
   call `InitializeArea` makes to `InitializeMemory`) and later reaches that enabling store, then
   at least 30,000 cycles of `p.cyc` pass between the call and some instruction at or before the
   tail's `lda $2002`. The call alone takes 33,654. A frame is 29,781 cycles at most, which is what
   the NES side needs; the margin is for the exact position of the read within its cycle.

3. **No read-modify-write of PPU register 0** anywhere in the run: the dummy
   write of such an instruction can raise an NMI edge that boundaries do not show.

The first five instructions are not part of `Reg`: they are fixed code that the NES side runs
itself.
-/
namespace Smb.Hardware
open Smb.Plan

variable {δ : Type} [Device δ]

/-- The program counter before instruction `j` of the run from `t`. -/
def pcAt (t : Mach δ) (j : Nat) : UInt16 := (Mach.run j t).p.regs.pc

/-- NMIs are enabled (bit 7 of the copy of PPU register 0) after the first `j` instructions. -/
def nmiOn (t : Mach δ) (j : Nat) : Bool := (Mach.run j t).ctrl &&& 0x80 != 0

/-- Instruction `j` turns NMIs on. -/
def Enables (t : Mach δ) (j : Nat) : Prop := nmiOn t j = false ∧ nmiOn t (j + 1) = true

/-- Instruction `j` is the tail's store to `$2000`: three instructions earlier the run was at the
tail's `lda $2002` (`$8178`), and if the prefix of `k` instructions goes on past the `rti` after
the store, that `rti` returned to the idle loop. -/
def TailStore (t : Mach δ) (k j : Nat) : Prop :=
  3 ≤ j ∧ pcAt t (j - 3) = 0x8178 ∧ (j + 1 < k → pcAt t (j + 2) = idlePC)

/-- The area clear's call: `InitializeMemory` at `$90CC` entered with `Y = $4B`. -/
def ClearCall (t : Mach δ) (j : Nat) : Prop := pcAt t j = 0x90CC ∧ (Mach.run j t).p.regs.y = 0x4B

/-- Cycles of `p.cyc` from instruction `i` to instruction `j` of the run, modulo `2^64`. -/
def cycles (t : Mach δ) (i j : Nat) : Nat := ((Mach.run j t).p.cyc - (Mach.run i t).p.cyc).toNat

/-- The cycle count the NES side needs between the area clear's call and the tail's read. -/
def clearCost : Nat := 30000

/-- The byte at `a` as the CPU would read it, RAM or ROM. -/
def memAt (t : Mach δ) (a : UInt16) : UInt8 := Plain.memRead t.p.ram t.p.prg a

/-- The absolute and absolute-X read-modify-write opcodes (ASL, ROL, LSR, ROR, DEC, INC). -/
def rmwAbs (op : UInt8) : Bool :=
  op == 0x0E || op == 0x2E || op == 0x4E || op == 0x6E || op == 0xCE || op == 0xEE
def rmwAbsX (op : UInt8) : Bool :=
  op == 0x1E || op == 0x3E || op == 0x5E || op == 0x7E || op == 0xDE || op == 0xFE

/-- Instruction `j` is a read-modify-write of PPU register 0 (or a mirror). Its dummy write
stores the value it read, which on the NES is the PPU's open bus and may have bit 7 set: an NMI
edge in the middle of the instruction that no instruction boundary shows. -/
def RmwCtrl (t : Mach δ) (j : Nat) : Prop :=
  let s := Mach.run j t
  let pc := s.p.regs.pc
  let op := memAt s pc
  let base := (memAt s (pc + 1)).toUInt16 ||| ((memAt s (pc + 2)).toUInt16 <<< 8)
  (rmwAbs op = true ∧ Mach.isCtrl base = true) ∨
  (rmwAbsX op = true ∧ Mach.isCtrl (base + s.p.regs.x.toUInt16) = true)

/-- **`Reg`.** See the module header. -/
def Reg : RunPred := fun _ _ t k =>
  (∀ j, 5 ≤ j → j < k → Enables t j → TailStore t k j) ∧
  (∀ i j, i < j → j < k → ClearCall t i → Enables t j →
    ∃ m, i ≤ m ∧ m + 3 ≤ j ∧ clearCost ≤ cycles t i m) ∧
  (∀ j, j < k → ¬ RmwCtrl t j)

end Smb.Hardware
