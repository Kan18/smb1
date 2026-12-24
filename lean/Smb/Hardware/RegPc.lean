import Smb.Hardware.Reg

/-!
# `RegPc`: `Reg` and every instruction starts in ROM

`InRom t k`: each of the first `k` instructions of the run starts at an address in ROM
(`$8000` up). Why it is asked: the operand bytes of an instruction are read through the bus; outside RAM and
ROM they are I/O, so `RmwCtrl`'s `memAt` does not describe them, and `Reg` clause 3 does not
rule out a read-modify-write of PPU register 0 there. From `$8000` up, `pc + 1` and `pc + 2`
are in ROM or wrap to RAM `$0000`/`$0001`, where `memAt` is what the CPU reads.

It is discharged like clause 3: one pass over a box table, each box's PC at or above
`$8000`.
-/
namespace Smb.Hardware
open Smb.Plan

/-- Every one of the first `k` instructions of the run starts in ROM. -/
def InRom : RunPred := fun _ _ t k => ∀ j, j < k → 0x8000 ≤ pcAt t j

/-- `Reg`, and every instruction starts in ROM. -/
def RegPc : RunPred := fun δ _ t k => Reg δ t k ∧ InRom δ t k

end Smb.Hardware
