import Smb.Plain
import Smb.Nes

/-!
# The CPU-and-RAM machine with an arbitrary device

`Mach δ` is the 6502 with 2 KB of RAM and the cartridge ROM, like `Plain`, joined to a *device*
`δ` that answers every access outside RAM and ROM: the PPU, the APU, the controllers. Nothing
is assumed about the device. A theorem about `Mach δ` for every `δ` therefore holds whatever the
PPU returns and whatever the controllers hold.

Two instances matter.

* `δ = NES`. The device is the whole NES model, stepped cycle for cycle (`Smb.Plan.Interface`).
  The machine's registers and RAM then stay equal to the NES's own, as long as no NMI is taken.
* `δ = Unit`. A device that returns zero. Used where the device cannot matter, such as the NMI
  entry sequence (`enterCore`).

The CPU side is a `Plain` state plus the last byte the CPU wrote to PPU register 0, which
decides whether NMIs are enabled. `Plain.bad` is reused as the fault flag. It is set by the
CPU-side guards of the NES model and by nothing else:

* an unsupported opcode, or an instruction that leaves the I flag clear (both through
  `Bus.unsupported`, from the shared CPU code);
* a read of `$4015`;
* a write to `$4015` that enables the DMC channel;
* a write of `$40` to `$4014`, which would make sprite DMA read `$4015`.

Unlike `Plain`, an access to a register is not a fault. On RAM and ROM the two machines agree.
-/
namespace Smb.Plan

/-- Everything outside the CPU, RAM and ROM. It sees every bus cycle, so that a device with its
own clock stays in step, and supplies the value of every read outside RAM and ROM. -/
class Device (δ : Type) where
  read : δ → UInt16 → UInt8 × δ
  write : δ → UInt16 → UInt8 → δ
  idle : δ → δ

instance : Device Unit where
  read _ _ := (0, ())
  write _ _ _ := ()
  idle _ := ()

/-- The NES as a device: it sees every bus cycle and runs its own clock. -/
instance : Device NES where
  read := NES.rdS
  write := NES.wrS
  idle := NES.tickS

structure Mach (δ : Type) where
  p : Plain
  /-- The last byte written to PPU register 0 (`$2000` and its mirrors). Bit 7 enables NMIs. -/
  ctrl : UInt8
  dev : δ

/-- The CPU side of a machine: what `Ok`, `view` and the game model may look at. -/
structure Core where
  p : Plain
  ctrl : UInt8

namespace Mach
variable {δ : Type} [Device δ]

def core (t : Mach δ) : Core := ⟨t.p, t.ctrl⟩

/-- PPU register 0, at `$2000` and every eighth address up to `$3FFF`. -/
def isCtrl (a : UInt16) : Bool := 0x2000 ≤ a && a < 0x4000 && a &&& 7 == 0

def read (t : Mach δ) (a : UInt16) : UInt8 × Mach δ :=
  let (r, d) := Device.read t.dev a
  (bif Plain.readable a then Plain.memRead t.p.ram t.p.prg a else r,
   { t with dev := d, p := { t.p with cyc := t.p.cyc + 1, bad := t.p.bad || a == 0x4015 } })

def write (t : Mach δ) (a : UInt16) (b : UInt8) : Mach δ :=
  { t with
    dev := Device.write t.dev a b
    ctrl := bif isCtrl a then b else t.ctrl
    p := { t.p with
      cyc := t.p.cyc + 1
      ram := fun i => bif Plain.inRam a && i == a &&& 0x7FF then b else t.p.ram i
      bad := t.p.bad || (a == 0x4015 && b &&& 0x10 != 0) || (a == 0x4014 && b == 0x40) } }

instance : Bus (Mach δ) where
  regs t := t.p.regs
  setRegs t r := { t with p := { t.p with regs := r } }
  read := read
  write := write
  idle t := { t with dev := Device.idle t.dev, p := { t.p with cyc := t.p.cyc + 1 } }
  unsupported t := { t with p := { t.p with bad := true } }
  nmiPending _ := false
  clearNmiPending t := t
  nmiPolled _ := false
  setNmiPolled t _ := t

/-- Run `n` instructions. No interrupt is ever taken. -/
def run : Nat → Mach δ → Mach δ
  | 0, t => t
  | n + 1, t => run n (CPU.step.run t).2

/-- The NMI sequence: two dummy reads, push the return address and the flags, set I, load the
vector at `$FFFA`. On the NES this happens at the end of the instruction that polled the NMI. -/
def enter (t : Mach δ) : Mach δ := (CPU.nmi.run t).2

end Mach

namespace Core

def on {δ : Type} (c : Core) (d : δ) : Mach δ := ⟨c.p, c.ctrl, d⟩

end Core

/-- The NMI sequence on the CPU side alone. It touches only RAM and ROM, so the device cannot
matter; the claim that `(Mach.enter t).core = enterCore t.core` for every device is a lemma for
the hardware proof. -/
def enterCore (c : Core) : Core := (Mach.enter (c.on ())).core

end Smb.Plan
