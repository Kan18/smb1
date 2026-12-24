import Smb.Goal.OneOne

/-!
# The acceptance theorem: `CpuCleanBound`

The NES model has one sticky `unmodelled` flag, set by two kinds of event.

* **CPU side.** An unsupported opcode, the I flag left clear, a read of `$4015`, a write that
  enables the DMC channel, or a frame that does not end within the model's instruction budget.
* **PPU timing.** A register write, a `$2004`/`$2007` read or a sprite DMA at a moment the PPU
  model does not cover.

`Nes.lean` is the trusted model and is not edited, so the CPU-side half is defined here by
running the same NES under a wrapper, `Watch`, that looks at each bus operation and records the
CPU-side events. The wrapper passes every operation through unchanged; that its NES component
equals the plain run is a lemma for the hardware proof (`Check.lean` tests it on the TAS).

`CpuCleanBound n` is the statement this project proves: under the no-overflow assumption, no
run of fewer than `n` frames leaves 1-1 or trips a CPU-side guard. `CleanBound`
also asks that no PPU-timing guard trips. That half is `PpuFidelity`, a separate statement about
how far the PPU model can be trusted on these runs; `cleanBound_of` joins the two.
-/
namespace Smb.Plan
open Smb.Goal

/-- An NES and whether a CPU-side guard has tripped. -/
structure Watch where
  nes : NES
  fault : Bool

instance : Bus Watch where
  regs w := Bus.regs w.nes
  setRegs := fun ⟨n, f⟩ r => ⟨Bus.setRegs n r, f⟩
  read := fun ⟨n, f⟩ a =>
    -- A pending sprite DMA runs inside the next read. From page `$40` it would read `$4015`.
    let dma := n.dmaPending && n.dmaPage == 0x40
    let (r, n) := Bus.read n a
    (r, ⟨n, f || a == 0x4015 || dma⟩)
  write := fun ⟨n, f⟩ a b => ⟨Bus.write n a b, f || (a == 0x4015 && b &&& 0x10 != 0)⟩
  idle := fun ⟨n, f⟩ => ⟨Bus.idle n, f⟩
  unsupported := fun ⟨n, _⟩ => ⟨Bus.unsupported n, true⟩
  nmiPending w := Bus.nmiPending w.nes
  clearNmiPending := fun ⟨n, f⟩ => ⟨Bus.clearNmiPending n, f⟩
  nmiPolled w := Bus.nmiPolled w.nes
  setNmiPolled := fun ⟨n, f⟩ b => ⟨Bus.setNmiPolled n b, f⟩

namespace Watch

/-- `NES.frame` under the wrapper. Running out of instructions is a fault. -/
def frame (pad0 : UInt8) : Watch → Watch := fun ⟨n, f⟩ =>
  go NES.frameFuel ⟨{ n with pad0, pad1 := 0, polls := 0, frameDone := false }, f⟩
where
  go : Nat → Watch → Watch
    | 0, ⟨n, _⟩ => ⟨{ n with unmodelled := true }, true⟩
    | k + 1, w => if w.nes.frameDone then w else go k (CPU.step.run w).2

def runFrames (inputs : List UInt8) (w : Watch) : Watch :=
  inputs.foldl (fun w b => frame b w) w

end Watch

/-- A CPU-side guard trips somewhere in the run of `inputs` from power-on. -/
def cpuFault (inputs : List UInt8) : Bool := (Watch.runFrames inputs ⟨initial, false⟩).fault

/-- **The acceptance theorem's statement.** Under the no-overflow assumption, no run of fewer
than `n` frames has left 1-1, and none has tripped a CPU-side guard. -/
def CpuCleanBound (n : Nat) : Prop :=
  ∀ inputs : List UInt8, inputs.length < n → NoOverflow inputs →
    left (NES.runFrames inputs initial) = false ∧ cpuFault inputs = false

/-- No PPU-timing guard trips on a clean run without a CPU-side fault. Optional: it says the
PPU model is faithful on these runs, and the bound does not depend on it. -/
def PpuFidelity (n : Nat) : Prop :=
  ∀ inputs : List UInt8, inputs.length < n → NoOverflow inputs → cpuFault inputs = false →
    (NES.runFrames inputs initial).unmodelled = false

theorem cleanBound_of {n : Nat} (h : CpuCleanBound n) (p : PpuFidelity n) : CleanBound n := by
  intro inputs hlen hclean
  obtain ⟨hl, hf⟩ := h inputs hlen hclean
  exact ⟨hl, p inputs hlen hclean hf⟩

end Smb.Plan
