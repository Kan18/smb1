import Smb.Plan.Mach

/-!
# The NMI sequence does not depend on the device

`Mach.enter` on any device has the core `enterCore` gives (the lemma `Smb.Plan.enterCore`'s
docstring asks for). The sequence's two dummy reads at the program counter discard their values,
its pushes go to RAM and its vector reads come from ROM; `rfl` sees all of that.
-/
namespace Smb.Hardware
open Smb Smb.Plan

theorem enter_core {δ : Type} [Device δ] (t : Mach δ) : (Mach.enter t).core = enterCore t.core := by
  unfold Mach.enter enterCore
  simp only [CPU.nmi, CPU.interrupt, CPU.dummyPc, CPU.push, CPU.nmiPending, CPU.clearNmiPending]
  rfl

end Smb.Hardware
