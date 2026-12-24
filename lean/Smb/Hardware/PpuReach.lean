import Smb.Hardware.CycHyp
import Smb.Hardware.Ppu.All

/-!
# The invariant holds on every reachable state

Every bus primitive keeps `PpuOk` (`Ppu.all_holds`), so every instruction does
(`CycHyp.pres_step`), and so does `startFrame`.
-/
namespace Smb.Hardware.PpuReach
open Smb Ppu

theorem presOk : CycHyp.Pres (σ := NES) PpuOk where
  setRegs x r h := (all_holds.free x r false 0 h).1.1
  read x a h := by
    cases hd : x.dmaPending
    · exact (all_holds.read x a h hd).1
    · exact (all_holds.readDma x a h hd).1
  write x a b h := (all_holds.write x a b h).1
  idle x h := (all_holds.tick x h).1
  unsupported x h := (all_holds.free x (Bus.regs x) false 0 h).2.1.1
  clearNmiPending x h := (all_holds.free x (Bus.regs x) false 0 h).2.2.1.1
  setNmiPolled x b h := (all_holds.free x (Bus.regs x) b 0 h).2.2.2.1.1

theorem reach_ok {s : NES} (h : Reach s) : PpuOk s := by
  induction h with
  | init => exact all_holds.init
  | step s _ _ ih => exact CycHyp.pres_step presOk ih
  | start s b _ ih => exact (all_holds.free s (Bus.regs s) false b ih).2.2.2.2.1

end Smb.Hardware.PpuReach
