import Smb.Level.Surface.LateOwn
import Smb.Level.Surface.LateFireLive

/-! # The fireballs leave Mario's cells alone, whatever the slots 0 and 1 hold -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

def fireOk (p q : Cls) : Bool :=
  late.familiesOk (turnR [0, 1] ++ hitR) .top 0xAEF6 0xAF01 0xF9 (famOf (keeps ++ fireKept)
    [tailCase bodyC (p.cells 0 ++ q.cells 1) (p.hit.flatMap fun p => q.hit.map fun q => p.cells 0 ++ q.cells 1)])
theorem fire_off : Cls.all.all (fireOk .off) = true := by native_decide
theorem fire_flag : Cls.all.all (fireOk .flag) = true := by native_decide
theorem fire_dead : Cls.all.all (fireOk .dead) = true := by native_decide
theorem fire_live : Cls.all.all (fireOk .live) = true := by native_decide
theorem fire_own (p q : Cls) : fireOk p q = true := by
  cases p
  · exact List.all_eq_true.1 fire_off q q.mem_all
  · exact List.all_eq_true.1 fire_flag q q.mem_all
  · exact List.all_eq_true.1 fire_dead q q.mem_all
  · exact List.all_eq_true.1 fire_live q q.mem_all

end Smb.Level.Surface
