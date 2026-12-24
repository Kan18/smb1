import Smb.Level.Surface.Last
import Smb.Level.Surface.FoesData
import Smb.Level.Surface.Foes

/-!
# 1-1's surface behind the exit pipe, with the enemy list at its end

`late` is `last` with `$739` = 29, `$6CB` = `$6CD` = 0, `$746` = 0, and few kinds and states in the enemy slots; the text comes from
`tools/sum/gen/area_foes.py`, which says why the sets are not smaller. Here: the limits, the loader and the routines run on their own.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

def late : Area := .ofText foesText

theorem late_limits : late.limitsOk = true := by native_decide
theorem late_loads : late.loadFits 0xFF = true := by native_decide
theorem late_scroll : late.free Scroll.moved = true := by native_decide
theorem late_puts : late.puts sinkCells = true := by native_decide
theorem late_spec : late.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
theorem late_low : (gAt late.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true := by native_decide
theorem late_last : late.widensTo last = true := by native_decide
theorem late_drift : late.driftOk frameHints driftLevels = true := by native_decide
theorem late_turn : late.turnOk frameHints = true := by native_decide
theorem late_start : late.startOk lastCells = true := by native_decide
theorem late_gate : late.gateOk headHints lastCells = true := by native_decide
set_option maxRecDepth 100000 in
theorem late_loader : late.routineOk nearLoaderHints 0xAF92 0xF9 = true := by native_decide

end Smb.Level.Surface
