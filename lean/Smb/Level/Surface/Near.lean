import Smb.Level.Play.Checks
import Smb.Level.Surface.NearData
import Smb.Level.Play.LoaderData
import Smb.Level.Play.PipeLoaderData

/-!
# 1-1's surface with the flagpole loaded, while Mario is short of it

The pole's tiles `$24` and `$25` can be in column 6 of the block buffer's first half only (`$506` to `$5C6`). Behind Mario's routine his
place is known to be from pixel 2680 to 3154 (`alts` of `nearKit`), so no probe of his reads that column.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

def near : Area := .ofText nearText

def nearLoaderHints : String := loaderHints ++ pipeLoaderHints

set_option maxRecDepth 100000 in
theorem near_loader : near.routineOk nearLoaderHints 0xAF92 0xF9 = true := by native_decide
theorem near_limits : near.limitsOk = true := by native_decide
theorem near_push : near.pushOk = true := by native_decide
theorem near_leaves : near.leaves = [] := by native_decide
theorem near_last : near.lastCol = 202 := by native_decide
theorem near_end : near.listEnd = 0x62 := by native_decide
theorem near_loads : near.loadFits 0xFF = true := by native_decide
theorem near_spec : near.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)

end Smb.Level.Surface
