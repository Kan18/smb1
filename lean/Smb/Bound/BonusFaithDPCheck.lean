import Smb.Bound.BonusFaithDP

/-!
# The masked range search, run

`BonusFaithDP.runFromM`: 110 frames from the entry on 2 tasks, no side pipe and no failed check. This module imports
only the search, so the `native_decide` run loads little besides it. `BonusFaithDPBound` turns the verdict into
`BonusHeadGuard.FaithBound`.
-/

namespace Smb.Goal.BonusFaithDP

/-- The search: 110 frames from the entry, no side pipe, no failed check. -/
theorem faith_search_ok : runFromM 2 110 0 startM = true := by native_decide

end Smb.Goal.BonusFaithDP
