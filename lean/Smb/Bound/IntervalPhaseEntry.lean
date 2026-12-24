import Smb.Bound.IntervalPhase
import Smb.Model.Game.EntryRel
import Smb.Exec.Game.Replay

namespace Smb.Bound.IntervalPhase
open Smb.Plan Smb.Boot Smb.Exec.Game

/-- The first handler at frame 32 has the same clock phase for all inputs. -/
theorem boot_phase {c : Plan.Core} (h : Start c) : c.p.ram 0x77F = 16 := by
  rw [h.2.2.2.2 _ (by decide) (by decide)]
  native_decide

/-- On the TAS each of the three two-frame area loads ticks the interval
timer once. Indexing by charged frames instead of handlers loses that fact. -/
theorem recorded_phase :
    Replay.entries.size = 1908 ∧
    ∀ i : Fin 1908,
      ((Replay.entries[i.val]!.get! 0x77F).toNat + i.val) % 21 = 16 := by native_decide

#print axioms boot_phase
#print axioms recorded_phase
end Smb.Bound.IntervalPhase
