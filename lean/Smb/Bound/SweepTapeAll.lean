import Smb.Bound.SweepTape00
import Smb.Bound.SweepTape01
import Smb.Bound.SweepTape02
import Smb.Bound.SweepTape03
import Smb.Bound.SweepTape10
import Smb.Bound.SweepTape11
import Smb.Bound.SweepTape12
import Smb.Bound.SweepTape13
import Smb.Bound.SweepTape20
import Smb.Bound.SweepTape21
import Smb.Bound.SweepTape22
import Smb.Bound.SweepTape23
import Smb.Bound.SweepTape30
import Smb.Bound.SweepTape31
import Smb.Bound.SweepTape32
import Smb.Bound.SweepTape33
import Smb.Bound.SweepTapeLeg

/-!
# The demo, from its first frame to its end
-/
namespace Smb.Bound.Sweep.Titles

theorem tapes : ∀ k, k < 4 → Tape (starts.getD k [])
  | 0, _ => runTape_sound (runTape_sound (runTape_sound (runTape_sound .done tape03) tape02) tape01) tape00
  | 1, _ => runTape_sound (runTape_sound (runTape_sound (runTape_sound .done tape13) tape12) tape11) tape10
  | 2, _ => runTape_sound (runTape_sound (runTape_sound (runTape_sound .done tape23) tape22) tape21) tape20
  | 3, _ => runTape_sound (runTape_sound (runTape_sound (runTape_sound .done tape33) tape32) tape31) tape30
  | k + 4, h => absurd h (by omega)

end Smb.Bound.Sweep.Titles
