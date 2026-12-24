import Smb.Model.Play.Ram
import Smb.Routine.ScrollDefs

/-!
# `ScrollHandler` (`$AF93`)

The model is the routine's closed form `Smb.Routine.scrollRam` (documented there: the scroll amount, the
screen edges, the clamp of Mario to the screen and the speed it loses), with the scratch bytes `$00`-`$07`
and the stack left as they were: they are not part of the model's state.
-/
namespace Smb.Model.Play

/-- `ScrollHandler`'s effect on the model RAM. -/
def scrollApply (r : Ram) : Ram := fun i =>
  bif i < 8 || (0x180 ≤ i && i ≤ 0x1F9) then r i else Smb.Routine.scrollRam 0xF5 r i

end Smb.Model.Play
