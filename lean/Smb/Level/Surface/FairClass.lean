import Smb.Level.Surface.FairFrame
import Smb.Level.Surface.LateKit
import Smb.Level.Surface.LateStep

/-!
# What is carried from the exit pipe to the pole for his height and speed

`Sound r`, between two frames of normal control: he is `Aloft`, nothing interrupts him, and the stomp timer `$791` is not above 1, or it is 2 and both goombas have just been
stomped (`Downed`). A stomp with `$9F` = 0 is what `Fair` could not stand (`PoleFalls`), and the stomp timer would allow it: at the enemies (`Midway`) it is therefore 0, but for the
frame behind a double stomp, in which there is nobody left. An interruption is the end of all this: a power-up taken in the air makes him stand there.
-/
namespace Smb.Level.Surface.Falling
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- A stomped goomba. Its turn looks for him before it moves, so its own timer does not matter here. -/
def flatC (k : Foe) : Cells := [(k.on, .set [1]), (k.kind, .set [6]), (k.state, .set [4]), (k.speed, .set [8, 0xF8])]
/-- Nobody in the slot can be stomped: a flat goomba, one that is defeated, nobody, or the star flag. -/
def Downed (k : Foe) (r : Ram) : Prop := Has (offC k) r ∨ Has (flagC k) r ∨ Has (deadC k) r ∨ Has (flatC k) r

/-- Nothing interrupts him. -/
structure Playing (r : Ram) : Prop where
  mode : r 0x0E = 8
  freeze : r 0x747 = 0
  size : r 0x70B = 0

/-- Between two frames. -/
structure Sound (r : Ram) : Prop where
  aloft : Aloft r
  play : Playing r
  quiet : r 0x791 = 0 ∨ r 0x791 = 1 ∨ (r 0x791 = 2 ∧ Downed 0 r ∧ Downed 1 r)
/-- At the enemies. -/
structure Midway (r : Ram) : Prop where
  aloft : Aloft r
  play : Playing r
  armed : r 0x791 = 0 ∨ (r 0x791 = 1 ∧ Downed 0 r ∧ Downed 1 r)

end Smb.Level.Surface.Falling
