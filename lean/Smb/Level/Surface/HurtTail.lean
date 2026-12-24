import Smb.Level.Surface.HurtTail0
import Smb.Level.Surface.HurtTail1
import Smb.Level.Surface.HurtTail2
import Smb.Level.Surface.HurtTail3
import Smb.Level.Surface.HurtTail4
import Smb.Level.Surface.HurtTail5
import Smb.Level.Surface.HurtTail6
import Smb.Level.Surface.HurtTail7
import Smb.Level.Surface.HurtTail8
import Smb.Level.Surface.HurtTail9
import Smb.Level.Play.HurtTurns

/-! # The injury's checks together -/
namespace Smb.Level.Surface.Hurts
open Smb.Level.Play Smb.Level.Play.Hurt

theorem tails : lastHurts.Tails := ⟨tail_odd, tail_low, tail_high⟩
theorem legs : lastHurts.Legs where
  fire := List.all_eq_true.1 legs_fire
  next := List.all_eq_true.1 legs_next
  free | 0 => ⟨_, free0⟩ | 1 => ⟨_, free1⟩ | 2 => ⟨_, free2⟩ | 3 => ⟨_, free3⟩ | 4 => ⟨_, free4⟩ | 5 => ⟨_, free5⟩
  bounce | 0 => bounce0 | 1 => bounce1 | 2 => bounce2 | 3 => bounce3 | 4 => bounce4 | 5 => bounce5
  gone | 0 => gone0 | 1 => gone1 | 2 => gone2 | 3 => gone3 | 4 => gone4 | 5 => gone5
  over := legs_over
  lost := legs_lost

end Smb.Level.Surface.Hurts
