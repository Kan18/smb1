import Smb.Level.Surface.StrikeKit
import Smb.Level.Surface.UnstruckArea

/-!
# The strike in 1-1 behind the exit pipe, and the kits

`blow_ok`: the check of `PlayerHeadCollision` for the tiles there. Right of pixel 2751 no block is in reach (`farK`, `lastK`): there the areas are those of `UnstruckArea`, with rows 0 and 7 of column 192 empty.
-/
namespace Smb.Level.Surface.Strike
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Bed Open

theorem blow_ok : openSoon.setOk headOf keep tiles = true := by native_decide
theorem soon_bits : Bounce.bitsKnown openSoon.G = true := by native_decide
theorem blow_common : heldCommon (tiles.flatMap fun p => Bounce.setCases keep p.1 p.2) keep Bounce.quietC = true := by native_decide
def blowJ : Joint openSoon := Bounce.strikeJoint openSoon blow_ok soon_bits blow_common

def soonK : Kit openSoon := ⟨by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, [[]], [blowJ], fun j hj => by
  rw [List.mem_singleton.1 hj]; exact ⟨fun _ h => h, fun _ _ => Bounce.took_struck⟩⟩
def farK : Kit Unstruck.soon := ⟨by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, bandsOf Unstruck.wayPlaces, [], fun _ h => nomatch h⟩
def lastK : Kit Unstruck.last_ := ⟨by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, bandsOf Open.places, [], fun _ h => nomatch h⟩

/-- For his head: his page and the points are followed too. -/
def moreHints : String := "\ntrack b5\npin 133 139\ntrack 133 139\ntrack 30 32\n"
def headHint : String := headOf ++ moreHints
def acheHint : String := nearHints ++ bedHints ++ Map.calmHints ++ columnHints ++ moreHints

end Smb.Level.Surface.Strike
