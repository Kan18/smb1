import Smb.Level.Surface.HitSix
import Smb.Level.Surface.LateNearChecks

/-!
# A power-up in the sixth slot under control: he takes it, and is out of control, or nothing happens to him

As with a defeated goomba (`LateOwnDead0`), the drawing erases a power-up below the screen (`$BB` = 2) in the middle of its turn, and the offscreen bits are
followed to see that the collision routine finds nobody then.
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- As `outFam`; X is loaded from `$08` again. -/
def outFam5 : List Family := [⟨outW, [⟨[(8, .set [5])], [outC]⟩]⟩]
def outOk5 (pc : UInt16) : Bool := late.familiesOk headHints (.set [5]) pc 0xD84C 0xF5 outFam5
theorem fire5 : outOk5 0xD835 = true := by native_decide
theorem grow5 : outOk5 0xD845 = true := by native_decide
def outJ5 {pc : UInt16} (h : outOk5 pc = true) : Joint late := stretchJoint late h outW [(8, .set [5])] [outC] (by native_decide) (by decide) (fun _ => True)
  fun _ _ _ h => ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, h⟩
theorem out5_did {r r' : Ram} (d : Did outFam5 r r') : Did outFam r r' := by
  obtain ⟨F, hF, q, hq, _, post, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  obtain rfl := List.mem_singleton.1 hq
  exact ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, fun _ h => absurd h List.not_mem_nil, post, same⟩
def sixBefore : Follow := { held := his.filter (· != 0x0E) ++ sixKept, loose := outC }
def takes : List (Station late) := [(.opt, outJ5 fire5, away sixKept), (.opt, outJ5 grow5, away sixKept)]
/-- `PowerUpObjHandler` begins at `$BC85`; it leaves at once when the state is 0, and else comes to `$BCD8`, behind the movement. There the page of the
height is known, and it does not change before the collision call at `$BCE4`. -/
def powerR : String := turnR [5] ++ "\ntrack bb\ntrack 3d1\ntrack 3dd\ntrack 0 7\nsplity f239 f26d\n"
def sixAll : Follow := { held := his ++ sixKept }
def power : Cells := itemC 0x2E
def powerBox (pc : UInt16) (l : Cells) : Box := turnBox pc 0xF7 5 (backC ++ l)
def sixEnds : List Box := [turnBox 0xAF08 0xF9 5 (offC 5), turnBox 0xAF08 0xF9 5 power]
set_option maxRecDepth 100000 in
theorem power_in : late.tripOk (turnR [5]) (some (0xBC85, [powerBox 0xBC85 power])) none sixAll [] [turnBox 0xAF05 0xF9 5 power] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem power_rests : late.tripOk (turnR [5]) (some (0xAF08, sixEnds)) none sixAll [] [powerBox 0xBC85 (power ++ [(0x23, .set [0])])] [] = true := by native_decide

end Smb.Level.Surface.Hits
