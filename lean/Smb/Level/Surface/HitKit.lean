import Smb.Level.Surface.LateOwnRun
import Smb.Level.Surface.LateOwnDead0
import Smb.Level.Surface.LateMiss
import Smb.Level.Play.Frames

/-!
# Contact in the second half of a frame: cells, classes and cuts

Mario is under control (`$0E` = 8). A turn of slot 0, 1 or 5 leaves `his` cells alone, or he stomps (`$D9D4`), or `$0E` leaves 8: he is hurt or killed
(`ForceInjury`: `$D944`, `$D95D`) or takes a power-up (`$D835`, `$D845`: `HitPower.lean`).
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- His height and vertical speed, what he does, the freeze, the change of size and the stomp timer. -/
def his : List UInt16 := [0x70B, 0xCE, 0xB5, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0x0E, 0x747, 0x791]
/-- What a stomp leaves of them. -/
def rest : List UInt16 := [0x70B, 0xCE, 0xB5, 0x416, 0x433, 0x709, 0x70A, 0x1D, 0x0E, 0x747]
/-- `$0E` when something has interrupted him. -/
def outV : VS := .set [9, 0xA, 0xB, 0xC]
def outC : Cells := [(0x0E, outV)]
/-- When he is out of control: only `l` is kept, and that he is. -/
def away (l : List UInt16) : Follow := { held := l, loose := outC }

/-- A flat goomba, and one that is not. -/
def flatC (k : Foe) : Cells := [(k.on, .set [1]), (k.kind, .set [6]), (k.state, .set [4]), (k.speed, .set [8, 0xF8])]
def halfC (k : Foe) : Cells := [(k.on, .set [1]), (k.kind, .set [6]), (k.state, .set [2, 3]), (k.speed, .set [8, 0xF8])]
def walkC (k : Foe) : Cells := [(k.on, .set [1]), (k.kind, .set [6]), (k.state, .set [0, 1]), (k.speed, .set [8, 0xF8])]
def restC (k : Foe) : Cells := [(k.on, .set [1]), (k.kind, .set [6]), (k.state, .set [2, 3, 4]), (k.speed, .set [8, 0xF8])]
def timerOf (k : Foe) : UInt16 := 0x796 + k.val.toUInt16
def freshT (k : Foe) : Cells := [(timerOf k, .set [0x10, 0x0B])]

/-! ## A stomp -/

def stompW (k : Foe) : List (UInt16 × UInt16) := [(0, 7), (0x1E0, 0x1F5), (0x484, 0x484), (0x791, 0x791), (0x9F, 0x9F), (k.state, k.state), (timerOf k, timerOf k),
  (0x110 + k.val.toUInt16, 0x110 + k.val.toUInt16), (0x12C + k.val.toUInt16, 0x12C + k.val.toUInt16), (0x11E + k.val.toUInt16, 0x11E + k.val.toUInt16),
  (0x117 + k.val.toUInt16, 0x117 + k.val.toUInt16)]
def stomped (k : Foe) : Cells := (0x9F, .set [0xFC]) :: (k.state, .set [4]) :: freshT k
def stompFam (k : Foe) : List Family := [⟨stompW k, ([0, 1] : List UInt8).map fun v => ⟨[(0x791, .set [v])], [(0x791, .set [v + 1]) :: stomped k]⟩⟩]
def stompR : String := headHints ++ "\ntrack 796 797\n"
def stompOk (k : Foe) : Bool := late.familiesOk stompR (.set [k.x]) 0xD9D4 0xD9F5 0xF5 (stompFam k)
theorem stomp0 : stompOk 0 = true := by native_decide
theorem stomp1 : stompOk 1 = true := by native_decide
theorem small_cover {ws : List (UInt16 × UInt16)} {f : UInt8 → List Cells} (r : Ram) (h : ∀ d ∈ ([(0x791, .set [0, 1])] : Cells), d.2.mem (r d.1) = true) :
    ∃ F ∈ ([⟨ws, ([0, 1] : List UInt8).map fun v => ⟨[(0x791, .set [v])], f v⟩⟩] : List Family), ∃ q ∈ F.cases, ∀ d ∈ q.pre, d.2.mem (r d.1) = true := by
  have : r 0x791 = 0 ∨ r 0x791 = 1 := by simpa [VS.mem] using h _ (List.mem_singleton.2 rfl)
  exact ⟨_, List.mem_singleton.2 rfl, _, List.mem_map.2 ⟨r 0x791, by simpa using this, rfl⟩, fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem]⟩
def stompJ0 : Joint late := stretchJoint late stomp0 (stompW 0) [(0x791, .set [0, 1])] [(0x791, .set [1, 2]) :: stomped 0] (by native_decide) (by decide) (fun _ => True)
  fun r _ _ h => small_cover r h
def stompJ1 : Joint late := stretchJoint late stomp1 (stompW 1) [(0x791, .set [0, 1])] [(0x791, .set [1, 2]) :: stomped 1] (by native_decide) (by decide) (fun _ => True)
  fun r _ _ h => small_cover r h

/-! ## The ways out of control -/

def outW : List (UInt16 × UInt16) := [(0, 7), (0x0E, 0x0E), (0x1D, 0x1D), (0x9F, 0x9F), (0x1E0, 0x1F5), (0x747, 0x747), (0x775, 0x775)]
def outFam : List Family := [⟨outW, [⟨[], [outC]⟩]⟩]
def outOk (s : UInt8) (pc e : UInt16) : Bool := late.familiesOk headHints .top pc e s outFam
theorem hurt_ok : outOk 0xF5 0xD944 0xD955 = true := by native_decide
theorem kill_ok : outOk 0xF5 0xD95D 0xD955 = true := by native_decide
def outJ {s : UInt8} {pc e : UInt16} (h : outOk s pc e = true) : Joint late := stretchJoint late h outW [] [outC] (by native_decide) (by decide) (fun _ => True)
  fun _ _ _ h => ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, h⟩

/-- Hurt, or killed. -/
def leaves (m : Follow) : List (Station late) := [(.opt, outJ hurt_ok, m), (.opt, outJ kill_ok, m)]

end Smb.Level.Surface.Hits
