import Smb.Level.Surface.HitKit
import Smb.Level.Surface.LateOwnFire

/-! # The classes of a slot with one more, a goomba just stomped; and the fireballs when no slot has a goomba that can be stomped -/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

inductive Kin | off | flag | dead | live | flat
  deriving DecidableEq
def Kin.cells (k : Foe) : Kin → Cells
  | .off => offC k | .flag => flagC k | .dead => deadC k | .live => liveC k | .flat => flatC k
/-- What a fireball may make of it. -/
def Kin.hit : Kin → List Kin
  | .live => [.live, .dead]
  | .flat => [.flat, .dead]
  | q => [q]
def Kin.calm : List Kin := [.off, .flag, .dead, .flat]
def fireDown (p q : Kin) : Bool :=
  late.familiesOk (turnR [0, 1] ++ hitR) .top 0xAEF6 0xAF01 0xF9 (famOf (his ++ fireKept)
    [tailCase bodyC (p.cells 0 ++ q.cells 1) (p.hit.flatMap fun p => q.hit.map fun q => p.cells 0 ++ q.cells 1)])
theorem fire_down : Kin.calm.all (fun p => Kin.calm.all (fireDown p)) = true := by native_decide

end Smb.Level.Surface.Hits
