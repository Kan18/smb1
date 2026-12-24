import Smb.Level.Surface.WideCounted
import Smb.Level.Surface.FairLater

/-!
# `Sound` along the path to the pole

`Strides.knowing`: what a tick of normal control keeps may be used in the frames up to the grab, beside the path. `airborne_step`: `Airborne` is such a thing, and before charge 1416 it says
`Sound` and `Herd` (`Airborne.sound`).
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Smb.Level.Surface.Unit

variable {X G Z : Smb.Level.Cls} {P : Nat → Smb.Level.Cls}

/-- **`Z` beside the path.** -/
theorem Strides.knowing (keep : ∀ {q c c'}, Z q c → c.p.ram 0x0E = 8 → Tick oneOne c 1 c' → Z (q + 1) c')
    (tick : ∀ {k q c c'}, 1246 ≤ q → q < 1416 → Nearing q c → X q c → P k q c → Z q c → Tick oneOne c 1 c' → Strode P G k q c c') :
    Strides X (fun k q c => P k q c ∧ Z q c) G where
  tick lo hi h x p t := by
    have z := keep p.2 h.calm.engine t
    cases tick lo hi h x p.1 p.2 t with
    | paused ca al => exact .paused ca ⟨al, z⟩
    | goes turn ca al => exact .goes turn ca ⟨al, z⟩
    | grabs on free ninth g => exact .grabs on free ninth g
    | halts a => exact .halts a
    | leaves e => exact .leaves e

theorem airborne_step (ok : Falling.runOk = true) {q : Nat} {c c' : Plan.Core} (h : Falling.Airborne q c) (e : c.p.ram 0x0E = 8)
    (t : Tick oneOne c 1 c') : Falling.Airborne (q + 1) c' := (Falling.sound_carried_of ok).next h e t

/-- Before charge 1416, in normal control. -/
theorem _root_.Smb.Level.Surface.Falling.Airborne.sound {q : Nat} {c : Plan.Core} (h : Falling.Airborne q c) (hq : q < 1416) (e : c.p.ram 0x0E = 8) :
    Falling.Sound c.p.ram ∧ ∃ n, n ≤ 400 ∧ Roamed 1015 n q c := by
  refine ⟨?_, h.1.resolve_right (by omega)⟩
  rcases h.2 with (s | s) | l
  · exact s
  · exact absurd e s
  · omega

#print axioms Strides.knowing
#print axioms airborne_step
end Smb.Level.Surface.Wide
