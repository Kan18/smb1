import Smb.Level.Surface.PerchWake
import Smb.Level.Surface.CommonSick

/-!
# `Raised` in the forms that the common class asks for

* `raised_heights`: `Heights` for `Raised`, with `Ok` = `Void.Bare`.
* `raised_waking`: `Waking` for `Raised`: behind the last frame it is `Woken`, or a jump waits (`Waits`). `LastFrame` is what it asks for by name.
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Surface.Perched
open Smb.Bound.Opening33 (readX)

variable {n q B : Nat} {c c' : Plan.Core} {Set : Smb.Level.Cls}

/-- `Heights.next`. -/
theorem Raised.on (h : Ached Raised B n q c) (hq : q < 1416) (hn : n ≤ 401) (V : Void.Bare c.p.ram) (_ : Stride.pace c.p.ram < hurtLane) (t : Tick oneOne c 1 c') (eA : c'.p.ram 0x0E = 0xA)
    (nine : c'.p.ram 9 = c.p.ram 9 + 1) : Raised (n + 1) c'.p.ram := Raised.next h hq hn V t eA nine

/-- **His heights while he is hurt.** -/
theorem raised_heights : Heights Raised B Void.Bare where
  airy := Raised.airy
  page := Raised.page
  ready := Raised.ready
  same := Raised.same
  next := Raised.on

theorem Healing.few {Hts : Nat → Ram → Prop} (h : Healing Hts B n q c) (hq : q < 1416) : n ≤ 401 := by have := h.roamed.clock; omega

/-- **Asked for by name**: the frame in which control comes back. -/
structure LastFrame (B : Nat) (Set : Smb.Level.Cls) : Prop where
  /-- Enemies are low, and the goombas left of pixel 2792 + n/2: who stomps one is at `$CE` = `$A6` or more, on the screen, 14 pixels right of that at most. -/
  low : ∀ {n q : Nat} {c c' : Plan.Core}, q < 1416 → Set q c → Healing Raised B n q c → Tick oneOne c 1 c' → c'.p.ram 0x0E = 8 →
    c'.p.ram 0x9F = 0xFC → c.p.ram 0x9F < 0x80 → 0xA6 ≤ c'.p.ram 0xCE ∧ c'.p.ram 0xB5 = 1 ∧ 2 * Push.px c'.p.ram < 5613 + n

/-- **`Waking`.** -/
theorem raised_waking (L : LastFrame B Set) : Waking Raised B Set := fun {n q c c'} hq s h t _ D T S leap _ => by
  have e := S.play.mode
  obtain ⟨p, w⟩ := h.hts.wakes (h.few hq) h.count D T S leap (L.low hq s h t e)
  exact w.imp (fun ⟨a, b, p, k⟩ => ⟨a, b, p, fun _ => k, h.hts.drifts D T (L.low hq s h t e) b⟩) fun ⟨a, b, s⟩ => ⟨a, b, s, by omega⟩

#print axioms raised_heights
#print axioms raised_waking
end Smb.Level.Surface.Common
