import Smb.Level.Surface.LagTicks

/-!
# His way in a frame from normal control

`Path.gains`, `Leapt.gains`: `pace` gains 640 (2.5 pixels) at most in a tick, pushes included, as `Wide.ache_pace` says it for a hurt Mario. The bound for the struck blocks (`BlocksRest`) counts in it.
-/
namespace Smb.Level.Surface.Blocks
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

variable {r r' : Ram} {c c' : Plan.Core}

/-- **`pace` gains 640 at most** in a frame from normal control. -/
theorem sight_pace (h : SeeCore r r') (g : Hale r) (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) (world : (Bound.SpeedLink.hc r).L < 0xFF00) : Stride.pace r' ≤ Stride.pace r + 640 := by
  obtain ⟨c, d, y, z, h1, _, _, _, h2, h3, h4, h5, _⟩ := h.run
  have gc := h1.drift.hale g
  have S : Play.Steer c := ⟨(h1.keep _ (by decide)).trans z0, gc.firm.edge, gc.firm.shown, gc.firm.speed, gc.firm.falls⟩
  have c8 := (h1.keep 0x0E (by decide)).trans e8
  have wc : (Bound.SpeedLink.hc c).L < 0xFF00 := by rw [(Wide.dist_drift h1.drift).2.1]; exact world
  have x := (body_moved (by rw [c8]; decide) S wc h2 h3.col (h3.same _ (by simp)) (h4.imp id Push.Shoved.pushed)).2.1
  have a := allowL_le (Smb.Level.Stride.speed_ok gc.firm.speed)
  rw [h5.pace, ← h1.drift.pace]; omega

variable {n q m : Nat}

theorem bare_gains (h : Common.Bare n q c) (p : Falling.Playing c.p.ram) (s : SightStill c.p.ram c'.p.ram ∨ SightMove c.p.ram c'.p.ram) : Stride.pace c'.p.ram ≤ Stride.pace c.p.ram + 640 := by
  rcases s with s | s
  · rw [s.still.drift.pace]; omega
  · have u := h.wide.high
    exact sight_pace s.toSeeCore h.wide.hale p.size p.mode (UInt16.lt_iff_toNat_lt.2 (by show _ < 65280; omega))
theorem _root_.Smb.Level.Surface.Common.Path.gains (h : Common.Path n q c) (t : Tick oneOne c m c') (e : c'.p.ram 0x723 = 0) : Stride.pace c'.p.ram ≤ Stride.pace c.p.ram + 640 :=
  bare_gains h.toHim.bare h.play (h.sights_hit t e)
theorem _root_.Smb.Level.Surface.Common.Leapt.gains (h : Common.Leapt n q c) (t : Tick oneOne c m c') : Stride.pace c'.p.ram ≤ Stride.pace c.p.ram + 640 :=
  bare_gains h.toBare h.sound.play (h.sights t)

#print axioms Common.Path.gains
#print axioms Common.Leapt.gains
end Smb.Level.Surface.Blocks
