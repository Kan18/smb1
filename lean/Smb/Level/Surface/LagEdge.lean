import Smb.Level.Surface.PoleMove

/-!
# Where one run of his routine takes him, at the screen's edges too

`edge_place`: he goes as far as his speed takes him, or he is held at the screen's left edge. `edge_stop`: if he has no speed to the right behind it he has not got any further, or he is held at the left or at the
right edge (239 pixels from the left one). `v` is the speed before the edge may take it.
-/
namespace Smb.Level.Surface.Wide
open Smb.Bound.SpeedLink (HC speedOk pos16)
open Smb.Bound.SpeedPlay (scC mvC)
open Smb.Model.Play Smb.Level.Stride

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem edge_place (a : HC) (v lock lr : UInt8) (ok : speedOk v = true) (e : edge a = true) (world : a.L < 0xFF00) (low : 16 ≤ a.L) (i : shown a = true) :
    let b := scC (mvC a v) lock lr
    at32 b ≤ at32 a + (if v < 128 then v.toUInt32 * 16 else 0) ∨ at32 b ≤ b.L.toUInt32 * 256 + 255 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, shown, speedOk, HC.L, HC.R, HC.P, HC.D, pos16, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
  simp only [scC, mvC, movePlayerHorizontally, at32, HC.P, HC.L, HC.R, pos16]
  bv_decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem edge_stop (a : HC) (v lock lr : UInt8) (ok : speedOk v = true) (e : edge a = true) (world : a.L < 0xFF00) (low : 16 ≤ a.L) (i : shown a = true) :
    let b := scC (mvC a v) lock lr
    b.spd = 0 ∨ 128 ≤ b.spd → at32 b ≤ at32 a ∨ at32 b ≤ b.L.toUInt32 * 256 + 255 ∨ b.D = 239 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, shown, speedOk, HC.L, HC.R, HC.P, HC.D, pos16, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
  simp only [scC, mvC, movePlayerHorizontally, at32, HC.P, HC.L, HC.R, pos16]
  bv_decide

end Smb.Level.Surface.Wide
