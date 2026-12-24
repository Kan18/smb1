import Smb.Level.Stride

/-!
# His routine and the right edge of the screen

4 pixels or more from the screen's left edge his speed moves him, or the right edge holds him: it takes 1 to 4 pixels, and the speed
unless Left is held (`OffscrJoypadBitsData`). Then he was at most a pixel right of there.
`right_back`: held further left than he was, he does not go to the right behind it, unless he was 240 pixels from the left edge (where only a wall's push takes him) and Left is held; then `left_slow`.
Places are in 1/256 pixel. True in every level.
-/
namespace Smb.Level.Play
open Smb.Level.Stride
open Smb.Bound.SpeedLink (HC speedOk pos16)
open Smb.Bound.SpeedPlay (mvC scC)
open Smb.Model.Play Smb.Sim
open Smb.Bound.Opening33 (X stepX readX source raw)
open Smb.Bound.SpeedLink Smb.Bound.SpeedPlay

/-- His place, and how far a speed takes him in a frame. -/
def spot32 (a : HC) : UInt32 := a.P.toUInt32 * 256 + a.sub.toUInt32
def pace32 (v : UInt8) : UInt32 := if v < 128 then v.toUInt32 else v.toUInt32 - 256

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem right_edge (a : HC) (v lock lr : UInt8) (ok : speedOk v = true) (e : edge a = true) (world : a.L < 0xFF00) (i : 4 ≤ a.D ∧ a.D ≤ 240) :
    let b := scC (mvC a v) lock lr
    (b.spd = v ∧ spot32 b = spot32 a + 16 * pace32 v) ∨ ((b.spd = v ∨ b.spd = 0) ∧ a.P ≤ b.P + 1 ∧ b.P < 0xFFFF ∧
      (spot32 b + 256 = spot32 a + 16 * pace32 v ∨ spot32 b + 512 = spot32 a + 16 * pace32 v ∨ spot32 b + 768 = spot32 a + 16 * pace32 v ∨
        spot32 b + 1024 = spot32 a + 16 * pace32 v)) := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, speedOk, HC.L, HC.R, HC.P, HC.D, pos16, Bool.and_eq_true, beq_iff_eq] at *
  simp only [scC, mvC, movePlayerHorizontally, spot32, pace32, HC.P, HC.L, HC.R, pos16]
  bv_decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem right_back (a : HC) (v lock lr : UInt8) (ok : speedOk v = true) (e : edge a = true) (world : a.L < 0xFF00) (i : 4 ≤ a.D ∧ a.D ≤ 240) :
    let b := scC (mvC a v) lock lr
    b.P < a.P → b.spd = 0 ∨ 128 ≤ b.spd ∨ (a.D = 240 ∧ lr = 2 ∧ b.spd = v) := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, speedOk, HC.L, HC.R, HC.P, HC.D, pos16, Bool.and_eq_true, beq_iff_eq] at *
  simp only [scC, mvC, movePlayerHorizontally, HC.P, HC.L, HC.R, pos16]
  bv_decide

/-- `hc_move` with the buttons that the scroll handler reads. -/
theorem hc_move_pad {r : Ram} (spring : r 0x70E = 0) : ∃ lock, hc (moveRam r) = scC (mvC (hc r) (speed r)) lock (source r 0x0C) := by
  refine ⟨ctrl2Apply (raw (source r)) 0x723, ?_⟩
  have pad : ctrl2Apply (raw (source r)) 0x0C = source r 0x0C := by
    show Smb.Bound.SpeedPlay.mvConc (xPhysApply (source r)) 0x0C = _
    unfold Smb.Bound.SpeedPlay.mvConc
    split
    · rw [onGroundApply_keep _ _ (by decide), Ram.set_ne _ _ (by decide)]; exact Fall.phys_frame _ _ (by decide)
    split
    · rw [jumpSwim_keep _ _ (by decide), Ram.set_ne _ _ (by decide)]; exact Fall.phys_frame _ _ (by decide)
    · rw [falling_keep _ _ (by decide), Ram.set_ne _ _ (by decide)]; exact Fall.phys_frame _ _ (by decide)
  rw [moveRam_eq, hc_relApply, hc_scroll, hc_ctrl2Apply, pad]
  have e : hc (raw (source r)) = mvC (hc r) (speed r) := by
    show hc (Smb.Bound.SpeedPlay.mvConc (xPhysApply (source r))) = _
    rw [hc_mvConc _ (by rw [source_70E]; exact spring), hc_xPhysApply, source_hc]
    rfl
  rw [e]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem left_step (x : X) (st area ab timer sb coll : UInt8) (v : x.v = 0) :
    (stepX x st 2 area ab timer 8 sb coll).v = 0 ∨ 128 ≤ (stepX x st 2 area ab timer 8 sb coll).v := by
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  simp only [stepX, xPhysics, animSpeed, imposeFriction, tbl3, bne] at *
  bv_decide

/-- From a stand, with Left held, he does not go to the right. -/
theorem left_slow {r : Ram} (e8 : source r 0x0E = 8) (v : r 0x57 = 0) (pad : source r 0x0C = 2) : speed r = 0 ∨ 128 ≤ speed r := by
  have step := Smb.Bound.Opening33.read_raw (source r)
  rw [source_x, e8, pad] at step
  have k := left_step (readX r) (source r 0x1D) (source r 0x74E) (source r 0x0A) (source r 0x783) (source r 0x6FC) (source r 0x490) v
  rw [← step] at k
  exact k

#print axioms right_edge
#print axioms right_back
#print axioms hc_move_pad
#print axioms left_slow
end Smb.Level.Play
