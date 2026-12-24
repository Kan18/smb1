import Smb.Level.Move
import Smb.Level.Scroll
import Smb.Bound.Opening33Envelope
import Smb.Level.Push
import Smb.Level.Fall

/-!
# How far one run of Mario's routine takes him

Numbers about `moveRam`, the exact movement from `$B0E9` to `$B15A`. They hold in every level.

`pace` is his position in 1/256 pixels, but at least a pixel inside the left edge of the screen: the screen only follows
him, and its edge carries him along, so this can be bounded without the history of the camera. One run with the forward
speed `v` adds at most `16 v`, or a pixel if he does not move forward, a push out of a wall included (`stride`).
-/
namespace Smb.Level.Stride
open Smb.Model.Play Smb.Sim Smb.Bound.SpeedLink Smb.Bound.SpeedPlay Smb.Bound.Opening33

def q32 (a : HC) : UInt32 :=
  (a.L.toUInt32 + (if a.D < 0x8000 ∧ 1 ≤ a.D then a.D.toUInt32 else 1)) * 256 + a.sub.toUInt32

def pace (r : Ram) : Nat := (q32 (hc r)).toNat

/-- The screen's right edge is 255 pixels from its left edge, and no platform carries him. -/
def edge (a : HC) : Bool := a.R == a.L + 255 && a.plat == 0

/-- Pushed by a pixel, as the collision does it: to the right only if he does not move forward. -/
def nudge (a : HC) (p : UInt16) : HC := { a with pg := (p >>> 8).toUInt8, px := p.toUInt8 }

def allow (v : UInt8) : UInt32 := if 0 < forward v then (forward v).toUInt32 * 16 else 256

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem stride_c (a : HC) (v lock lr : UInt8) (p : UInt16) (ok : speedOk v = true) (e : edge a = true) (world : a.L < 0xFF00) :
    let b := scC (mvC a v) lock lr
    (b.spd = v ∨ b.spd = 0) ∧ edge b = true ∧ b.L ≤ a.L + 3 ∧
    (p = b.P ∨ p = b.P - 1 ∨ p = b.P + 1 ∧ (b.spd - 1) &&& 0x80 ≠ 0 → q32 (nudge b p) ≤ q32 a + allow v) ∧
    q32 a ≤ 0x1800000 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, speedOk, HC.L, HC.R, pos16, Bool.and_eq_true, beq_iff_eq] at *
  simp only [scC, mvC, movePlayerHorizontally, q32, nudge, allow, forward, HC.P, HC.L, HC.R, HC.D, pos16]
  bv_decide

/-- He is on the screen, or a pixel to the left of it. -/
def shown (a : HC) : Bool := a.D + 1 ≤ 0xF1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- The routine holds him at the screen's edges, and a push moves him by a pixel. -/
theorem shown_c (a : HC) (v lock lr : UInt8) (p : UInt16) (ok : speedOk v = true) (e : edge a = true) (s : shown a = true) (world : a.L < 0xFF00) :
    let b := scC (mvC a v) lock lr
    (p = b.P ∨ p = b.P - 1 ∨ p = b.P + 1) → shown (nudge b p) = true := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, shown, speedOk, HC.L, HC.P, HC.D, HC.R, pos16, Bool.and_eq_true, beq_iff_eq] at *
  simp only [scC, mvC, movePlayerHorizontally, nudge, HC.P, HC.L, HC.R, pos16]
  bv_decide

/-- On the screen, `pace` is no less than his position. The exception is the pixel to the left of the whole level. -/
theorem shown_le (a : HC) (s : shown a = true) (world : a.L < 0xFF00) : a.P = 0xFFFF ∨ a.P.toUInt32 * 256 ≤ q32 a := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [shown, HC.L, HC.P, HC.D, pos16, q32] at *
  bv_decide

/-! ## `moveRam` on these cells -/

theorem step_raw (r : Ram) : stepRam (msPreApply (ctrlInApply r)) = raw (source r) := by
  show stepRam (xPhysApply (source r)) = mvConc (xPhysApply (source r))
  generalize xPhysApply (source r) = q
  unfold stepRam mvConc
  by_cases h0 : q 0x1D = 0
  · simp [h0]
  · by_cases h1 : q 0x1D = 1
    · simp [h1]
    · simp [h0, h1]

theorem moveRam_eq (r : Ram) : moveRam r = relApply (scrollApply (ctrl2Apply (raw (source r)))) := by
  unfold moveRam; rw [step_raw]

/-- The speed the routine gives him, before the edge of the screen may stop him. -/
def speed (r : Ram) : UInt8 := raw (source r) 0x57

theorem source_hc (r : Ram) : hc (source r) = hc r := by
  unfold source; rw [hc_jumpApply, hc_crouchApply, hc_ctrlInApply]

theorem source_70E (r : Ram) : xPhysApply (source r) 0x70E = r 0x70E := pre_70E r

theorem speed_ok {r : Ram} (h : speedOk (r 0x57) = true) : speedOk (speed r) = true := by
  have e : xPhysApply (source r) 0x57 = r 0x57 := by
    have := congrArg HC.spd ((hc_xPhysApply (source r)).trans (source_hc r))
    simpa [hc] using this
  exact speedOk_mvConc (xPhysApply (source r)) (by rw [e]; exact h) (caps_physics (crouchApply (ctrlInApply r)))

theorem hc_move {r : Ram} (spring : r 0x70E = 0) :
    ∃ lock lr, hc (moveRam r) = scC (mvC (hc r) (speed r)) lock lr := by
  refine ⟨ctrl2Apply (raw (source r)) 0x723, ctrl2Apply (raw (source r)) 0x0C, ?_⟩
  rw [moveRam_eq, hc_relApply, hc_scroll, hc_ctrl2Apply]
  have e : hc (raw (source r)) = mvC (hc r) (speed r) := by
    show hc (mvConc (xPhysApply (source r))) = _
    rw [hc_mvConc _ (by rw [source_70E]; exact spring), hc_xPhysApply, source_hc]
    rfl
  rw [e]

set_option maxRecDepth 10000 in
theorem source_x (r : Ram) : readX (source r) = readX r := by
  unfold source jumpApply
  split <;> simp (config := { decide := true }) [readX, ctrlInApply, crouchApply, Ram.set]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
/-- The cells behind his acceleration: as the physics leaves them, but for a speed the screen's edge has taken. -/
theorem x_move (r : Ram) : readX (moveRam r) = stopped (readX (raw (source r))) (moveRam r 0x57) := by
  rw [moveRam_eq]
  let m := raw (source r)
  have keep (i : UInt16) (hi : i ∈ ([0x705, 0x33, 0x45, 0x700, 0x703] : List UInt16)) :
      relApply (scrollApply (ctrl2Apply m)) i = ctrl2Apply m i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    unfold scrollApply
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      · simp (config := { decide := true }) (disch := decide) only [relApply, Smb.Routine.scrollRam_frame]
        rfl
  unfold readX stopped
  rw [keep 0x705 (by decide), keep 0x33 (by decide), keep 0x45 (by decide), keep 0x700 (by decide), keep 0x703 (by decide)]
  rfl

/-! ## The level loader's count -/

set_option maxRecDepth 8192 in
theorem count_c (a : HC) (v : UInt8) (ok : speedOk v = true) (e : edge a = true) :
    let b := mvC a v
    let n := b.xs + b.plat
    (n - 1) &&& 0x80 = 0 → n ≤ 3 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, speedOk, HC.L, HC.R, pos16, Bool.and_eq_true, beq_iff_eq] at *
  simp only [mvC, movePlayerHorizontally]
  bv_decide

theorem step_keep (r : Ram) (i : UInt16) (h1 : msW.contains i = false) (h2 : airW.contains i = false) (h3 : ogW.contains i = false)
    (h4 : i ≠ 0x789) : stepRam (msPreApply (ctrlInApply r)) i = ctrlInApply r i := by
  unfold stepRam
  have e : Ram.set (msPreApply (ctrlInApply r)) 0x789 0x18 i = ctrlInApply r i := (Ram.set_ne _ _ h4).trans (msPreApply_keep _ _ h1)
  generalize Ram.set (msPreApply (ctrlInApply r)) 0x789 0x18 = q at e
  rw [← e]
  cases msPreApply (ctrlInApply r) 0x1D == 0 <;> cases msPreApply (ctrlInApply r) 0x1D == 1 <;> simp only [Bool.cond_true, Bool.cond_false]
  · exact falling_keep _ _ h2
  · exact jumpSwim_keep _ _ h2
  · exact onGroundApply_keep _ _ h3
  · exact onGroundApply_keep _ _ h3

theorem amount_le (n w : UInt8) (h : n ≤ 3) : (bif decide (w ≥ 0x70) then n else bif decide (n ≥ 2) then n - 1 else n) ≤ 3 := by
  bv_decide

set_option maxRecDepth 10000 in
/-- The loader's count goes up by at most 3. -/
theorem count_move {r : Ram} (spring : r 0x70E = 0) (ok : speedOk (r 0x57) = true) (e : edge (hc r) = true) :
    ∃ u, u ≤ 3 ∧ moveRam r 0x73D = r 0x73D + u := by
  let q := ctrl2Apply (raw (source r))
  have hq : hc q = mvC (hc r) (speed r) := by
    rw [hc_ctrl2Apply]
    show hc (mvConc (xPhysApply (source r))) = _
    rw [hc_mvConc _ (by rw [source_70E]; exact spring), hc_xPhysApply, source_hc]
    rfl
  have q73 : q 0x73D = r 0x73D := by
    have h := step_keep r 0x73D (by decide) (by decide) (by decide) (by decide)
    have e2 : moveRam r = relApply (scrollApply (ctrl2Apply (stepRam (msPreApply (ctrlInApply r))))) := rfl
    have e3 := moveRam_eq r
    show raw (source r) 0x73D = _
    rw [← step_raw, h]
    simp (config := { decide := true }) [ctrlInApply]
  have m : moveRam r 0x73D = bif Smb.Routine.scrolls q then q 0x73D + Smb.Routine.scrAmt q else q 0x73D := by
    rw [moveRam_eq]
    show relApply (scrollApply q) 0x73D = _
    generalize q = q
    unfold scrollApply
    simp (config := { decide := true }) only [relApply, Smb.Routine.scrollRam, Smb.Routine.gxoRam, Smb.Routine.scrMid]
    cases Smb.Routine.scrolls q <;> simp (config := { decide := true })
  rw [m, q73]
  have c := count_c (hc r) (speed r) (speed_ok ok) e
  rw [← hq] at c
  change (q 0x6FF + q 0x3A1 - 1) &&& 0x80 = 0 → q 0x6FF + q 0x3A1 ≤ 3 at c
  cases hs : Smb.Routine.scrolls q
  · exact ⟨0, by decide, by simp⟩
  · refine ⟨_, ?_, rfl⟩
    simp only [Smb.Routine.scrolls, Smb.Routine.scrPxs, Bool.and_eq_true, beq_iff_eq] at hs
    have c := c hs.2
    simp only [Smb.Routine.scrAmt, Smb.Routine.scrPxs]
    exact amount_le _ _ c

end Smb.Level.Stride
