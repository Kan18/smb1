import Smb.Level.Surface.StrollGo
import Smb.Level.Surface.StrollPush

/-!
# A movement of the walk to the castle at any height: what it does to his place

`Ambling`: he walks to the castle, between the pole and pixel 3266, whatever his height, the screen or the timers are. His routine moves him to the right or not at all
(`auto_place`), and no wall on his left takes him back. Nothing here is about one level but the two pixels.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Model.Play
open Smb.Bound.SpeedLink (HC hc speedOk)
open Smb.Bound.Opening33 (X readX stepX stopped raw source)

structure Ambling (r : Ram) : Prop where
  engine : r 0x0E = 5
  steer : Steer r
  task : r 0x746 = 0
  /-- No wall on his right in the last frame. -/
  free : r 0x490 &&& 1 = 1
  run : r 0x783 = 0
  onward : r 0x57 ≤ 0x28
  far : 0xC6B ≤ (hc r).P
  /-- A block on his left can push him a pixel over the screen's right edge, and his routine takes it back. -/
  spill : (hc r).D = 0xF0 → 0xC6C ≤ (hc r).P
  /-- Not on the pixel to the left of the level. -/
  world : (hc r).P < 0xFF00

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- With Right held he does not start to the left. -/
theorem onward_x (x : X) (st coll area : UInt8) (hc : coll &&& 1 = 1) (hv : x.v ≤ 0x28) : (stepX x st 1 area 0 0 5 1 coll).v < 0x80 := by
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  simp only [stepX, xPhysics, animSpeed, imposeFriction, tbl3, bne] at *
  bv_decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem hold_c (a : HC) (v lock lr : UInt8) (ok : v ≤ 0x28) (e : edge a = true) (s : shown a = true) (lo : 0xC6B ≤ a.P) (sp : a.D = 0xF0 → 0xC6C ≤ a.P) (hi : a.P < 0xCC3) :
    let b := Smb.Bound.SpeedPlay.scC (Smb.Bound.SpeedPlay.mvC a v) lock lr
    0xC6B ≤ b.P ∧ b.P ≤ 0xCC7 ∧ b.D ≠ 0xF0 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, shown, HC.L, HC.P, HC.D, HC.R, Smb.Bound.SpeedLink.pos16, Bool.and_eq_true, beq_iff_eq] at *
  simp only [Smb.Bound.SpeedPlay.scC, Smb.Bound.SpeedPlay.mvC, movePlayerHorizontally, HC.P, HC.L, HC.R, Smb.Bound.SpeedLink.pos16]
  bv_decide

set_option maxHeartbeats 4000000 in
theorem near_c (a : HC) (s : shown a = true) (lo : 0xC6B ≤ a.P) (w : a.P < 0xFF00) (h : q32 a < 836352) : a.P < 0xCC3 ∧ a.L < 0xFF00 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [shown, HC.L, HC.P, HC.D, Smb.Bound.SpeedLink.pos16, q32] at *
  bv_decide

theorem Ambling.near {r : Ram} (h : Ambling r) (p : pace r < 3267 * 256) : (hc r).P < 0xCC3 ∧ (hc r).L < 0xFF00 :=
  near_c _ h.steer.shown h.far h.world (UInt32.lt_iff_toNat_lt.2 p)

/-- What the pads and the task leave in `$0A` to `$0C`. -/
theorem auto_pads {r : Ram} (e5 : r 0x0E = 5) (dry : r 0x74E ≠ 0) (pad : r 0x6FC = 1) :
    moveRam r 0x0A = 0 ∧ moveRam r 0x0B = 0 ∧ moveRam r 0x0C = 1 := by
  have e : (r 0x0E == 0x0B) = false := by rw [e5]; decide
  have l : (r 0x74E == 0) = false := beq_eq_false_iff_ne.mpr dry
  have joy : ctrlInJoy r = 1 := by simp [ctrlInJoy, ctrlInClear, l, pad]
  have down : ctrlInDown r = false := by unfold ctrlInDown; rw [joy]; simp only [show (1 : UInt8) &&& 4 = 0 from rfl, bne_self_eq_false, Bool.false_and]
  have k (i : UInt16) (hi : i ∈ ([0x0A, 0x0B, 0x0C] : List UInt16)) : moveRam r i = ctrlInApply r i := by
    have s : stepRam (msPreApply (ctrlInApply r)) i = ctrlInApply r i :=
      step_keep r i (by revert hi; revert i; decide) (by revert hi; revert i; decide) (by revert hi; revert i; decide) (by revert hi; revert i; decide)
    rw [← s]
    unfold moveRam scrollApply
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
      · simp (config := { decide := true }) (disch := decide) only [relApply, Smb.Routine.scrollRam_frame]
        rfl
  refine ⟨?_, ?_, ?_⟩ <;> rw [k _ (by decide)] <;> simp (config := { decide := true }) [ctrlInApply, joy, down, e5]

theorem timer_kept (i : XPhysIn) (h : i.ab &&& 0x40 = 0) : (xPhysics i).runTimer = i.runTimer := by
  unfold xPhysics
  simp [h]

/-- Without B the running timer is not wound up. -/
theorem auto_timer {r : Ram} (e5 : r 0x0E = 5) (dry : r 0x74E ≠ 0) (pad : r 0x6FC = 1) : moveRam r 0x783 = r 0x783 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := auto_cells r e5 dry pad
  have k : xPhysApply (source r) 0x783 = r 0x783 := by
    unfold xPhysApply
    refine (Smb.Model.Play.Ram.set_same _ _ _).trans ?_
    rw [timer_kept _ (by show source r 0x0A &&& 0x40 = 0; rw [c6]; decide)]
    exact c4
  have s : stepRam (msPreApply (ctrlInApply r)) 0x783 = r 0x783 := by
    rw [← k]
    show stepRam (xPhysApply (source r)) 0x783 = _
    generalize xPhysApply (source r) = q
    have e : Ram.set q 0x789 0x18 0x783 = q 0x783 := Ram.set_ne _ _ (by decide)
    unfold stepRam
    rw [← e]
    cases q 0x1D == 0 <;> cases q 0x1D == 1 <;> simp only [Bool.cond_true, Bool.cond_false]
    · exact falling_keep _ _ (by decide)
    · exact jumpSwim_keep _ _ (by decide)
    · exact onGroundApply_keep _ _ (by decide)
    · exact onGroundApply_keep _ _ (by decide)
  rw [← s]
  unfold moveRam scrollApply
  simp (config := { decide := true }) (disch := decide) only [relApply, Smb.Routine.scrollRam_frame]
  rfl

/-- **His place behind his routine.** -/
theorem auto_place {a b : Ram} (h : Ambling a) (pad : a 0x6FC = 1) (dry : a 0x74E ≠ 0) (near : pace a < 3267 * 256) (st : Stepped a b) :
    0xC6B ≤ (hc b).P ∧ (hc b).P ≤ 0xCC7 ∧ (hc b).D ≠ 0xF0 ∧ (b 0x1D = 0 ∨ b 0x1D = 1 ∨ b 0x1D = 2) ∧ speed a ≤ 0x28 := by
  obtain ⟨hi, world⟩ := h.near near
  have ag := st.agree (steady st.dry h.steer)
  obtain ⟨lock, lr, hm⟩ := hc_move (r := a) st.dry.spring
  have hb := (agree_hc ag).trans hm
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := auto_cells a h.engine dry pad
  have step := Smb.Bound.Opening33.read_raw (source a)
  rw [Stride.source_x, c1, c2, c3, c4, c5, c6, c7, c8, h.run] at step
  have v80 : speed a < 0x80 := by
    have := onward_x (readX a) (a 0x1D) (a 0x490) (a 0x74E) h.free h.onward
    rw [← step] at this; exact this
  have ok := speed_ok h.steer.speed
  have v28 : speed a ≤ 0x28 := by
    revert ok v80; generalize speed a = v; unfold speedOk; intro ok v80; bv_decide
  have p := hold_c (hc a) (speed a) lock lr v28 h.steer.edge h.steer.shown h.far h.spill hi
  simp only at p
  rw [← hb] at p
  refine ⟨p.1, p.2.1, p.2.2, ?_, v28⟩
  have f := (move_falls' st.dry h.steer.falls (by rw [h.engine]; decide)).state
  rw [← moveRam_eq] at f
  rw [show b 0x1D = moveRam a 0x1D from ag 0x1D (by decide)]; exact f

/-- Pushed by a pixel to the right, or not. -/
theorem push_c (a : HC) (p : UInt16) (lo : 0xC6B ≤ a.P) (hi : a.P ≤ 0xCC7) (d : a.D ≠ 0xF0) (h : p = a.P ∨ p = a.P + 1) :
    0xC6B ≤ p ∧ (p - a.L = 0xF0 → 0xC6C ≤ p) ∧ p < 0xFF00 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [HC.L, HC.P, HC.D, Smb.Bound.SpeedLink.pos16] at *
  bv_decide

theorem px_P (r : Ram) : Push.px r = (hc r).P.toNat := by
  have e (a b : UInt8) : Smb.Bound.SpeedLink.pos16 a b = a.toUInt16 * 256 + b.toUInt16 := by simp only [Smb.Bound.SpeedLink.pos16]; bv_decide
  have := (r 0x6D).toNat_lt; have := (r 0x86).toNat_lt
  simp only [Push.px, hc, HC.P, e, UInt16.toNat_add, UInt16.toNat_mul, UInt8.toNat_toUInt16, UInt16.toNat_ofNat]
  omega

#print axioms auto_place
end Smb.Level.Play
