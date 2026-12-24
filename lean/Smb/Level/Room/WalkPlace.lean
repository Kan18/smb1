import Smb.Level.Room.WalkStep

/-!
# The edges of a screen that stands still do not hold Mario

`Controls` asks that `ScrollHandler` does not put him back at an edge of the screen, in terms of the RAM behind his movement. With the screen
locked at the start of page 0 (`Parked`) this is so if the model has him at pixel 1 to 239 (`InPlace`), so that `Controls` follows from what
the movement model says (`controls_of`).
-/
namespace Smb.Level.Room
open Smb Smb.Plan Smb.Sim Smb.Model.Play Smb.Model.Game Smb.Movement Smb.Level.Play
open Smb.Bound Smb.Bound.LaunchMotion Smb.Bound.SurfaceTiming Smb.Bound.RoomPaths Smb.Bound.SpeedPlay
open Smb.Model.Game.BonusCoinLink (tR bufMapOf)
open Smb.Model.Game.BonusFrame (withA)
open Smb.Routine.BonusBufSub (preT)
set_option maxRecDepth 8000

/-- `Free`, and he is at pixel 1 to 239 behind the movement. -/
structure InPlace (B : Map) (x : In) (t : T) : Prop extends Free B x t where
  inside : 0x100 ≤ (preT x t).pos ∧ (preT x t).pos < 0xF000

/-- The screen is locked at the start of page 0, and play is as it is on dry land. -/
structure Parked (r : Ram) : Prop where
  locked : r 0x723 = 1
  leftPage : r 0x71A = 0
  left : r 0x71C = 0
  rightPage : r 0x71B = 0
  right : r 0x71D = 0xFF
  land : r 0x74E ≠ 0
  dry : r 0x704 = 0
  spring : r 0x70E = 0

def edgeCells : List UInt16 := [0x723, 0x71A, 0x71B, 0x71C, 0x71D]

/-- His movement leaves the screen alone. -/
theorem moved_edges (q : Ram) {i : UInt16} (hi : i ∈ edgeCells) : moved q i = q i := by
  have ck : edgeCells.all (fun i => !msW.contains i && !airW.contains i && !ogW.contains i && i != 0x789 && i != 0x499 && i != 0x45 &&
      i != 0x6FC && i != 0x0A && i != 0x0B && i != 0x0C) = true := by native_decide
  have h := List.all_eq_true.1 ck i hi
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ms, air⟩, og⟩, set⟩, box⟩, dir⟩, pad⟩, a⟩, b⟩, c⟩ := h
  have move : mvConc (prepared q) i = prepared q i := by
    unfold mvConc
    split
    · exact (onGroundApply_keep _ i og).trans (Ram.set_ne _ _ set)
    split
    · exact (jumpSwim_keep _ i air).trans (Ram.set_ne _ _ set)
    · exact (falling_keep _ i air).trans (Ram.set_ne _ _ set)
  change ctrl2Apply (mvConc (prepared q)) i = _
  simp only [ctrl2Apply, beq_eq_false_iff_ne.2 box, beq_eq_false_iff_ne.2 dir, Bool.false_and, Bool.cond_false, move]
  refine (msPreApply_keep _ _ ms).trans (ctrl_frame _ _ ?_ ?_ ?_ ?_) <;> exact beq_eq_false_iff_ne.2 ‹_›

/-- At pixel 1 to 239 of a locked page 0 neither edge holds him. -/
theorem edges_free {p : Ram} (k : p 0x723 = 1) (k1 : p 0x71A = 0) (k2 : p 0x71C = 0) (k3 : p 0x71B = 0) (k4 : p 0x71D = 0xFF)
    (page : p 0x6D = 0) (lo : 1 ≤ p 0x86) (hi : p 0x86 < 0xF0) :
    Exec.Routine.clampLeft p = false ∧ Exec.Routine.clampRight p = false := by
  have s : Exec.Routine.scrolls p = false := by simp [Exec.Routine.scrolls, k]
  have m (i : UInt16) (h1 : i ≠ 0x6FF) (h2 : i ≠ 0x775) : Exec.Routine.scrMid p i = p i := by
    simp [Exec.Routine.scrMid, s, h1, h2]
  have e1 : Exec.Routine.gxoR (Exec.Routine.scrMid p) 0 = Exec.Routine.offBits true 0xFF 0 (p 0x86) 0 := by
    simp only [Exec.Routine.gxoR, Exec.Routine.objX, Exec.Routine.objPage]
    rw [m 0x71D (by decide) (by decide), m 0x71B (by decide) (by decide), show ((0x86 + 0 : UInt8).toUInt16 &&& 0x7FF) = 0x86 by decide,
      show ((0x6D + 0 : UInt8).toUInt16 &&& 0x7FF) = 0x6D by decide, m 0x86 (by decide) (by decide), m 0x6D (by decide) (by decide), k3, k4, page]
  have e2 : Exec.Routine.gxoL (Exec.Routine.scrMid p) 0 = Exec.Routine.offBits false 0 0 (p 0x86) 0 := by
    simp only [Exec.Routine.gxoL, Exec.Routine.objX, Exec.Routine.objPage]
    rw [m 0x71C (by decide) (by decide), m 0x71A (by decide) (by decide), show ((0x86 + 0 : UInt8).toUInt16 &&& 0x7FF) = 0x86 by decide,
      show ((0x6D + 0 : UInt8).toUInt16 &&& 0x7FF) = 0x6D by decide, m 0x86 (by decide) (by decide), m 0x6D (by decide) (by decide), k1, k2, page]
  have ck : ((List.range 256).all fun n => let x := n.toUInt8
      let b := bif Exec.Routine.offBits true 0xFF 0 x 0 != 0 then Exec.Routine.offBits true 0xFF 0 x 0 else Exec.Routine.offBits false 0 0 x 0
      !(decide (1 ≤ x) && decide (x < 0xF0)) || (b &&& 0x80 == 0 && b &&& 0x20 == 0)) = true := by native_decide
  have h := List.all_eq_true.1 ck (p 0x86).toNat (List.mem_range.2 (UInt8.toNat_lt _))
  simp only [show (p 0x86).toNat.toUInt8 = p 0x86 from UInt8.ofNat_toNat, lo, hi, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.and_eq_true] at h
  have b : Exec.Routine.scrBits p &&& 0x80 = 0 ∧ Exec.Routine.scrBits p &&& 0x20 = 0 := by
    simp only [Exec.Routine.scrBits, Exec.Routine.gxoBits, e1, e2]
    exact ⟨beq_iff_eq.1 h.1, beq_iff_eq.1 h.2⟩
  exact ⟨by simp [Exec.Routine.clampLeft, b.1], by simp [Exec.Routine.clampRight, b.2]⟩

private theorem pos_cells {r : Ram} (lo : 0x100 ≤ (tR r).pos) (hi : (tR r).pos < 0xF000) : r 0x6D = 0 ∧ 1 ≤ r 0x86 ∧ r 0x86 < 0xF0 := by
  simp only [tR] at lo hi
  generalize r 0x6D = a at *; generalize r 0x86 = b at *; generalize r 0x400 = c at *
  bv_decide

/-! ## From `RoomPathsGuards`, where these are part of `Controls.motion` -/

private def speedOK (s : S) := (s.st = 0 ∨ s.st = 1 ∨ s.st = 2) ∧ s.vy + 0x40 < 0x80

private theorem updated_speed (s : S) (i : In) (h : speedOK s) :
    speedOK (timerSet (effectiveLR i s) i.b (Movement.jumpStart (heldA i) s)) := by
  have ok : speedOK (Movement.jumpStart (heldA i) s) := by
    unfold Movement.jumpStart
    split
    · refine ⟨Or.inr (Or.inl rfl),?_⟩
      generalize Movement.jumpClass s.abs = c
      rcases c with _|_|_|_|k <;> simp only [Movement.tbl5] <;> decide
    · exact h
  unfold timerSet
  split <;> exact ok

theorem mobile_of {q : Ram} (land : q 0x74E ≠ 0) (dry : q 0x704 = 0) (spring : q 0x70E = 0) (eng : q 0x0E = 8) (enabled : q 0x70B = 0)
    (states : q 0x1D = 0 ∨ q 0x1D = 1 ∨ q 0x1D = 2) (speed : q 0x9F + 0x40 < 0x80) : Mobile q := by
  have good : speedOK (tR (prepared q)).s := by
    rw [(prepared_project q eng land dry spring).1]
    exact updated_speed (tR q).s (input q) ⟨states, speed⟩
  have keep (i : UInt16) (hi : i ∈ ([0x704,0x70B,0x70E] : List UInt16)) : prepared q i = q i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;>
      exact (prepared_carried q _ (by decide)).trans (ctrl_frame _ _ (by decide) (by decide) (by decide) (by decide))
  have climb : ctrlInApply q 0x1D ≠ 3 := by
    rw [ctrl_frame _ _ (by decide) (by decide) (by decide) (by decide)]
    rcases states with e|e|e <;> rw [e] <;> decide
  exact ⟨eng,climb,(keep _ (by decide)).trans enabled,good.1,(keep _ (by decide)).trans dry,(keep _ (by decide)).trans spring,good.2⟩

private theorem withA_pos (t : T) (a : UInt8) : (withA t a).pos = t.pos := rfl

section
attribute [local irreducible] preT Smb.Bound.RoomPaths.moved tR withA Exec.Routine.clampLeft Exec.Routine.clampRight
/-- **`Controls`, from the model.** -/
theorem controls_of {q : Ram} {t : T} (p : Parked q) (eng : q 0x0E = 8) (enabled : q 0x70B = 0)
    (states : q 0x1D = 0 ∨ q 0x1D = 1 ∨ q 0x1D = 2) (speed : q 0x9F + 0x40 < 0x80) (timed : tR q = terrainTimers t) {B : Map}
    (h : InPlace B (input q) t) : Controls q := by
  -- the pose behind the movement
  have pose : tR (moved q) = withA (preT (input q) t) t.s.prevA := by
    have step := to_preT noFns q t timed eng p.land p.dry p.spring enabled states speed
    rwa [motion_eq noFns (mobile_of p.land p.dry p.spring eng enabled states speed)] at step
  have e : (tR (moved q)).pos = (preT (input q) t).pos := by rw [pose, withA_pos]
  obtain ⟨a, b, c⟩ := pos_cells (r := moved q) (by rw [e]; exact h.inside.1) (by rw [e]; exact h.inside.2)
  have k {i} (hi : i ∈ edgeCells) : moved q i = q i := moved_edges q hi
  obtain ⟨l, r⟩ := edges_free ((k (by decide)).trans p.locked) ((k (by decide)).trans p.leftPage) ((k (by decide)).trans p.left)
    ((k (by decide)).trans p.rightPage) ((k (by decide)).trans p.right) a b c
  exact ⟨p.land, p.dry, p.spring, enabled, states, speed, l, r⟩
end

#print axioms controls_of
end Smb.Level.Room
