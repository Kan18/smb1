import Smb.Level.Move
import Smb.Bound.Opening33Step
import Smb.Sim.SpikeInv
import Smb.Routine.Scroll

/-!
# Mario's vertical speed stays in the range his routine is made for

`vOk` relates the speed `$9F`, its fraction `$433` and the gravity `$70A` of a fall. `moveRam` keeps it, whatever the pad
says, and it is what `Thru.move` asks for (`falls_walks`). True in every level where Mario is dry and on no springboard.
-/
namespace Smb.Level.Fall
open Smb.Model.Play Smb.Sim Smb.Bound.SpeedPlay Smb.Bound.Opening33

def vOk (v f d : UInt8) : Bool :=
  (d == 0 || d == 0x28 || d == 0x60 || d == 0x70 || d == 0x90) &&
  (0xF8 ≤ v || v ≤ 3 || v == 4 && f < 0x80 || v == 5 && f < 0x10 && d == 0x90)

/-- The cells that decide his state in the air. -/
structure Falls (r : Ram) : Prop where
  speed : vOk (r 0x9F) (r 0x433) (r 0x70A) = true
  state : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2

/-- What an area says once and for all: he is dry and on no springboard. -/
structure Dry (r : Ram) : Prop where
  swim : r 0x704 = 0
  spring : r 0x70E = 0

theorem jump_vals (x : UInt8) :
    let c := jumpClass 0 0 x
    vOk (tbl7 0xFC 0xFC 0xFC 0xFB 0xFB 0xFE 0xFF c) (tbl7 0x00 0x00 0x00 0x00 0x00 0x80 0x00 c) (tbl7 0x70 0x70 0x60 0x90 0x90 0x0A 0x09 c) = true := by
  simp only [jumpClass, tbl7, vOk]
  bv_decide

theorem jumpClass_dry (w x : UInt8) : jumpClass 0 w x = jumpClass 0 0 x := by
  unfold jumpClass; simp only [ne_eq, not_true_eq_false, if_false]

theorem jump_frame (r : Ram) (i : UInt16) (h : i ∉ ([0x782, 0x416, 0x433, 0x707, 0x708, 0x1D, 0x706, 0x709, 0x70A, 0x9F, 0xFF] : List UInt16)) :
    jumpApply r i = r i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  unfold jumpApply
  split
  · simp only [Ram.set_ne _ _ h.1, Ram.set_ne _ _ h.2.1, Ram.set_ne _ _ h.2.2.1, Ram.set_ne _ _ h.2.2.2.1, Ram.set_ne _ _ h.2.2.2.2.1,
      Ram.set_ne _ _ h.2.2.2.2.2.1, Ram.set_ne _ _ h.2.2.2.2.2.2.1, Ram.set_ne _ _ h.2.2.2.2.2.2.2.1, Ram.set_ne _ _ h.2.2.2.2.2.2.2.2.1,
      Ram.set_ne _ _ h.2.2.2.2.2.2.2.2.2.1, Ram.set_ne _ _ h.2.2.2.2.2.2.2.2.2.2]
  · rfl

theorem jump_falls {r : Ram} (dry : r 0x704 = 0) (f : Falls r) : Falls (jumpApply r) := by
  unfold jumpApply
  split
  · have e : jumpStart (jumpInOf r) = ⟨tbl7 0x00 0x00 0x00 0x00 0x00 0x80 0x00 (jumpClass 0 0 (r 0x700)),
        tbl7 0x20 0x20 0x1E 0x28 0x28 0x0D 0x04 (jumpClass 0 0 (r 0x700)), tbl7 0x70 0x70 0x60 0x90 0x90 0x0A 0x09 (jumpClass 0 0 (r 0x700)),
        tbl7 0xFC 0xFC 0xFC 0xFB 0xFB 0xFE 0xFF (jumpClass 0 0 (r 0x700)), if r 0x754 = 0 then 0x01 else 0x80⟩ := by
      unfold jumpStart
      simp only [jumpInOf, dry, jumpClass_dry, ne_eq, not_true_eq_false, false_and, if_false]
    have v := jump_vals (r 0x700)
    refine ⟨?_, .inr (.inl rfl)⟩
    rw [e]; exact v
  · exact f

theorem phys_frame (r : Ram) (i : UInt16) (h : i ∉ ([0x450, 0x456, 0x702, 0x701, 0x783] : List UInt16)) : xPhysApply r i = r i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  unfold xPhysApply
  simp only [Ram.set_ne _ _ h.1, Ram.set_ne _ _ h.2.1, Ram.set_ne _ _ h.2.2.1, Ram.set_ne _ _ h.2.2.2.1, Ram.set_ne _ _ h.2.2.2.2]

theorem Falls.congr {r r' : Ram} (f : Falls r) (h : ∀ i ∈ ([0x9F, 0x433, 0x70A, 0x1D] : List UInt16), r' i = r i) : Falls r' := by
  refine ⟨?_, ?_⟩
  · rw [h 0x9F (by decide), h 0x433 (by decide), h 0x70A (by decide)]; exact f.speed
  · rw [h 0x1D (by decide)]; exact f.state

/-- The state in which the moves themselves start. -/
theorem pre_falls {r : Ram} (d : Dry r) (f : Falls r) : Falls (xPhysApply (source r)) := by
  have g : Falls (crouchApply (ctrlInApply r)) := f.congr (by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp (config := { decide := true }) [crouchApply, ctrlInApply])
  have s : crouchApply (ctrlInApply r) 0x704 = 0 := by
    rw [← d.swim]; simp (config := { decide := true }) [crouchApply, ctrlInApply]
  exact (jump_falls s g).congr fun i hi => phys_frame _ i (by revert i; decide)

theorem pre_same (r : Ram) (i : UInt16) (h : i ∈ ([0x70B, 0x70E, 0x704, 0x0E] : List UInt16)) : xPhysApply (source r) i = r i := by
  rw [phys_frame _ i (by revert i; decide)]
  unfold source
  rw [jump_frame _ i (by revert i; decide)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp (config := { decide := true }) [crouchApply, ctrlInApply]

theorem vOk_small {v f d : UInt8} (h : vOk v f d = true) : v + 0x40 < 0x80 := by
  simp only [vOk] at h; bv_decide

theorem walks {r : Ram} (d : Dry r) (f : Falls r) (size : r 0x70B = 0) : Walks (msPreApply (ctrlInApply r)) := by
  have g := pre_falls d f
  show Walks (xPhysApply (source r))
  exact ⟨g.state, (pre_same r _ (by decide)).trans size, (pre_same r _ (by decide)).trans d.spring, (pre_same r _ (by decide)).trans d.swim,
    vOk_small g.speed⟩

/-! ## A run through the air -/

theorem grav_ok (v f d : UInt8) (h : vOk v f d = true) (d' : UInt8) (hd : v < 0x80 → d' = d) :
    let w := Smb.Routine.gravityVel 0 d' 0 4 ((v.toUInt16 <<< 8) ||| f.toUInt16)
    vOk (w >>> 8).toUInt8 w.toUInt8 d = true := by
  simp only [vOk, Smb.Routine.gravityVel] at *
  bv_decide

theorem air_falls {r : Ram} (f : Falls r) (n : r 0x0E ≠ 0x0B) (hd : r 0x9F < 0x80 → r 0x709 = r 0x70A) : Falls (airApply r) := by
  let r1 := if r 0x0C = 0 then r else fricApply (r 0x0C) r
  let r2 := (mphApply r1).set 0x6FF (mphOf r1).a
  have k (i : UInt16) (h : i ∉ ([0x705, 0x57, 0x700, 0x400, 0x86, 0x6D, 0x6FF] : List UInt16)) : r2 i = r i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp only [r2]
    rw [Ram.set_ne _ _ h.2.2.2.2.2.2, mphApply_frame _ _ h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1]
    simp only [r1]; split
    · rfl
    · exact fric_frame _ _ _ h.1 h.2.1 h.2.2.1
  have e : airApply r = gravApply r2 := by
    show gravApply (if r 0x0E = 0x0B then r2.set 0x709 0x28 else r2) = _
    rw [ite_eq_right n]
  rw [e]
  have g (i : UInt16) (h : i ∈ ([0x70A, 0x1D] : List UInt16)) : gravApply r2 i = r i := by
    rw [grav_frame _ _ (by revert i; decide) (by revert i; decide) (by revert i; decide) (by revert i; decide) (by revert i; decide)]
    exact k i (by revert i; decide)
  have y : Smb.Routine.yvel16 r2 0 = ((r 0x9F).toUInt16 <<< 8) ||| (r 0x433).toUInt16 := by
    show ((r2 0x9F).toUInt16 <<< 8) ||| (r2 0x433).toUInt16 = _
    rw [k 0x9F (by decide), k 0x433 (by decide)]
  have v := grav_ok (r 0x9F) (r 0x433) (r 0x70A) f.speed (r 0x709) hd
  refine ⟨?_, by rw [g 0x1D (by decide)]; exact f.state⟩
  rw [g 0x70A (by decide)]
  have a : gravApply r2 0x9F = (Smb.Routine.gravityVel 0 (r2 0x709) 0 4 (Smb.Routine.yvel16 r2 0) >>> 8).toUInt8 := rfl
  have b : gravApply r2 0x433 = (Smb.Routine.gravityVel 0 (r2 0x709) 0 4 (Smb.Routine.yvel16 r2 0)).toUInt8 := rfl
  rw [a, b, y, k 0x709 (by decide)]
  exact v

theorem raw_falls {r : Ram} (f : Falls r) (n : r 0x0E ≠ 0x0B) : Falls (mvConc r) := by
  have s (i : UInt16) (h : i ≠ 0x789) : Ram.set r 0x789 0x18 i = r i := Ram.set_ne _ _ h
  have f' : Falls (Ram.set r 0x789 0x18) := f.congr fun i hi => s i (by revert i; decide)
  have n' : Ram.set r 0x789 0x18 0x0E ≠ 0x0B := by rw [s _ (by decide)]; exact n
  unfold mvConc
  generalize Ram.set r 0x789 0x18 = q at *
  have set9 (v : UInt8) : Falls (Ram.set q 0x709 v) := f'.congr fun i hi => Ram.set_ne _ _ (by revert i; decide)
  have n9 (v : UInt8) : Ram.set q 0x709 v 0x0E ≠ 0x0B := by rw [Ram.set_ne _ _ (by decide)]; exact n'
  have eq9 : Ram.set q 0x709 (q 0x70A) 0x709 = Ram.set q 0x709 (q 0x70A) 0x70A := by
    rw [Ram.set_ne (i := 0x70A) _ _ (by decide)]; exact Ram.set_same _ _ _
  split
  · exact f'.congr fun i hi => onGroundApply_keep _ _ (by revert i; decide)
  split
  · unfold jumpSwimApply jsPreApply
    split
    · exact air_falls (set9 _) (n9 _) fun _ => eq9
    · rename_i h
      refine air_falls f' n' fun h' => absurd ?_ h
      unfold airFall
      rw [decide_eq_true h', Bool.true_or]
  · exact air_falls (set9 _) (n9 _) fun _ => eq9

/-- **`moveRam` keeps the range.** -/
theorem move_falls {r : Ram} (d : Dry r) (f : Falls r) (n : r 0x0E = 8) : Falls (relApply (scrollApply (ctrl2Apply (raw (source r))))) := by
  have g : Falls (raw (source r)) := raw_falls (pre_falls d f) (by rw [pre_same r _ (by decide), n]; decide)
  refine g.congr fun i hi => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  unfold scrollApply
  rcases hi with rfl | rfl | rfl | rfl <;>
    · simp (config := { decide := true }) (disch := decide) only [relApply, Smb.Routine.scrollRam_frame]
      rfl

end Smb.Level.Fall
