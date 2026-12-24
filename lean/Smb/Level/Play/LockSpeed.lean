import Smb.Level.Play.LockFrame
import Smb.Level.Room.WideFar

/-!
# His speed while `$785` counts down

A push leaves `$785` = 16 and speed 0. From then on he gains at most 2 a frame to the right, so his speed is at most 2 (16 - `$785`) while `$785` is not 0 (`Slowed`). Every frame of normal
control keeps this (`LockMove.slowed`, `LockStill.slowed`), in any area. The step needs `$747` ≤ 1: with a larger one `$785` stands still.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.Opening33 (X readX raw source)
open Smb.Bound.SpeedLink (HC hc speedOk)
open Smb.Bound.SpeedPlay (scC mvC)
open Smb.Level.Room (lower)

def Slowed (r : Ram) : Prop := r 0x785 = 0 ∨ r 0x785 ≤ 16 ∧ (128 ≤ r 0x57 ∨ (r 0x57).toNat ≤ 2 * (16 - (r 0x785).toNat))

theorem scC_spd (a : HC) (lock lr : UInt8) : (scC a lock lr).spd = a.spd ∨ (scC a lock lr).spd = 0 := by
  unfold scC
  dsimp only
  generalize (_ || _) = b
  cases b
  · exact .inl rfl
  · exact .inr rfl

/-- **His speed behind his routine**: 0, to the left, at most 2, or at most 2 more than it was to the right. -/
theorem Stepped.speed {c d : Ram} (st : Stepped c d) (s : Steer c) (e8 : c 0x0E = 8) : d 0x57 ≥ 0x80 ∨ d 0x57 ≤ 2 ∨ c 0x57 < 0x80 ∧ d 0x57 ≤ c 0x57 + 2 := by
  have e0 : d 0x57 = moveRam c 0x57 := st.agree (steady st.dry s) 0x57 (by decide)
  obtain ⟨lock, lr, hm⟩ := hc_move st.dry.spring
  have e1 : moveRam c 0x57 = Stride.speed c ∨ moveRam c 0x57 = 0 := by
    have e : moveRam c 0x57 = (hc (moveRam c)).spd := rfl
    rw [e, hm]
    exact scC_spd (mvC (hc c) (Stride.speed c)) lock lr
  rcases e1 with e1 | e1 <;> rw [e0, e1]
  · have sp := Smb.Bound.Opening33.read_raw (source c)
    rw [Stride.source_x] at sp
    obtain ⟨_, _, c0E, _⟩ := source_cells c e8
    rw [c0E, e8] at sp
    have e : Stride.speed c = (Smb.Bound.Opening33.stepX (readX c) (source c 0x1D) (source c 0x0C) (source c 0x74E) (source c 0x0A) (source c 0x783) 8 (source c 0x6FC) (source c 0x490)).v := by
      rw [← sp]; rfl
    have := Room.stepX_speed (readX c) (source c 0x1D) (source c 0x0C) (source c 0x0A) (source c 0x783) (source c 0x6FC) (source c 0x490) (source c 0x74E) s.speed
      (by rw [← e]; exact speed_ok s.speed)
    rw [← e] at this; exact this
  · exact .inr (.inl (by decide))

/-- One frame of the count, without a push. -/
theorem slowed_step {t v w : UInt8} (h : t = 0 ∨ t ≤ 16 ∧ (128 ≤ v ∨ v.toNat ≤ 2 * (16 - t.toNat))) (s : w ≥ 0x80 ∨ w ≤ 2 ∨ v < 0x80 ∧ w ≤ v + 2) :
    lower t = 0 ∨ lower t ≤ 16 ∧ (128 ≤ w ∨ w.toNat ≤ 2 * (16 - (lower t).toNat)) := by
  by_cases z : t = 0
  · exact .inl (by rw [z]; rfl)
  · have h := h.resolve_left z
    have l : lower t = t - 1 := by unfold lower; rw [ite_eq_left (by simpa using z)]
    have e : (lower t).toNat + 1 = t.toNat := by
      rw [l]
      have : t - 1 + 1 = t := by clear h l; bv_decide
      have lt : t - 1 < 255 := by clear h l this; bv_decide
      have lt := UInt8.lt_iff_toNat_lt.1 lt
      have e := congrArg UInt8.toNat this
      rw [UInt8.toNat_add] at e
      simp only [show (255 : UInt8).toNat = 255 from rfl, show (1 : UInt8).toNat = 1 from rfl] at lt e
      omega
    have h1 := UInt8.le_iff_toNat_le.1 h.1
    simp only [show (16 : UInt8).toNat = 16 from rfl] at h1
    refine .inr ⟨UInt8.le_iff_toNat_le.2 (by simp only [show (16 : UInt8).toNat = 16 from rfl]; omega), ?_⟩
    rcases s with s | s | ⟨s1, s2⟩
    · exact .inl s
    · have := UInt8.le_iff_toNat_le.1 s
      simp only [show (2 : UInt8).toNat = 2 from rfl] at this
      exact .inr (by omega)
    · have s1 := UInt8.lt_iff_toNat_lt.1 s1
      have s2 := UInt8.le_iff_toNat_le.1 s2
      rw [UInt8.toNat_add] at s2
      simp only [show (2 : UInt8).toNat = 2 from rfl, show (0x80 : UInt8).toNat = 128 from rfl] at s1 s2
      rcases h.2 with g | g
      · have := UInt8.le_iff_toNat_le.1 g
        simp only [show (128 : UInt8).toNat = 128 from rfl] at this
        omega
      · exact .inr (by omega)

theorem slowed_drift {x y : Ram} (h : Slowed x) (d : Drift x y) (e : y 0x785 = x 0x785) : Slowed y := by
  unfold Slowed at *
  rw [e]
  refine h.imp id fun h => ⟨h.1, ?_⟩
  rcases d.speed with s | s
  · rw [s]; exact h.2
  · rw [s]; exact .inr (Nat.zero_le _)

/-- **A frame that is not paused keeps the bound.** -/
theorem LockMove.slowed {r r' : Ram} (h : LockMove r r') (b : Slowed r) (g : Hale r) (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) (m : r 0x747 ≤ 1) : Slowed r' := by
  obtain ⟨c, d, y, z, h1, _, h3, h4, h5, h6, h7, h8, h9⟩ := h.run
  have t : c 0x785 = lower (r 0x785) := by
    rcases h3 with h3 | h3
    · exact h3.2
    · exact absurd h3.1 (by revert m; generalize r 0x747 = u; intro m; bv_decide)
  have gc := h1.drift.hale g
  have s := h4.speed ⟨(h1.keep _ (by decide)).trans z0, gc.firm.edge, gc.firm.shown, gc.firm.speed, gc.firm.falls⟩ ((h1.keep _ (by decide)).trans e8)
  rw [h1.keep _ (by decide), ← (h5.col.1 0x57 (by decide) : y 0x57 = d 0x57)] at s
  have q : Slowed y := by
    unfold Slowed
    rw [h6, t]
    exact slowed_step b s
  refine slowed_drift ?_ h8 h9
  rcases h7 with rfl | ⟨_, rfl | ⟨p1, p2, _⟩⟩
  · exact q
  · exact q
  · exact .inr ⟨by rw [p2]; decide, .inr (by rw [p1]; exact Nat.zero_le _)⟩

/-- A paused one too. -/
theorem LockStill.slowed {r r' : Ram} (h : LockStill r r') (b : Slowed r) : Slowed r' := slowed_drift b h.still.drift h.side

#print axioms LockMove.slowed
end Smb.Level.Play
