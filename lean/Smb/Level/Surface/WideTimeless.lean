import Smb.Level.Surface.WideAny
import Smb.Level.Surface.WideWhole

/-!
# `SightMove` at any time

`Stage.sight_move` counts frames, up to 1302, but only to know that he is short of pixel 3155 and how far the screen can be. Here he is short of pixel 3152.5 before the frame instead, and nothing is
asked of the time: `F` is `Brief`, which holds for the one step from 1300 to 1301.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level Smb.Level.Surface
open Smb.Bound.Opening33 (X)
open Smb.Bound.SpeedLink (HC hc)

/-- Short of pixel 3152.5 in "frame" 1300, and of 3155 behind it. -/
def Brief (n : Nat) (_ : X) (p : Nat) : Prop := 1300 ≤ n ∧ p < 807040 + 640 * (n - 1300)
theorem brief : Runner 3155 1301 Brief where
  move _ h f := by obtain ⟨d, _, hp, hd⟩ := f.succ; unfold Brief at *; omega
  short hn h := by unfold Brief at h; omega
  slow h := by unfold Brief at h; omega

variable {m : Nat} {c c' : Plan.Core}

/-- **A frame of normal control in `near`**, whenever it is. -/
theorem near_sight (E : Entry near.Between c) (g : Hale c.p.ram) (e8 : c.p.ram 0x0E = 8) (z7 : c.p.ram 0x747 = 0) (z0 : c.p.ram 0x70B = 0) (short : pace c.p.ram < 807040)
    (low : 2683 ≤ Scroll.screen c.p.ram) (high : Scroll.screen c.p.ram ≤ 3940) (t : Tick oneOne c m c') : SightStill c.p.ram c'.p.ram ∨ SightMove c.p.ram c'.p.ram := by
  have x := near_sight_checks.frame near_checks brief (n := 1300) (by decide) (c' := c') (m := m) E ⟨g, e8, z7, z0, fun _ _ => ⟨Nat.le_refl _, short⟩⟩ (b := 0) (l := 3940)
    ⟨fun i => i.elim, fun i => i.elim, low, high⟩ (fun i => i.elim) (by omega)
  rw [near_spec] at x
  exact x t

/-- **The same in `walk`**, the stage before it. -/
theorem walk_sight (E : Entry walk.Between c) (g : Hale c.p.ram) (e8 : c.p.ram 0x0E = 8) (z7 : c.p.ram 0x747 = 0) (z0 : c.p.ram 0x70B = 0) (short : pace c.p.ram < 807040)
    (load : Play.Behind walk.listEnd 3066 c.p.ram) (lead : Lead 384 c.p.ram) (high : Scroll.screen c.p.ram ≤ 3940) (t : Tick oneOne c m c') :
    SightStill c.p.ram c'.p.ram ∨ SightMove c.p.ram c'.p.ram := by
  have x := walk_sight_checks.frame walk_checks brief (n := 1300) (by decide) (c' := c') (m := m) E ⟨g, e8, z7, z0, fun _ _ => ⟨Nat.le_refl _, short⟩⟩ (b := 3066) (l := 3940)
    ⟨fun _ => load, fun _ => lead, Nat.zero_le _, high⟩ (fun _ => by decide) (by omega)
  rw [walk_spec] at x
  exact x t

/-- `pace` is his place, or that of the screen's edge. -/
theorem Whole.short {p : Nat} {r : Ram} (W : Whole p r) (hp : p ≤ 3200) (h : placeR r < 807040) : pace r < 807040 := by
  have l := W.low; have u := W.high
  have w : (hc r).L < 0xFF03 := UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)
  obtain ⟨a, b, c, d⟩ := dist_shown W.hale.firm.shown w (by omega)
  by_cases g : 1 ≤ Wide.dist r
  · have c := c (by omega)
    have := pace_gap (r := r) (by omega) w
    omega
  · have k : (hc r).D = 0 ∨ (hc r).D = 0xFFFF := by
      rcases Int.lt_or_le (Wide.dist r) 0 with n | n
      · exact .inr (d n)
      · exact .inl (UInt16.toNat_inj.1 (by have := c n; unfold gap at this; show _ = 0; omega))
    have e : ¬ ((hc r).D < 0x8000 ∧ 1 ≤ (hc r).D) := by rcases k with k | k <;> rw [k] <;> decide
    have s := (r 0x400).toNat_lt
    unfold pace q32
    rw [ite_eq_right e, UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_add]
    simp only [UInt16.toNat_toUInt32, UInt8.toNat_toUInt32, show (hc r).sub = r 0x400 from rfl, show (256 : UInt32).toNat = 256 from rfl, show (1 : UInt32).toNat = 1 from rfl]
    omega

/-- **Whoever is `Whole` stays it**, whenever the frame is, up to pixel 3152.5. -/
theorem near_whole {p : Nat} (hp : p ≤ 3200) (E : Entry near.Between c) (W : Whole p c.p.ram) (e8 : c.p.ram 0x0E = 8) (z7 : c.p.ram 0x747 = 0) (z0 : c.p.ram 0x70B = 0)
    (short : placeR c.p.ram < 807040) (low : 2683 ≤ Scroll.screen c.p.ram) (t : Tick oneOne c m c') (left : placeR c'.p.ram < p * 256) : Whole p c'.p.ram := by
  have e := screen_left c.p.ram
  have := W.high
  rcases near_sight E W.hale e8 z7 z0 (W.short hp short) low (by omega) t with h | h
  · exact whole_still W h
  · exact (whole_step (by omega) W h z0 e8 left).1

/-- **The same in `walk`.** -/
theorem walk_whole {p : Nat} (hp : p ≤ 3200) (E : Entry walk.Between c) (W : Whole p c.p.ram) (e8 : c.p.ram 0x0E = 8) (z7 : c.p.ram 0x747 = 0) (z0 : c.p.ram 0x70B = 0)
    (short : placeR c.p.ram < 807040) (load : Play.Behind walk.listEnd 3066 c.p.ram) (lead : Lead 384 c.p.ram) (t : Tick oneOne c m c') (left : placeR c'.p.ram < p * 256) :
    Whole p c'.p.ram := by
  have e := screen_left c.p.ram
  have := W.high
  rcases walk_sight E W.hale e8 z7 z0 (W.short hp short) load lead (by omega) t with h | h
  · exact whole_still W h
  · exact (whole_step (by omega) W h z0 e8 left).1

#print axioms near_sight
#print axioms walk_sight
#print axioms near_whole
#print axioms walk_whole
end Smb.Level.Surface.Wide
