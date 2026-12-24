import Smb.Level.Surface.SkyFrame
import Smb.Level.Surface.WideStart

/-!
# From the exit pipe on he is less than 248 pixels above the screen

`sky_carry : Carry (fun _ _ c => High c.p.ram) Sky`, the third argument of `posed_carry`. What is carried is `High` of `SkyClimb`; one frame is `High.frame`, and at the exit pipe he stands on the screen.
Of `Known` only `sound`, `roamed` and `$B5` at most 1 are used.

`High` says more than `Sky`: with `$B5` = 0, `$CE` is `$8D` or more (`High.top`), so he is at most 115 pixels above the screen. `room_top` is the field `top` of `Room8 k`.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Smb.Level.Surface.Unit Smb.Level.Surface.Soon
open Smb.Level.Room (Risen)
open Smb.Level.Surface.Skies (High Slow)

open Smb.Bound.Sweep (eqByte) in
private theorem arrival_high : ([(0xCE, 0x90), (0x416, 0), (0xB5, 1), (0x9F, 0), (0x433, 0), (0x70A, 0x28)] : List (UInt16 × UInt8)).all
    (fun d => eqByte Smb.Bound.Sweep.Rise.arrival.g d.1 d.2) = true := by native_decide

/-- At the exit pipe he stands on the screen. -/
theorem risen_high {c : Plan.Core} (h : Risen c) : High c.p.ram := by
  have w {a : UInt16} {v : UInt8} (m : (a, v) ∈ ([(0xCE, 0x90), (0x416, 0), (0xB5, 1), (0x9F, 0), (0x433, 0), (0x70A, 0x28)] : List (UInt16 × UInt8))) : c.p.ram a = v :=
    h.fits.byte (List.all_eq_true.1 arrival_high (a, v) m)
  refine Slow.high ⟨⟨by rw [w (a := 0x70A) (v := 0x28) (by simp)]; decide, .inr ?_⟩, .inr ?_⟩ ?_ ?_
  · rw [w (a := 0x9F) (v := 0) (by simp), w (a := 0x433) (v := 0) (by simp)]; decide
  · rw [w (a := 0x9F) (v := 0) (by simp)]; decide
  · rw [w (a := 0xB5) (v := 1) (by simp)]; decide
  · unfold tall
    rw [w (a := 0xB5) (v := 1) (by simp), w (a := 0xCE) (v := 0x90) (by simp), w (a := 0x416) (v := 0) (by simp)]; decide

/-- One frame from a state that is `Known`. -/
theorem Known.high {k q : Nat} {c c' : Plan.Core} (K : Known k q c) (h : High c.p.ram) {m : Nat} (t : Tick oneOne c m c') (e8 : c'.p.ram 0x0E = 8) : High c'.p.ram := by
  obtain ⟨n, hn, R⟩ := K.roamed
  exact h.frame Falling.run_checked (by omega) R.entry K.sound R.herd K.posed.footing.2 m c' t e8

/-- **`High` is carried from the exit pipe, and says that `$CE` is `$8D` or more when `$B5` is 0.** -/
theorem high_carry : Carry (fun _ _ c => High c.p.ram) fun r => r 0xB5 = 0 → 0x8D ≤ r 0xCE where
  start _ h := risen_high h
  stay _ K z t _ e8 _ _ := K.high z t e8
  next _ K z t _ e8 _ _ := K.high z t e8
  says z := z.top

/-- **`Sky` is carried**: the third argument of `posed_carry`. -/
theorem sky_carry : Carry (fun _ _ c => High c.p.ram) Sky :=
  { high_carry with says := fun z b => UInt8.le_trans (by decide) (z.top b) }

/-- The field `top` of `Room8 k`, for every `k`. -/
theorem room_top {r : Ram} (h : High r) (k : Nat) (b : r 0xB5 = 0) : 81 ≤ (r 0xCE).toNat + 9 * k := by
  have : 141 ≤ (r 0xCE).toNat := UInt8.le_iff_toNat_le.1 (h.top b)
  omega

example {A B D : Nat → Smb.Level.Cls} (a : Carry A Footing) (b : Carry B Inside) (d : Carry D Flat) := posed_carry a b sky_carry d

#print axioms sky_carry
#print axioms high_carry
#print axioms room_top
end Smb.Level.Surface.Wide
