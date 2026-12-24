import Smb.Level.Surface.PoleGround

/-!
# `Grounded` and `Sprung` for the count by the pole, carried from frame to frame

`Fit r`: `Footed r`, and from pixel 3150 on `From (footOf r)`. `Fit.next` keeps it, `Fit.high` starts it, and `Fit.sprung`, `Fit.grounded` are what `at_pole` asks for.
`Floor.under` and `Site.under` give the floor under his foot.
-/
namespace Smb.Level.Surface.Soon
open Smb Smb.Model.Play Smb.Sim Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Stride Smb.Level.Surface
open Smb.Level.Surface.Falling (Airy)
open Smb.Level.Surface.Round (Sane)
open Smb.Bound.Opening33 (readX)

variable {r q r' : Ram}

/-! ## The floor under his foot -/

theorem col_range (P c0 c1 : UInt16) (h : P < 0xFF00) (l0 : c0 < 0xFF0) (l1 : c1 < 0xFF0) (a : c0 * 16 ≤ P + 3) (b : P + 3 ≤ c1 * 16 + 15) :
    c0 ≤ (P + 3) >>> 4 ∧ (P + 3) >>> 4 ≤ c1 := by constructor <;> bv_decide

theorem page_nat (a b : UInt8) : (a.toUInt16 <<< 8 ||| b.toUInt16).toNat = a.toNat * 256 + b.toNat := by
  have e : a.toUInt16 <<< 8 ||| b.toUInt16 = a.toUInt16 * 256 + b.toUInt16 := by bv_decide
  have := a.toNat_lt; have := b.toNat_lt
  rw [e, UInt16.toNat_add, UInt16.toNat_mul]
  simp only [UInt8.toNat_toUInt16]
  rw [show (256 : UInt16).toNat = 256 from rfl]; omega

/-- **From the map**: his place is over the columns `c0` to `c1`. For `Floor 184 204` that is pixel 2941 to 3276. -/
theorem Floor.under {c0 c1 : UInt16} (h : Floor c0 c1 r) (l0 : c0.toNat < 0xFF0) (l1 : c1.toNat < 0xFF0) (lo : (c0.toNat * 16 : Int) * 256 ≤ placeR r + 768)
    (hi : placeR r < (c1.toNat * 16 + 13 : Int) * 256) : Under r := by
  intro _
  have e := page_nat (r 0x6D) (r 0x86)
  have p : placeR r = 65536 * (r 0x6D).toNat + 256 * (r 0x86).toNat + (r 0x400).toNat := by unfold placeR; omega
  have := (r 0x400).toNat_lt; have := (r 0x86).toNat_lt
  unfold footCol
  generalize ((r 0x6D).toUInt16 <<< 8 ||| (r 0x86).toUInt16) = P at *
  have k3 : (P + 3).toNat = P.toNat + 3 := by rw [UInt16.toNat_add, show (3 : UInt16).toNat = 3 from rfl]; omega
  have m0 : (c0 * 16).toNat = c0.toNat * 16 := by rw [UInt16.toNat_mul, show (16 : UInt16).toNat = 16 from rfl]; omega
  have m1 : (c1 * 16 + 15).toNat = c1.toNat * 16 + 15 := by
    rw [UInt16.toNat_add, UInt16.toNat_mul, show (16 : UInt16).toNat = 16 from rfl, show (15 : UInt16).toNat = 15 from rfl]; omega
  have := col_range P c0 c1 (UInt16.lt_iff_toNat_lt.2 (by change P.toNat < 0xFF00; omega)) (UInt16.lt_iff_toNat_lt.2 l0) (UInt16.lt_iff_toNat_lt.2 l1)
    (UInt16.le_iff_toNat_le.2 (by rw [m0, k3]; omega)) (UInt16.le_iff_toNat_le.2 (by rw [m1, k3]; omega))
  exact h _ this.1 this.2

theorem site_cell (x : UInt8) (x1 : 0x40 ≤ x) (x2 : x < 0x80) : footing (floorCell ((((0x0C : UInt8).toUInt16 <<< 8 ||| x.toUInt16) + 3) >>> 4)) = true ∧
    poleMap (floorCell ((((0x0C : UInt8).toUInt16 <<< 8 ||| x.toUInt16) + 3) >>> 4)) = 0x54 := by
  unfold footing poleMap floorCell; constructor <;> bv_decide

/-- By the pole `Site` has the floor. -/
theorem Site.under (t : Site r) : Under r := by
  intro _
  have k := site_cell (r 0x86) t.x1 t.x2
  unfold footCol
  rw [t.page, t.low _ k.1]; exact k.2

/-! ## Carried -/

/-- **`Footed`, and from pixel 3150 on a state of the paths.** -/
structure Fit (r : Ram) : Prop where
  footed : Footed r
  near : r 0xB5 = 1 → 3150 * 256 ≤ placeR r → From (footOf r)

theorem Fit.high (h : r 0xB5 = 1 → (airOf r).p < 0xA200) (place : placeR r < 3150 * 256) : Fit r := ⟨.high h, fun _ k => by omega⟩
theorem Fit.stands (h : r 0x1D = 0) (f : (airOf r).p < 0xB100) (place : placeR r < 3150 * 256) : Fit r := ⟨.stands h f, fun _ k => by omega⟩

theorem Fit.grounded (h : Fit r) (one : r 0xB5 = 1) : Grounded r := h.footed.ground one

theorem Fit.sprung (h : Fit r) (one : r 0xB5 = 1) (up : Rising r) : Sprung r := by
  by_cases p : placeR r < 3150 * 256
  · exact .inl ⟨p, h.footed.lift one up⟩
  · exact .inr ⟨fun _ => spotOf r, 0, h.near one (by omega), fun i hi => absurd hi (Nat.not_lt_zero i), rfl⟩

/-- **The start of the count at any of these frames.** -/
theorem Fit.from (h : Fit r) (one : r 0xB5 = 1) (a : Airy r) (sane : Sane (readX r)) (place : placeR r < 807168) : From (footOf r) :=
  from_ram a sane place (h.grounded one) (h.sprung one)

/-- **One run keeps `Fit`**, up to the place the count starts at. -/
theorem Fit.next (h : Fit r) (g : Run r q r') (f : r 0xB5 = 1 → q 0xB5 = 1 → Frame r q r') (sane : 3100 * 256 ≤ placeR r → Sane (readX r))
    (sane' : 3100 * 256 ≤ placeR r' → Sane (readX r')) (air' : Airy r') (place : placeR r < 807168) (place' : placeR r' < 807168) : Fit r' := by
  have ft := h.footed.next g
  refine ⟨ft, fun one' far => ?_⟩
  by_cases up : Rising r'
  · have one : q 0xB5 = 1 := g.page.symm.trans one'
    have o : r 0xB5 = 1 := by
      by_cases o : r 0xB5 = 1
      · exact o
      · have := g.sink.enters o one
        rw [← g.rises up] at this
        have k := up.2.2
        generalize (airOf r').p = p at *; exfalso; bv_decide
    have F := f o one
    have st := place_step F.moves F.move
    have := F.push
    have := F.gain
    have start := h.from o g.air (sane (by omega)) place
    exact start.next (F.goes start.inv ⟨by omega, by omega⟩)
  · exact from_ram air' (sane' (by omega)) place' (ft.ground one') fun k => absurd k up

/-- **What `at_pole` leaves open is closed.** -/
theorem Fit.at_pole {c : Plan.Core} (h : Fit c.p.ram) (one : c.p.ram 0xB5 = 1) (p : Unit.AtPole c) (a : Airy c.p.ram) (i : Inside c.p.ram)
    (world : (Smb.Bound.SpeedLink.hc c.p.ram).L < 0xFF00) : placeR c.p.ram < 807168 ∧ (placeR c.p.ram < 802688 ∨ From (footOf c.p.ram)) :=
  Unit.at_pole p a i world (h.grounded one) (h.sprung one)

/-- **`grab_ninth` with `Fit` for `Grounded`, `Sprung` and `From`.** That he is on the screen is proved first, so `Fit` is enough as it stands. -/
theorem grab_fit {w p : Nat → Ram} {n : Nat} (h0 : Fit (w 0)) (hn : Fit (w n)) (place : placeR (w 0) < 807168) (sane : placeR (w 0) < 802688 ∨ Sane (readX (w 0)))
    (sink : ∀ i, i ≤ n → Sink (w i) (p i)) (keep : ∀ i, i < n → tall (w (i + 1)) ≤ tall (p i))
    (path : ∀ i, i < n → w i 0xB5 = 1 → p i 0xB5 = 1 → Frame (w i) (p i) (w (i + 1))) (M : w n 0xB5 = 1 → Moves (w n))
    (air0 : Airy (w 0)) (air : Airy (w n)) (t : Site (p n)) (h : Holds (p n)) (low : 0xA2 ≤ Smb.Sim.SideClimb.sideInput (p n) 0xCE) : 8 ≤ n := by
  refine Nat.le_of_not_lt fun small => ?_
  have ce : 0xA0 ≤ p n 0xCE := by
    rcases u8_split (p n 0xCE) 0xA0 with k | k
    · have b : Above (p n) := ⟨t.high, t.page, t.x1, t.x3, k, t.spring, t.size, t.crouch, t.dry, t.screen, t.live, t.engine⟩
      exact (u8_absurd (by have := b.beside.y; bv_decide : Smb.Sim.SideClimb.sideInput (p n) 0xCE < 0xA2) low).elim
    · exact k
  have s := on_screen (by omega) sink keep t.screen (cat_a0 _ _ ce)
  have start : placeR (w 0) < 802688 ∨ From (footOf (w 0)) := sane.imp id fun k => h0.from (s 0 (Nat.zero_le n)).1 air0 k place
  exact absurd (grab_ninth place (fun _ => start) sink keep path M air (hn.grounded (s n (Nat.le_refl n)).1) t h low) (by omega)

#print axioms Floor.under
#print axioms Fit.next
#print axioms Fit.at_pole
#print axioms grab_fit
end Smb.Level.Surface.Soon
