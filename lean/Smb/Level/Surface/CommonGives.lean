import Smb.Level.Surface.CommonPath
import Smb.Level.Surface.TenLeg
import Smb.Level.Surface.BriskFar

/-!
# What the common class says in normal control

The fields of `Wide.Gives`, from `Path`.
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Bound.SpeedLink (HC hc)
open Smb.Level.Surface.Steer (Fit8 FitE)

variable {n q : Nat} {c c' : Plan.Core}

/-- With room on the screen `FitE` is `Fit8`. -/
theorem _root_.Smb.Level.Surface.Steer.FitE.room {r : Ram} (f : FitE r) (W : Wide.Whole 3162 r) (lo : 791040 ≤ placeR r) (g : Wide.gap r ≤ 236) : Fit8 r :=
  have i : Inside r := by
    have a := f.gap lo
    have b := (W.dist (by decide)).2.2 (by omega)
    constructor
    · rw [UInt16.le_iff_toNat_le]; show 4 ≤ Wide.gap r; omega
    · rw [UInt16.le_iff_toNat_le]; exact g
  ⟨⟨f.airy, f.state, f.grounded, f.speed, f.edge, f.world, i, f.page, f.top⟩, f.map⟩

theorem Path.fit8 {Set : Plan.Core → Prop} (G : Given q Set) (s : Set c) (h : Path n q c) (lo : 791040 ≤ placeR c.p.ram) (g : Wide.gap c.p.ram ≤ 236) : Fit8 c.p.ram :=
  (h.fitE (G.charts s h).ground).room h.wide lo g

theorem Path.maps (h : Path n q c) : Mapping c.p.ram := h.laid.map

theorem Path.herded (h : Path n q c) (hq : q < 1416) : Unit.Herded q c := .inl ⟨n, by have := h.roamed.clock; omega, h.roamed⟩

theorem Path.brisk (h : Path n q c) (hn : n ≤ 401) (one : c.p.ram 0xB5 = 1) (lo : 805888 ≤ placeR c.p.ram) : FrontOf.Brisk (footOf c.p.ram) :=
  h.way.brisk hn h.rove h.aloft.toAiry one (by omega)

theorem Path.wider (h : Path n q c) (t : Tick oneOne c 1 c') (e8 : c'.p.ram 0x0E = 8) (left : placeR c'.p.ram < 809472) (lo : 791040 ≤ placeR c.p.ram) (g : Wide.gap c.p.ram ≤ 236) :
    placeR c.p.ram ≤ placeR c'.p.ram + 896 ∧ Wide.gap c'.p.ram ≤ Wide.gap c.p.ram + 4 ∧ (c'.p.ram 9 = c.p.ram 9 → Wide.gap c'.p.ram = Wide.gap c.p.ram) ∧
      Scroll.screen c.p.ram ≤ Scroll.screen c'.p.ram := by
  have W := h.wide
  rcases h.sights t e8 with s | s
  · obtain ⟨d, l, p⟩ := Wide.dist_drift s.still.drift
    have e : Wide.gap c'.p.ram = Wide.gap c.p.ram := by
      unfold Wide.gap hc HC.D HC.P HC.L; simp only [s.still.drift.own 0x6D (by decide), s.still.drift.own 0x86 (by decide), s.still.drift.own 0x71A (by decide), s.still.drift.own 0x71C (by decide)]
    exact ⟨by omega, by omega, fun _ => e, by rw [screen_left, screen_left, l]; exact Nat.le_refl _⟩
  · obtain ⟨W', _, p, l, d1, d2⟩ := Wide.whole_step (by decide) W s h.play.size h.play.mode (by omega)
    have a := (W.dist (by decide))
    have b := (W'.dist (by decide))
    have u := W'.high
    have pl := Wide.place_px c.p.ram
    have pl' := Wide.place_px c'.p.ram
    have hi := W.high
    have a := a.2.2 (by omega)
    have b := b.2.2 (by omega)
    refine ⟨p, by omega, fun k => ?_, by rw [screen_left, screen_left]; exact l⟩
    rw [s.count] at k
    exact absurd k (by generalize c.p.ram 9 = v; bv_decide)

#print axioms Path.wider
end Smb.Level.Surface.Common
