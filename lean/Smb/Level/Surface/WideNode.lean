import Smb.Level.Surface.WideScreen

/-!
# From the exit pipe to `Fitted` at the node

`start_eight`: small Mario at the node of pixel 3155 (`ShortAt`), at pixel 3132.5 or more, is in `Eight 0 n` with `TrailBelow 807088`, `Fit8` and `Mapping`, or it is charge 1416 or later;
`start_fitted` puts them together with his room on the screen. What they ask for is a class that carries `Posed` and `Opened`, the map's rows 0 to 7: `posed_whole` is one, with no premise left.
The one hypothesis that is still about the node is `lane`: he is below pixel 3152.7.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level Smb.Level.Surface Smb.Level.Surface.Unit Smb.Level.Surface.Soon
open Smb.Bound.SpeedLink (HC hc)
open Smb.Level.Surface.Skies (High)
open Smb.Level.Surface.Steer (Eight Fit8 Fitted TrailBelow)

variable {Y : Smb.Level.Cls} {Z : Nat → Smb.Level.Cls} {k q : Nat} {c : Plan.Core}

/-- What is carried for `Posed` and `Opened`, beside `Z`. -/
def Together (Z : Nat → Smb.Level.Cls) (k q : Nat) (c : Plan.Core) : Prop :=
  (((Footing c.p.ram ∧ Z k q c) ∧ Opened c.p.ram) ∧ Left k q c ∧ Z k q c) ∧ High c.p.ram ∧ ((Footing c.p.ram ∧ Z k q c) ∧ Opened c.p.ram) ∧ FlatWay k q c

theorem posed_opened (R : Carry Z fun r => gap r ≤ 224) : Carry (Together Z) fun r => Posed r ∧ Opened r :=
  have a := (footing_carry R).and opened_carry
  have p := posed_carry (a.weaken fun _ => And.left) (inside_carry (R.weaken fun _ h => Nat.le_trans h (by decide))) sky_carry (flat_carry a)
  { p with says := fun z => ⟨p.says z, z.1.1.2⟩ }

/-- **All four of `Posed`, and `Opened`, from the exit pipe to the node**, with no premise left. -/
theorem posed_whole : Carry (Together Screened) fun r => Posed r ∧ Opened r := posed_opened close_carry
theorem Together.screened (h : Together Screened k q c) : Screened k q c ∧ High c.p.ram := ⟨h.1.2.2, h.2.1⟩

/-- **`start`**: from the node into the class of the 8 frames. `n`, the bound for the goombas' movements, is 400 or less, as `q < 1416`. -/
theorem start_eight (C : Carry Z fun r => Posed r ∧ Opened r)
    (lane : ∀ {q c}, Known 231 q c → Z 231 q c → pace c.p.ram < 807088)
    (h : ShortAt Y (Under Z) q c) (fast : 801280 ≤ pace c.p.ram) (hq : q < 1416) :
    ∃ n, 1015 + n ≤ q ∧ Eight 0 n c ∧ TrailBelow 807088 0 c.p.ram ∧ Fit8 c.p.ram ∧ Mapping c.p.ram := by
  obtain ⟨K, w⟩ := ShortAt.known (C.weaken fun _ => And.left) h fast hq
  have at_ : AtPole c := h.2.1
  obtain ⟨n, _, R⟩ := K.roamed
  have mem := R.entry.ram.mem
  have airy := K.sound.aloft.toAiry
  have hale : Hale c.p.ram := (K.stage.phase_of.unjolted K.does).elim (·.hale) (·.hale)
  have scr : Scroll.screen c.p.ram < 3155 := by
    have := screen_pace c.p.ram; have := at_.place; omega
  have world : (hc c.p.ram).L < 0xFF00 := UInt16.lt_iff_toNat_lt.2 (by rw [← screen_left]; exact Nat.lt_trans scr (by decide))
  have e := pace_place K.posed.inside world
  have hi := lane K w
  have begins : placeR c.p.ram < 807088 ∧ (c.p.ram 0xB5 = 1 → placeR c.p.ram < 802688 ∨ From (footOf c.p.ram)) := by
    rcases (by omega : placeR c.p.ram < 802688 ∨ 802688 ≤ placeR c.p.ram) with l | l
    · exact ⟨by omega, fun _ => .inl l⟩
    · exact ⟨by omega, fun one => ((K.posed.flat (by omega)).at_pole one at_ airy K.posed.inside world).2⟩
  refine ⟨n, R.clock, ⟨R.entry, R.herd, Steer.Trail.start ⟨by omega, begins.2⟩, K.sound.quiet, K.does, K.sound.play.freeze, K.small, K.sound.play.size, by omega, by omega⟩, .start begins, ?_, K.mapping⟩
  exact {
    airy := airy
    state := K.sound.aloft.state
    grounded := K.posed.footing.1
    speed := hale.firm.speed
    edge := hale.firm.edge
    world := world
    inside := K.posed.inside
    page := K.posed.footing.2
    top := K.posed.sky
    map := fun p => by
      obtain ⟨p1, p2⟩ := place_right K.posed.inside (by omega : 3089 * 256 ≤ placeR c.p.ram)
      exact ⟨K.mapping.there hale.firm.shown p2 (by omega) p1, (K.pole (Nat.le_refl _) (C.says w).2 (by omega)).1, late_small mem, late_live mem, K.does, (Steer.mem_dry mem).1⟩ }

/-- **`Fitted 0` at the node**, from pixel 3132.5 on. With `posed_whole` for `C`, `scr` is `Together.screened`. -/
theorem start_fitted (C : Carry Z fun r => Posed r ∧ Opened r) (scr : ∀ {q c}, Z 231 q c → Screened 231 q c ∧ High c.p.ram)
    (lane : ∀ {q c}, Known 231 q c → Z 231 q c → pace c.p.ram < 807088)
    (h : ShortAt Y (Under Z) q c) (fast : 801920 ≤ pace c.p.ram) (hq : q < 1416) : ∃ n, 1015 + n ≤ q ∧ Fitted 0 n c := by
  obtain ⟨n, hn, e, l, f, _⟩ := start_eight C lane h (by omega) hq
  obtain ⟨s, hi⟩ := scr (ShortAt.known (C.weaken fun _ => And.left) h (by omega) hq).2
  exact ⟨n, hn, e, f, s.room (by have := pace_place f.inside f.world; omega) hi, l⟩

example (lane : ∀ {q c}, Known 231 q c → Together Screened 231 q c → pace c.p.ram < 807088) (h : ShortAt Y (Under (Together Screened)) q c) (fast : 801920 ≤ pace c.p.ram) (hq : q < 1416) :
    ∃ n, 1015 + n ≤ q ∧ Fitted 0 n c := start_fitted posed_whole Together.screened lane h (by omega) hq

#print axioms posed_whole
#print axioms start_fitted
end Smb.Level.Surface.Wide
