import Smb.Level.Surface.FootWide
import Smb.Level.Surface.WideInside

/-!
# His footing on the way from the exit pipe to the pole

`foot_tick`: one tick from the area `late` keeps `Grounded` and `$B5` ≤ 1 if he is in normal control behind it, whatever he touches: he lands where the floor is (`strike_foes`), and a stomp
leaves his height alone (`half_off`). Of the map it asks for floor and no coin (`Soled`, `Bare`) in front of the collision.
`Mapping.soled_on`: `Mapping` says that from pixel 2560 to 3327, with all of row 11 drawn from pixel 2932 to 3071.
`footing_carry`: `Footing` from the exit pipe to the node, with one premise: the screen's left edge is at most 224 pixels left of him. It is used for column 191 only, from pixel 2932 to 2943.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall
open Smb.Level.Surface.Falling (Collided Soled Strike strike_foes)

variable {r r' : Ram}

/-- His footing is in four cells. -/
theorem footing_of (e : ∀ i ∈ ([0x1D, 0xCE, 0x416, 0xB5] : List UInt16), r' i = r i) (h : (r 0xB5 = 1 → Grounded r) ∧ r 0xB5 ≤ 1) :
    (r' 0xB5 = 1 → Grounded r') ∧ r' 0xB5 ≤ 1 := by
  have p : (airOf r').p = (airOf r).p := by show cat (r' 0xCE) (r' 0x416) = cat _ _; rw [e 0xCE (by simp), e 0x416 (by simp)]
  rw [e 0xB5 (by simp)]
  exact ⟨fun one => ⟨by rw [e 0x1D (by simp), p]; exact (h.1 one).air, by rw [e 0x1D (by simp), p]; exact (h.1 one).floor⟩, h.2⟩

/-- **One tick keeps his footing**, paused or not, with any contact. -/
theorem foot_tick {w : List UInt16} (F : Follows w) {n : Nat} (hn : n ≤ 5000) {c : Plan.Core} (E : Entry late.Between c) (f : Fit7 c.p.ram) (H : Herd n n c.p.ram)
    (w7 : Rested c.p.ram) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) (z6 : c.p.ram 0x756 = 0)
    (soled : ∀ q : Ram, (∀ a ∈ w, q a = c.p.ram a) → placeR c.p.ram ≤ placeR q + 640 → placeR q ≤ placeR c.p.ram + 640 → Soled q ∧ Falling.Bare q) :
    ∀ m c', Tick oneOne c m c' → c'.p.ram 0x0E = 8 → (c'.p.ram 0xB5 = 1 → Grounded c'.p.ram) ∧ c'.p.ram 0xB5 ≤ 1 := by
  have m := E.ram.mem
  refine fun k c' t => ((late_tick (R := fun _ r' => r' 0x0E = 8 → (r' 0xB5 = 1 → Grounded r') ∧ r' 0xB5 ≤ 1) E fun d h' hf e => ?_).2 k c' t).2.ram.2
  rw [← e] at m f H w7 e8 z z7 z6 soled
  refine (cross_with F h' hf (by rw [e]; exact E.ram.two) m f e8 z z7 z6).bind fun c1 k => ?_
  rcases k with ⟨k, _⟩ | ⟨s, x, kl⟩
  · exact Thru.here k.here.bad (k.mem.quiet late_limits) ⟨k.here, k.flags, k.mem, k.two, k.saved, fun _ =>
      footing_of (fun i hi => of_all k.same i (by revert i; decide)) ⟨f.grounded, f.page⟩⟩
  have wh := f.moved m x.steered.same x.moved
  obtain ⟨a, b⟩ := soled _ kl wh.1 wh.2
  refine Thru.drop ((strike_foes Falling.run_checked x.here (behind_of x.stack x.steer) a b).bind fun c2 ⟨⟨h, b, sv, C⟩, S⟩ => ?_)
  have sr (i : UInt16) (hi : i ∈ saved) : c2.p.ram i = d.p.ram i := (sv i hi).trans (x.base i hi)
  have Hd := C.herd (H.same x.held)
  have gone (e : c2.p.ram 0x0E = 3 ∨ c2.p.ram 0x0E = 4 ∨ c2.p.ram 0x0E = 6) :
      Thru late.spec V c2 (late.Ran (fun _ r' => r' 0x0E = 8 → (r' 0xB5 = 1 → Grounded r') ∧ r' 0xB5 ≤ 1) d.p.ram) := by
    refine (else_half hn e h b Hd rfl).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), fun e' => ?_⟩
    rcases R.rel.2 with o | ⟨o | ⟨_, o⟩, _⟩
    · exact absurd e' o.1.ne
    · rw [← o, e'] at e; exact absurd e (by decide)
    · rw [e'] at o; exact absurd o (by decide)
  rcases Collided.mode C x.eight.1 with e | e | e | e
  · have two := Collided.two C e
    have fast := Collided.fast C e
    have w8 : Armed c2.p.ram := armed_of w7 ((two _ (by simp)).trans x.stomp) fun k hk g => (Falling.Collided.untouched C).downed hk (x.downed hk g)
    refine (half_off hn hn h b Hd e ((two _ (by simp)).trans x.eight.2) ((fast _ (by decide)).trans x.free) ((fast _ (by decide)).trans x.small) w8).mono fun _ R =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), fun e' => ?_⟩
    rcases R.rel.2.2.2 with o | p
    · exact absurd e' o.ne
    · exact footing_of (fun i hi => p.rest i (by revert i; decide)) (x.footed f m e8 (S e) e)
  · exact gone (.inl e)
  · exact gone (.inr (.inr e))
  · exact gone (.inr (.inl e))

#print axioms foot_tick
end Smb.Level.Surface.Steer

namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface.Falling Stride
open Smb.Bound.SpeedLink (HC hc)

variable {r q : Ram}

/-! ## The map on the way -/

private theorem far_ends : ((List.range 157).all fun i => decide (184 ≤ Bed.endOf i)) = true := by native_decide

/-- The loader is at column 184 or behind it from the exit pipe on, so the screen is at pixel 2560 or more. -/
theorem Mapping.screen (h : Mapping r) : 2560 ≤ Scroll.screen r := by
  have g := h.charts.timely.keel.gap
  have go {i : Nat} (hi : i ≤ 156) (a : ahead r = 16 * Bed.endOf i + (r 0x73D).toNat) : 2560 ≤ Scroll.screen r := by
    have := List.all_eq_true.1 far_ends i (List.mem_range.2 (by omega))
    simp only [decide_eq_true_eq] at this; omega
  rcases h.celled with ⟨_, i, hi, k⟩ | ⟨_, i, hi, k⟩
  · have b : 0 ≤ i ∧ i ≤ 84 := Bed.Sheet.mem_calls.1 hi
    exact go (by omega) (Bed.placed_end (List.all_eq_true.1 Bed.soon_placed i hi) k).1
  · have b : 73 ≤ i ∧ i ≤ 156 := Bed.Sheet.mem_calls.1 hi
    exact go b.2 (Bed.placed_end (List.all_eq_true.1 Bed.last_placed i hi) k).1

private theorem soles_all : (soles.all fun a => (List.range 32).any fun m => (if m < 16 then 0x5B0 + m else 0x670 + m).toUInt16 == a) = true := by native_decide

private theorem page_is {q : Ram} {n : Nat} (hn : n < 256) (lo : 65536 * (n : Int) ≤ placeR q) (hi : placeR q < 65536 * n + 65536) : q 0x6D = n.toUInt8 := by
  unfold placeR at lo hi
  have h2 := (q 0x86).toNat_lt; have h3 := (q 0x400).toNat_lt
  refine UInt8.toNat_inj.1 ?_
  rw [show n.toUInt8.toNat = n from UInt8.toNat_ofNat_of_lt' hn]; omega

/-- **`Mapping.soled` on the whole way**, from pixel 2560 on. -/
theorem Mapping.soled_on (h : Mapping r) (e : ∀ a ∈ Steer.lows, q a = r a) (lo : 655360 ≤ placeR q) (hi : placeR q < 851968)
    (drawn : 750592 ≤ placeR q → placeR q < 786432 → 2704 ≤ Scroll.screen r) : Soled q ∧ Falling.Bare q := by
  have most : ∀ a ∈ soles24, q a = 0x54 := fun a ha => (e a (List.mem_append_right _ (List.mem_filter.1 ha).1)).trans (h.floors a ha)
  refine ⟨⟨most, ?_⟩, fun a ha => ?_⟩
  · rcases (by omega : placeR q < 720896 ∨ 720896 ≤ placeR q ∧ placeR q < 750592 ∨ 750592 ≤ placeR q ∧ placeR q < 786432 ∨ 786432 ≤ placeR q) with p | ⟨p, p'⟩ | ⟨p, p'⟩ | p
    · exact .inr (.inl (by rw [page_is (n := 10) (q := q) (by decide) (by omega) (by omega)]; decide))
    · have k := page_is (n := 11) (q := q) (by decide) (by omega) (by omega)
      refine .inr (.inr (.inl (UInt8.lt_iff_toNat_lt.2 ?_)))
      unfold placeR at p'
      rw [k] at p'
      simp only [show (Nat.toUInt8 11).toNat = 11 from rfl] at p'
      show _ < 116; omega
    · refine .inl fun a ha => (e a (List.mem_append_right _ ha)).trans ?_
      obtain ⟨m, hm, t⟩ := List.any_eq_true.1 (List.all_eq_true.1 soles_all a ha)
      rw [← beq_iff_eq.1 t]
      exact h.charts.bedded.all h.charts.timely.keel (drawn p p') (List.mem_range.1 hm)
    · exact .inr (.inl (by rw [page_is (n := 12) (q := q) (by decide) (by omega) (by omega)]; decide))
  · rw [e a (List.mem_append_left _ ha)]
    refine h.coins a ?_
    simp only [restRows, headRows, brows, List.mem_append] at ha ⊢
    exact .inl (ha.elim (fun h => .inl (.inr h)) .inr)

#print axioms Mapping.soled_on
end Smb.Level.Surface

namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level Smb.Level.Surface
open Smb.Bound.SpeedLink (HC hc)
open Smb.Level.Room (Risen)

variable {k q : Nat} {c c' : Plan.Core} {r : Ram}

/-- His pixel is the screen's and the distance. -/
theorem gap_place (i : Inside r) (world : (hc r).L < 0xFF00) : Push.px r = Scroll.screen r + gap r := by
  have a := UInt16.le_iff_toNat_le.1 i.2
  have w := UInt16.lt_iff_toNat_lt.1 world
  have p : (hc r).P.toNat = Push.px r := Steer.px_at r
  have lt := (hc r).P.toNat_lt
  rw [screen_left, ← p]
  unfold gap
  simp only [HC.D, UInt16.toNat_sub, show (236 : UInt16).toNat = 236 from rfl, show (0xFF00 : UInt16).toNat = 65280 from rfl] at a w ⊢
  omega

/-- He is short of pixel 3155. -/
theorem Known.short (hk : k < 231) (K : Known k q c) : pace c.p.ram < 3155 * 256 := by
  rcases K.stage.phase_of.unjolted K.does with u | u
  · exact approaching.short (show 1031 + k ≤ 1262 by omega) (u.run _ (.inl rfl))
  · exact (behind58 (N := 1262) (by decide)).short (show 1031 + k ≤ 1262 by omega) (u.run _ (.inl rfl))

theorem Known.fit7 (K : Known k q c) (world : (hc c.p.ram).L < 0xFF00) : Steer.Fit7 c.p.ram :=
  have hale : Hale c.p.ram := (K.stage.phase_of.unjolted K.does).elim (·.hale) (·.hale)
  { airy := K.sound.aloft.toAiry, state := K.sound.aloft.state, grounded := K.posed.footing.1, speed := hale.firm.speed, edge := hale.firm.edge, world := world
    inside := K.posed.inside, page := K.posed.footing.2, top := K.posed.sky }

/-- **One frame on the way, paused or not, keeps his footing**, if the screen's edge is at most 224 pixels left of him. -/
theorem Known.foots (hk : k < 231) (K : Known k q c) (near : gap c.p.ram ≤ 224) (t : Tick oneOne c 1 c') (e8 : c'.p.ram 0x0E = 8) : Footing c'.p.ram := by
  have world := (K.moves hk t).1
  obtain ⟨n, hn, R⟩ := K.roamed
  have px := gap_place K.posed.inside world
  have pl := Steer.px_place c.p.ram
  have sub := (c.p.ram 0x400).toNat_lt
  have four : 4 ≤ gap c.p.ram := UInt16.le_iff_toNat_le.1 K.posed.inside.1
  have scr := K.mapping.screen
  have hi := K.short hk
  have pa := Soon.pace_place K.posed.inside world
  exact Steer.foot_tick Steer.lows_follows (by omega) R.entry (K.fit7 world) R.herd K.sound.quiet K.does K.sound.play.size K.sound.play.freeze K.small
    (fun p e a b => K.mapping.soled_on e (by omega) (by omega) fun _ _ => by omega) 1 c' t e8

/-- **`Footing` is carried from the exit pipe to the node**, together with any `Z` that keeps the screen's edge within 224 pixels of him. -/
theorem footing_carry {Z : Nat → Smb.Level.Cls} (R : Carry Z fun r => gap r ≤ 224) : Carry (fun k q c => Footing c.p.ram ∧ Z k q c) Footing where
  start a b := ⟨(risen_posed b).footing, R.start a b⟩
  stay hk K z t h9 e8 z6 near := ⟨K.foots hk (R.says z.2) t e8, R.stay hk K z.2 t h9 e8 z6 near⟩
  next hk K z t h9 e8 z6 near := ⟨K.foots hk (R.says z.2) t e8, R.next hk K z.2 t h9 e8 z6 near⟩
  says h := h.1

#print axioms footing_carry
end Smb.Level.Surface.Wide
