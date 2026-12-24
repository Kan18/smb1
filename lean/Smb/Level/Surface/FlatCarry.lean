import Smb.Level.Surface.FlatSoar
import Smb.Level.Surface.HitPath
import Smb.Level.Surface.SkyCarry
import Smb.Level.Surface.OpenRun

/-!
# From the exit pipe on: from pixel 3040 he rises near the floor only behind a jump off it

`flat_carry`: the fourth argument of `posed_carry`, from one that carries `Footing` and `Opened`, which has the pole's rows 0 to 9 (`Known.pole`). What is carried beside `A`: his distance from the screen's edge
(`Left`), his place (`Trail`), `Lifted`, and `Fit` from pixel 3040 on.

* `Known.lifts`: `Lifted`, by `rise_tick` and `Rides.lifted`, all the way from the exit pipe; so nothing has to be said of the moment he passes pixel 3040.
* `Known.beyond`: from pixel 3150 on `From`, by a frame of `Eight`.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface.Falling Stride
open Smb.Bound.SpeedLink (HC hc)

/-! ## The map -/

/-- **Nothing over his head near the floor**: `r` is a state the map is known of, `q` a later one with the same rows 8 to 11, at most 3 pixels to the left and short of pixel 3224. -/
theorem Mapping.overhead {r q : Ram} (h : Mapping r) (e : ∀ a ∈ restRows, q a = r a) (s : shown (hc r) = true) (low : 0 < Scroll.screen r) (world : Scroll.screen r < 0xFF00)
    (short : place r < 3155) (lo : placeR r ≤ placeR q + 768) (hi : placeR q < 3224 * 256) : Overhead q := by
  have up {a : UInt16} (ha : a ∈ headRows) : q a = r a := e a (List.mem_append_left _ ha)
  obtain ⟨most, _⟩ := h.firm s low world short
  refine ⟨fun a ha => by rw [up (List.mem_filter.1 ha).1]; exact most a ha, ?_, fun a ha => by rw [e a ha]; exact h.open a ha⟩
  by_cases a : ahead r < 3264
  · refine .inl fun x hx => ?_
    rw [up hx]
    refine (h.celled.brow hx).2.2.elim id fun e => ?_
    subst e
    have t : ((Bed.poled 0x5AD).all fun v => !soft v.toUInt8) = true := by native_decide
    obtain ⟨v, hv, e⟩ := List.mem_map.1 (h.celled.plain a)
    simpa [← e] using List.all_eq_true.1 t v hv
  · right
    have g := h.charts.timely.keel.gap
    have p := (shown_right s low world).1
    rw [place_split] at p
    have := (r 0x400).toNat_lt; have := (q 0x400).toNat_lt; have := (q 0x86).toNat_lt
    unfold placeR at lo hi
    rcases (by omega : (q 0x6D).toNat = 11 ∨ (q 0x6D).toNat = 12) with e | e
    · exact .inl (by rw [show q 0x6D = 11 from UInt8.toNat_inj.1 e]; decide)
    · exact .inr (UInt8.lt_iff_toNat_lt.2 (show _ < 0x98 by omega))

#print axioms Mapping.overhead
end Smb.Level.Surface

namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level Smb.Level.Surface Smb.Level.Surface.Unit Smb.Level.Surface.Soon
open Smb.Bound.Opening33 (X readX)
open Smb.Bound.SpeedLink (HC hc)
open Smb.Level.Room (Risen)
open Smb.Level.Surface.Steer (Eight Fit8 Next8 rise_tick)
open Smb.Level.Surface.Round (Sane)

variable {k q n : Nat} {c c' : Plan.Core}

/-! ## His place -/

/-- Not 58 frames behind: he could not be at pixel 3132.5 at frame 1262. -/
theorem not_behind (hk : k ≤ 231) (near : 801280 ≤ pace c.p.ram + 640 * (231 - k)) : ¬ Unjolted Behind58 (1031 + k) c.p.ram := fun u => by
  have := u.run _ (.inl rfl); unfold Behind58 at this; omega

/-- What a stage says of him in normal control. -/
theorem stage_says {F : Nat → X → Nat → Prop} (s : Stage F (1031 + k) c) (e8 : c.p.ram 0x0E = 8) (hk : k ≤ 231) (near : 801280 ≤ pace c.p.ram + 640 * (231 - k)) :
    F (1031 + k) (readX c.p.ram) (pace c.p.ram) :=
  ((s.phase_of.unjolted e8).resolve_right (not_behind hk near)).run _ (.inl rfl)

/-- `Approach`, and at most 640 a frame from `p0` at frame `n0`. -/
def Since (p0 n0 : Nat) (n : Nat) (x : X) (p : Nat) : Prop := Approach n x p ∧ n0 ≤ n ∧ p ≤ p0 + 640 * (n - n0)
theorem since (p0 n0 : Nat) : Runner 3155 1262 (Since p0 n0) where
  move hn h s := by
    obtain ⟨d, _, hp, hd⟩ := s.succ
    exact ⟨approaching.move hn h.1 s, by have := h.2.1; omega, by have := h.2; omega⟩
  short hn h := approaching.short hn h.1
  slow h := approaching.slow h.1

/-- **Short of pixel 3153**, up to the node. -/
theorem _root_.Smb.Level.Surface.Unit.Trail.short (T : Unit.Trail k q c) (s : Stage Approach (1031 + k) c) (e8 : c.p.ram 0x0E = 8) (hk : k ≤ 231)
    (near : 801280 ≤ pace c.p.ram + 640 * (231 - k)) : pace c.p.ram < 807168 := by
  rcases T with ⟨rfl, _⟩ | ⟨_, h⟩
  · have := (stage_says s e8 hk near).2.1; omega
  · exact (stage_says (h e8) e8 hk near).2.short (by decide) (by
      have : 2616 * 256 + 640 * 230 + Smb.Exec.Launch.goalStill < 807168 + 640 * Smb.Exec.Launch.framesStill := by decide
      omega)

/-- One frame, paused or not: his place in both countings, and that he is at most 640 further. -/
theorem Known.gains (hk : k < 231) (K : Known k q c) (L : 13 ≤ gap c.p.ram) (t : Tick oneOne c 1 c') (e8 : c'.p.ram 0x0E = 8)
    (near : c'.p.ram 9 = c.p.ram 9 ∨ 801280 ≤ pace c'.p.ram + 640 * (231 - (k + 1))) :
    (pace c'.p.ram : Int) = placeR c'.p.ram ∧ placeR c'.p.ram ≤ placeR c.p.ram + 640 := by
  obtain ⟨w, m⟩ := K.moves hk t
  have e := pace_place K.posed.inside w
  have r : gap c.p.ram ≤ 236 := UInt16.le_iff_toNat_le.1 K.posed.inside.2
  rcases m with m | m
  · obtain ⟨g, p⟩ := drift_gap m.drift
    refine ⟨pace_gap (by rw [g]; omega) ?_, by rw [p]; omega⟩
    have : (hc c'.p.ram).L = (hc c.p.ram).L := by
      simp only [hc, HC.L, m.drift.own 0x71A (by decide), m.drift.own 0x71C (by decide)]
    rw [this]; exact UInt16.lt_trans w (by decide)
  · have hale : Hale c.p.ram := (K.stage.phase_of.unjolted K.does).elim (·.hale) (·.hale)
    obtain ⟨_, b, d, e'⟩ := move_lean m hale K.sound.play.size K.does w K.posed.inside
    have p := pace_gap ⟨by omega, d⟩ e'
    refine ⟨p, ?_⟩
    have near := near.resolve_left fun h => by have := m.count; rw [h] at this; exact (Smb.Level.Pipe.up_one rfl this).elim
    have s : Stage (Since (pace c.p.ram) (1031 + k)) (1031 + k) c := K.stage.swap fun _ a => ⟨a, Nat.le_refl _, by omega⟩
    have s' := stage_on (since _ _) (show 1031 + k < 1262 by omega) s K.does t e8
    have := (stage_says (k := k + 1) s' e8 (by omega) near).2.2
    omega

/-! ## `Lifted` -/

/-- What the frames ask of the level besides `Known`: the pole's rows 0 to 9. -/
theorem Known.fit8 (K : Known k q c) (world : (hc c.p.ram).L < 0xFF00) (short : Scroll.screen c.p.ram < 0xFF00) (shaft : 3133 * 256 ≤ placeR c.p.ram → Shaft c.p.ram) : Fit8 c.p.ram := by
  obtain ⟨n, _, R⟩ := K.roamed
  have hale : Hale c.p.ram := (K.stage.phase_of.unjolted K.does).elim (·.hale) (·.hale)
  exact { K.fit7 world with
    map := fun p => by
      obtain ⟨p1, p2⟩ := place_right K.posed.inside (by omega : 3089 * 256 ≤ placeR c.p.ram)
      exact ⟨K.mapping.there hale.firm.shown p2 short p1, shaft (by omega), late_small R.entry.ram.mem, late_live R.entry.ram.mem, K.does, (Steer.mem_dry R.entry.ram.mem).1⟩ }

/-- He is short of pixel 3155, and the screen's edge is at pixel 2560 or more. -/
theorem Known.where_ (hk : k < 231) (K : Known k q c) (world : (hc c.p.ram).L < 0xFF00) :
    2560 ≤ Scroll.screen c.p.ram ∧ Scroll.screen c.p.ram < 0xFF00 ∧ place c.p.ram < 3155 ∧ placeR c.p.ram < 3155 * 256 := by
  have e := pace_place K.posed.inside world
  have a := K.short hk
  have w := UInt16.lt_iff_toNat_lt.1 world
  rw [← screen_left] at w
  refine ⟨K.mapping.screen, w, ?_, by omega⟩
  have := (c.p.ram 0x400).toNat_lt
  rw [place_split]; unfold placeR at e; omega

/-- **One frame on the way, paused or not, does to his height and speed near the floor what `Rides` says.** -/
theorem Known.rode (hk : k < 231) (K : Known k q c) (shaft : 3133 * 256 ≤ placeR c.p.ram → Shaft c.p.ram) (t : Tick oneOne c 1 c') (e8 : c'.p.ram 0x0E = 8) :
    Steer.Rode c.p.ram c'.p.ram := by
  have world := (K.moves hk t).1
  obtain ⟨n, hn, R⟩ := K.roamed
  obtain ⟨w1, w2, w3, w4⟩ := K.where_ hk world
  have hale : Hale c.p.ram := (K.stage.phase_of.unjolted K.does).elim (·.hale) (·.hale)
  exact rise_tick (by omega) R.entry (K.fit8 world w2 shaft) R.herd K.sound.quiet K.does K.sound.play.size K.sound.play.freeze (by omega)
    (fun p e a b => K.mapping.overhead e hale.firm.shown (by omega) w2 w3 (by omega) (by omega)) 1 c' t e8

theorem _root_.Smb.Level.Surface.Soon.Lifted.same {r r' : Ram} (h : Lifted r) (e : Steer.Same r r') : Lifted r' := fun one up => by
  have f := e.foot
  have a : airOf r' = airOf r := congrArg Foot.air f
  have p : placeR r' = placeR r := congrArg Foot.p f
  have s : r' 0x1D = r 0x1D := congrArg Foot.st f
  rw [a, p]
  exact h ((e _ (by decide)).symm.trans one) (by unfold Rising at up ⊢; rwa [a, s] at up)

theorem Known.lifts (K : Known k q c) (g : Steer.Rode c.p.ram c'.p.ram) (L : Lifted c.p.ram) (foot : Footing c'.p.ram) (gain : placeR c'.p.ram ≤ placeR c.p.ram + 640) :
    Lifted c'.p.ram := by
  rcases g with g | ⟨s, p, e, g⟩
  · exact L.same g
  · have a : airOf s = airOf c.p.ram := e.airOf
    refine g.lifted (fun one => ?_) (L.same e) foot.1 (by rw [show placeR s = placeR c.p.ram from congrArg Foot.p e.foot]; exact gain)
    have G := K.posed.footing.1 ((e _ (by decide)).symm.trans one)
    exact ⟨by rw [e _ (by decide), a]; exact G.air, by rw [e _ (by decide), a]; exact G.floor⟩

/-! ## From pixel 3150 on -/

/-- **`From` behind a frame that ends at pixel 3150 or more.** -/
theorem Known.beyond (hk : k < 231) (K : Known k q c) (shaft : 3133 * 256 ≤ placeR c.p.ram → Shaft c.p.ram) (t : Tick oneOne c 1 c') (e8 : c'.p.ram 0x0E = 8)
    (g : Steer.Rode c.p.ram c'.p.ram) (foot : Footing c'.p.ram) (gain : placeR c'.p.ram ≤ placeR c.p.ram + 640) (place : placeR c.p.ram < 807168) (place' : placeR c'.p.ram < 807168)
    (sane : Sane (readX c.p.ram)) (sane' : Sane (readX c'.p.ram)) (one' : c'.p.ram 0xB5 = 1) (far : 3150 * 256 ≤ placeR c'.p.ram) : From (footOf c'.p.ram) := by
  have world := (K.moves hk t).1
  obtain ⟨n, hn, R⟩ := K.roamed
  obtain ⟨_, w2, _, _⟩ := K.where_ hk world
  have airy := K.sound.aloft.toAiry
  have F := K.posed.flat (by omega)
  have S : Falling.Sound c'.p.ram := ((Falling.sound_frame Falling.run_checked Falling.later Falling.later_else (by omega : n ≤ 5000) R.entry K.sound R.herd).2 1 c' t).2.ram.2.2.resolve_right
    fun k => k e8
  by_cases up : Rising c'.p.ram
  · rcases g with g | ⟨s, p, e, g⟩
    · have one : c.p.ram 0xB5 = 1 := (g _ (by decide)).symm.trans one'
      rw [g.foot]; exact F.from one airy sane place
    have one : c.p.ram 0xB5 = 1 := by
      refine (e _ (by decide)).symm.trans (g.shown (g.low.1.symm.trans one') (UInt16.le_trans up.2.2 ?_))
      show cat (c'.p.ram 0xCE) (c'.p.ram 0x416) ≤ cat (p 0xCE) (p 0x416)
      rw [g.low.2.1]; exact cat_mono _ _ _ g.low.2.2
    have start := F.from one airy sane place
    have E : Eight 0 n c := ⟨R.entry, R.herd, Steer.Trail.start ⟨place, fun _ => .inr start⟩, K.sound.quiet, K.does, K.sound.play.freeze, K.small, K.sound.play.size, by omega, by omega⟩
    cases ((E.next (fun hn h b H g => Hits.half_path hn hn h b H g) Falling.run_checked (by decide) (by omega) (K.fit8 world w2 shaft) K.mapping).2 1 c' t).2.2 with
    | paused _ same _ => rw [same.foot]; exact start
    | goes _ s q same real held _ _ =>
      have f := real.frame ((same _ (by decide)).trans one) (held.page.symm.trans one')
      have start : From (footOf s) := by rw [same.foot]; exact start
      have st := place_step f.moves f.move
      have := f.push
      have : placeR s = placeR c.p.ram := congrArg Foot.p same.foot
      exact start.next (f.goes start.inv ⟨by omega, by omega⟩)
    | hurt _ h => exact absurd e8 h.1.ne
    | leaves _ h => rw [e8] at h; exact absurd h (by decide)
    | grabs _ h _ => rw [e8] at h; exact absurd h (by decide)
  · exact from_ram S.aloft.toAiry sane' place' (foot.1 one') fun k => absurd k up

/-! ## Carried -/

/-- What is carried beside his footing. -/
structure FlatWay (k q : Nat) (c : Plan.Core) : Prop where
  left : Left k q c
  trail : Unit.Trail k q c
  lifted : Lifted c.p.ram
  flat : Flat c.p.ram

open Smb.Bound.Sweep (eqByte) in
private theorem arrival_stand : eqByte Smb.Bound.Sweep.Rise.arrival.g 0x1D 0 = true := by native_decide

/-- At the exit pipe he stands. -/
theorem FlatWay.start (hq : 1015 ≤ q) (h : Risen c) : FlatWay 0 q c :=
  ⟨left_carry.start hq h, .inl ⟨rfl, h.standing⟩, fun _ up => absurd (h.fits.byte arrival_stand) up.1, (risen_posed h).flat⟩

/-- **One frame.** `k'` is `k` or `k + 1`. -/
theorem FlatWay.step (hk : k < 231) {k' : Nat} (hk' : k' ≤ 231) (K : Known k q c) (W : FlatWay k q c) (shaft : 3133 * 256 ≤ placeR c.p.ram → Shaft c.p.ram)
    (t : Tick oneOne c 1 c') (e8 : c'.p.ram 0x0E = 8) (foot : Footing c'.p.ram) (nine : c'.p.ram 9 = c.p.ram 9 ∨ k' = k + 1)
    (left : Left k' (q + 1) c') (trail : Unit.Trail k' (q + 1) c') (s : Stage Settled (1031 + k') c')
    (near : 801280 ≤ pace c'.p.ram + 640 * (231 - k')) : FlatWay k' (q + 1) c' := by
  have world := (K.moves hk t).1
  have g := K.rode hk shaft t e8
  obtain ⟨e', gain⟩ := K.gains hk W.left.gap t e8 (nine.imp id fun h => by rw [h] at near; exact near)
  have L := K.lifts g W.lifted foot gain
  refine ⟨left, trail, L, fun far => ⟨L.footed foot.1 far, fun one' far => ?_⟩⟩
  have e := pace_place K.posed.inside world
  have p := W.trail.short K.stage K.does (by omega) K.near
  have p' := trail.short (s.swap fun _ a => a.1) e8 hk' near
  exact K.beyond hk shaft t e8 g foot gain (by omega) (by omega) (stage_says K.settled K.does (by omega) K.near).2 (stage_says s e8 hk' near).2 one' far

variable {A : Nat → Smb.Level.Cls}

/-- **`Flat` is carried from the exit pipe**, beside any `A` that carries `Footing` and `Opened`: the fourth argument of `posed_carry`. -/
theorem flat_carry (a : Carry A fun r => Footing r ∧ Opened r) :
    Carry (fun k q c => A k q c ∧ FlatWay k q c) Flat where
  start hq h := ⟨a.start hq h, .start hq h⟩
  stay {k q c c'} hk K z t h9 e8 z6 near := by
    have za := a.stay hk K z.1 t h9 e8 z6 near
    exact ⟨za, z.2.step hk (by omega) K (fun p => (K.pole (by omega) (a.says z.1).2 (by omega)).1) t e8 (a.says za).1 (.inl h9) (left_carry.stay hk K z.2.left t h9 e8 z6 near)
      (trail_counted.stay hk z.2.trail K.stage K.does K.small t h9) (K.settled.paused walk_checks near_checks settled (by decide) (show 1031 + k < 1262 by omega) K.does t h9) near⟩
  next {k q c c'} hk K z t h9 e8 z6 near := by
    have za := a.next hk K z.1 t h9 e8 z6 near
    exact ⟨za, z.2.step hk (by omega) K (fun p => (K.pole (by omega) (a.says z.1).2 (by omega)).1) t e8 (a.says za).1 (.inr rfl) (left_carry.next hk K z.2.left t h9 e8 z6 near)
      (trail_counted.next hk z.2.trail K.stage K.does K.small t h9) (stage_on settled (show 1031 + k < 1262 by omega) K.settled K.does t e8) near⟩
  says z := z.2.flat

/-- It fits: with `Footing` and `Inside`, `Posed`. -/
example {B : Nat → Smb.Level.Cls} (a : Carry A Footing) (b : Carry B Inside) :=
  posed_carry a b sky_carry (flat_carry (a.and opened_carry))

#print axioms Known.rode
#print axioms flat_carry
end Smb.Level.Surface.Wide
