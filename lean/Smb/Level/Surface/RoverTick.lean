import Smb.Level.Surface.RoverStep

/-!
# One tick on the flat and by the pole, whatever his size

`rover_tick`: from normal control (`Sound`: `$0E` = 8, `$747` = 0, `$70B` = 0), with `Rove` and at a place from pixel 3009.5 to 3184.5, a tick is paused, or `Rove` holds again, or something has
interrupted him (`$0E` 9 to `$C`), or he is in a pipe or a hole, or he holds the pole at `$A4` or higher up. `rover_near` is that with the map as `Mapping`.

Nothing is asked of `$754`, `$756`, of the number of frames, or of how he came there; `n`, the bound for the goombas' movements, is 401 or less. The enemies' half is `half_far` and `half_path`,
which are for any size; `open_tail`, which is for a small Mario, is not used, so of an interruption `$747` = `$FF` is not said.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall
open Smb.Level.Surface.Falling (Collided Downed Overhead Soled Airy restRows rise_foes strike_foes runOk Unsped Strike)

variable {r r' s q e : Ram} {c c' d : Plan.Core} {n : Nat}

/-- **What a frame does**: `r` before it, `r'` behind it. -/
inductive Roved (n : Nat) (r r' : Ram) : Prop
  | paused (same : ∀ a ∈ all, r' a = r a) (nine : r' 0x09 = r 0x09)
  | goes (rove : Airy r' → Rove r') (herd : Herd (n + 1) (n + 1) r') (turn : r' 0x09 = r 0x09 + 1) (does : r' 0x0E = 8) (low : placeR r ≤ placeR r' + 896) (high : placeR r' ≤ placeR r + 640)
  | hurt (herd : Herd (n + 1) (n + 1) r') (out : Hits.Out r')
  | leaves (herd : Herd (n + 1) (n + 1) r') (does : r' 0x0E = 3 ∨ r' 0x0E = 6)
  | grabs (herd : Herd (n + 1) (n + 1) r') (does : r' 0x0E = 4 ∨ r' 0x0E = 5) (height : r' 0xCE ≤ 0xA4)

/-- He leaves normal control for `$0E` = 3 or 6 at the enemies. -/
theorem leaving_rove {v : UInt8} (hv : v = 3 ∨ v = 6) {a : Ram} (H : Herd (n + 1) (n + 1) r') (x : Hurt r' ∨ Leaving v a r') : Roved n r r' := by
  rcases x with x | ⟨x | ⟨x, _⟩, _⟩
  · exact .hurt H x.1
  · exact .leaves H (by rw [x]; exact hv)
  · subst x; rcases hv with h | h <;> cases h

/-- **From the enemies to the end of the frame.** -/
theorem AtR.ends (hn : n ≤ 401) (x : AtR n r c) : Thru late.spec V c (late.Ran (Roved n) r) := by
  cases x.how with
  | goes rove size free armed right low high =>
    obtain ⟨m, g⟩ := right
    refine (Thru.both (Hits.half_far hn hn x.here x.body x.herd g size armed) (Hits.half_path hn hn x.here x.body x.herd g) (List.mem_singleton.2 rfl)
      (fun _ R => R.here.pc) (fun _ R => R.here.pc)).mono fun c2 ⟨R, P⟩ => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (x.saved i hi), ?_⟩
    obtain ⟨H, nine, w⟩ := P.rel
    rcases w with o | ⟨e8, k⟩
    · exact .hurt H o
    have al : Alike c.p.ram c2.p.ram := ⟨k _ List.mem_cons_self, fun i hi => k i (List.mem_cons_of_mem _ hi)⟩
    have p := place_same al.2
    exact .goes (fun a => (rove (a.keeps (fun i hi => (al.2 i (by revert i; decide)).symm) (.inl (al.2 _ (by decide)).symm))).alike al) H (nine.trans x.turn) e8
      (by rw [p]; exact low) (by rw [p]; exact high)
  | grabs does height =>
    refine (else_half (by omega) (.inr (.inl rfl)) x.here x.body x.herd does).mono fun c2 R =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (x.saved i hi), ?_⟩
    obtain ⟨H, w | ⟨w, ce⟩⟩ := R.rel
    · exact .hurt H w.1
    · exact .grabs H (w.imp id And.right) (by rw [ce]; exact height)
  | leaves does =>
    exact (else_half (by omega) (does.imp id .inr) x.here x.body x.herd rfl).mono fun c2 R =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (x.saved i hi), leaving_rove does R.rel.1 R.rel.2⟩

/-- **From the collision to the enemies**: `strike_foes` and `rise_foes` in one. If he climbs near the floor his feet are not in it; and if he does not, the collision does not make him rise. -/
theorem both_foes (ok : runOk = true) (h : Here 0xB15A 0xF7 .top c) (m : Has Falling.behindC c.p.ram) (over : Overhead c.p.ram) (soled : Soled c.p.ram)
    (st : c.p.ram 0x1D = 0 ∨ c.p.ram 0x1D = 1 ∨ c.p.ram 0x1D = 2) :
    Thru late.spec V c fun e => (Here 0xAEF6 0xF9 .top e ∧ Has bodyC e.p.ram ∧ (∀ a ∈ saved, e.p.ram a = c.p.ram a) ∧ Collided c.p.ram e.p.ram) ∧
      (e.p.ram 0x0E = 8 → Strike c.p.ram e.p.ram ∧ Unsped c.p.ram e.p.ram) := by
  have e8 : c.p.ram 0x0E = 8 := by simpa [VS.mem] using m (0x0E, .set [8]) List.mem_cons_self
  by_cases C : Falling.Climbing c.p.ram
  · exact (rise_foes ok h m over st).mono fun e ⟨k, U⟩ => ⟨k, fun e' => ⟨⟨.inl (Collided.beside k.2.2.2 e').1, fun s => absurd s.down (UInt8.not_lt.2 C.up)⟩, U e'⟩⟩
  · refine (strike_foes ok h m soled over.bare).mono fun e ⟨k, S⟩ => ⟨k, fun e' => ⟨S e', fun one lo up => ?_⟩⟩
    have hi : 0xA2 ≤ c.p.ram 0xCE := UInt8.le_trans (Falling.high_byte up) (Collided.beside k.2.2.2 e').1.2.2
    have dn : c.p.ram 0x9F < 0x80 := UInt8.not_le.1 fun u => C ⟨e8, one, st, hi, lo, u⟩
    exact absurd ((Falling.Collided.drops k.2.2.2 e').down dn) (Falling.not_down up)

/-- **Short of the pole**: `short_end` says that he does not hold anything at the end. -/
theorem Strides.short (ok : runOk = true) (hn : n ≤ 401) (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (w : Rested r) (H : Herd n n r) (v : Rove r)
    (over : Overhead c.p.ram) (soled : Soled c.p.ram) (lo : 770432 ≤ placeR r) (hi : placeR r < 1047936) (p : Short c.p.ram) : Thru late.spec V c (late.Ran (Roved n) r) := by
  have bh := behind_of x.stack x.steer
  have one : Thru late.spec V c (late.Ran (fun r r' => Roved n r r' ∨ r' 0x0E = 4 ∨ r' 0x0E = 5) r) := by
    refine (both_foes ok x.here bh over soled x.falls.state).bind fun d ⟨⟨h, b, sv, C⟩, W⟩ => ?_
    have sr (i : UInt16) (hi : i ∈ saved) : d.p.ram i = r i := (sv i hi).trans (x.base i hi)
    have Hd := C.herd (H.same x.held)
    have piped (e : d.p.ram 0x0E = 3 ∨ d.p.ram 0x0E = 6) : Thru late.spec V d (late.Ran (fun r r' => Roved n r r' ∨ r' 0x0E = 4 ∨ r' 0x0E = 5) r) :=
      (else_half (by omega) (e.imp id .inr) h b Hd rfl).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi),
        .inl (leaving_rove e R.rel.1 R.rel.2)⟩
    rcases Collided.mode C x.eight.1 with e | e | e | e
    · exact (AtR.ends hn ⟨h, b, sr, Hd, (Collided.fast C e _ (by decide)).trans x.turn, x.walk f m r8 w v lo hi p C e (W e).1 (W e).2⟩).mono fun _ R =>
        ⟨R.here, R.flags, R.mem, R.two, R.same, .inl R.rel⟩
    · exact piped (.inl e)
    · exact piped (.inr e)
    · refine (else_half (by omega) (.inr (.inl rfl)) h b Hd e).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), ?_⟩
      obtain ⟨Hr, w | ⟨w, _⟩⟩ := R.rel
      · exact .inl (.hurt Hr w.1)
      · exact .inr (w.imp id And.right)
  refine (Thru.both one (short_end x.here x.stack x.steer x.falls.state p) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ k => k.1)).mono
    fun c' ⟨R, _, o⟩ => ⟨R.here, R.flags, R.mem, R.two, R.same, ?_⟩
  exact R.rel.resolve_right fun k => k.elim o.ne.1 o.ne.2

/-- **How a tick ends**: `c` before it, `c'` behind it. -/
inductive NextR (n : Nat) (c c' : Plan.Core) : Prop
  | paused (sound : Falling.Sound c'.p.ram) (rove : Rove c'.p.ram) (same : Same c.p.ram c'.p.ram) (nine : c'.p.ram 0x09 = c.p.ram 0x09)
  /-- He goes on, under control. -/
  | goes (sound : Falling.Sound c'.p.ram) (rove : Rove c'.p.ram) (herd : Herd (n + 1) (n + 1) c'.p.ram) (nine : c'.p.ram 0x09 = c.p.ram 0x09 + 1)
      (low : placeR c.p.ram ≤ placeR c'.p.ram + 896) (high : placeR c'.p.ram ≤ placeR c.p.ram + 640)
  /-- Something interrupts him. -/
  | hurt (herd : Herd (n + 1) (n + 1) c'.p.ram) (out : Hits.Out c'.p.ram)
  /-- Into a pipe or a hole. -/
  | leaves (herd : Herd (n + 1) (n + 1) c'.p.ram) (does : c'.p.ram 0x0E = 3 ∨ c'.p.ram 0x0E = 6)
  /-- He takes hold of the pole, at `$A4` or higher up. -/
  | grabs (herd : Herd (n + 1) (n + 1) c'.p.ram) (does : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) (height : c'.p.ram 0xCE ≤ 0xA4)

/-- **One tick, for a Mario of any size**, from pixel 3009.5 to 3184.5. `ways` is what is asked of the map in front of the collision. -/
theorem rover_tick (hn : n ≤ 401) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : Fit8 c.p.ram) (H : Herd n n c.p.ram) (v : Rove c.p.ram)
    (lo : 770432 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 815232)
    (ways : ∀ q : Ram, (∀ a ∈ restRows, q a = c.p.ram a) → placeR c.p.ram ≤ placeR q + 640 → placeR q ≤ placeR c.p.ram + 640 → Overhead q ∧ Soled q) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ NextR n c c' := by
  have m := E.ram.mem
  obtain ⟨e8, z7, z⟩ := S.play
  have t := late_tick (R := Roved n) E fun d h' hf e => by
    have w := S.quiet
    have two := E.ram.two
    rw [← e] at m f H v e8 z7 z lo hi ways w two
    refine (stride_with rest_follows h' hf two m f.toFit7 e8 z z7).bind fun c1 k => ?_
    rcases k with k | ⟨s, x, kl⟩
    · exact Thru.here k.1.here.bad (k.1.mem.quiet late_limits) ⟨k.1.here, k.1.flags, k.1.mem, k.1.two, k.1.saved, .paused k.1.same k.2⟩
    have wh := f.moved m x.steered.same x.moved
    by_cases p : AtPost c1.p.ram
    · exact (x.post f m e8 w H v lo (by omega) p).bind fun c2 M => Thru.drop (M.ends hn)
    by_cases zero : c1.p.ram 0xB5 = 0
    · exact Thru.drop ((x.sky f m e8 w H v lo (by omega) zero).bind fun c2 M => M.ends hn)
    have one := (byte_two (f.low m e8 x.steered.same x.moved)).resolve_left zero
    have l : placeR c1.p.ram < 802816 := by
      rcases (by omega : placeR c1.p.ram < 802816 ∨ 802816 ≤ placeR c1.p.ram) with l | l
      · exact l
      · exact absurd ⟨⟨l, by omega⟩, one⟩ p
    obtain ⟨a, b⟩ := ways _ kl wh.1 wh.2
    exact Thru.drop (x.short Falling.run_checked hn f m e8 w H v a b lo (by omega) ⟨by omega, l⟩)
  refine ⟨t.1, fun k c' x => ?_⟩
  obtain ⟨one, y⟩ := t.2 k c' x
  have S' : c'.p.ram 0x0E = 8 → Falling.Sound c'.p.ram := fun e' =>
    ((Falling.sound_frame Falling.run_checked Falling.later Falling.later_else (by omega : n ≤ 5000) E S H).2 k c' x).2.ram.2.2.resolve_right fun k => k e'
  refine ⟨one, { y with ram := y.ram.1 }, ?_⟩
  cases y.ram.2 with
  | paused same nine =>
    have sm := of_all same
    exact .paused (S' ((sm _ (by decide)).trans S.play.1)) (v.alike sm.alike) sm nine
  | goes rove herd turn does low high => exact .goes (S' does) (rove (S' does).aloft.toAiry) herd turn low high
  | hurt a b => exact .hurt a b
  | leaves a b => exact .leaves a b
  | grabs a b d => exact .grabs a b d

#print axioms rover_tick
end Smb.Level.Surface.Steer

namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface.Falling Stride
open Smb.Bound.SpeedLink (HC hc)

/-- **Nothing over his head near the floor**, as `Mapping.overhead`, with no bound on his place in front of the frame. -/
theorem Mapping.overhead_on {r q : Ram} (h : Mapping r) (e : ∀ a ∈ restRows, q a = r a) (s : shown (hc r) = true) (low : 0 < Scroll.screen r) (world : Scroll.screen r < 0xFF00)
    (lo : placeR r ≤ placeR q + 768) (hi : placeR q < 3224 * 256) : Overhead q := by
  have up {a : UInt16} (ha : a ∈ headRows) : q a = r a := e a (List.mem_append_left _ ha)
  refine ⟨fun a ha => ?_, ?_, fun a ha => by rw [e a ha]; exact h.open a ha⟩
  · obtain ⟨m, n⟩ := List.mem_filter.1 ha
    rw [up m]
    exact (h.celled.brow m).2.2.resolve_right fun e => by subst e; revert n; decide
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

namespace Steer

/-- **`rover_tick` with the map as it is carried** (`Mapping`); what is asked of the pole's rows is in `Fit8.map`, from pixel 3133.5 on. -/
theorem rover_near {n : Nat} {c : Plan.Core} (hn : n ≤ 401) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : Fit8 c.p.ram) (H : Herd n n c.p.ram) (v : Rove c.p.ram)
    (M : Mapping c.p.ram) (seen : shown (hc c.p.ram) = true) (lo : 770432 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 815232) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ NextR n c c' := by
  have px := Wide.gap_place f.inside f.world
  have g : Wide.gap c.p.ram ≤ 236 := UInt16.le_iff_toNat_le.1 f.inside.2
  have pl := px_place c.p.ram
  have sub := (c.p.ram 0x400).toNat_lt
  have w := UInt16.lt_iff_toNat_lt.1 f.world
  rw [← screen_left] at w
  refine rover_tick hn E S f H v lo hi fun q e a b => ⟨M.overhead_on e seen (by omega) w (by omega) (by omega), (M.soled_on (fun a ha => e a ?_) (by omega) (by omega) fun _ _ => by omega).1⟩
  simp only [lows, restRows, headRows, brows, soles, List.mem_append] at ha ⊢
  exact ha.elim (fun h => .inl (h.elim (fun h => .inl (.inr h)) .inr)) .inr

#print axioms rover_near
end Steer

namespace Wide
open Smb.Level.Surface.Steer (Rove)
open Smb.Level.Surface.Soon

/-- **Who comes from the exit pipe as `flat_carry` says has `Rove`**: so it is not empty. -/
theorem FlatWay.rove {k q : Nat} {c : Plan.Core} (hk : k < 231) (K : Known k q c) (w : FlatWay k q c) : Rove c.p.ram where
  grounded := K.posed.footing.1
  page := K.posed.footing.2
  lifted := w.lifted
  sane := (stage_says K.settled K.does (by omega) K.near).2
  near one far := ((w.flat (by omega)).near one far).inv

#print axioms FlatWay.rove
end Wide
end Smb.Level.Surface
