import Smb.Level.Surface.FlatKeep
import Smb.Level.Surface.RiseTrip
import Smb.Level.Surface.WideFooting
import Smb.Level.Surface.HitFar

/-!
# Near the floor a frame gives him no speed upwards but a jump off a row or a stomp, whatever his size

`rise_foes`: from `$B15A` to the enemies. If he rises there at `$CE` = `$A2` or more, his height and speed are those in front of the collision. Of the map it asks for `Overhead`: nothing in
rows 8 to 10 that a big Mario breaks, no coin and no hidden block in rows 8 to 11.
`rise_tick`: one tick from normal control into normal control: paused, or `Rides`: his height and speed near the floor are those of his movement, or he has stomped a goomba, which is possible only
if he starts the frame short of pixel 3009.5. Nothing is asked of his size (`$754`, `$756`).
-/
namespace Smb.Level.Surface.Falling
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Soon (Rising)

/-! ## The collision -/

/-- What the collision leaves of his fall: both gravities, and his speed unless he lands or came up from below. -/
structure Drops (r x : Ram) : Prop where
  pull : x 0x709 = r 0x709 ∧ x 0x70A = r 0x70A
  speed : x 0x9F = r 0x9F ∨ x 0x9F = 0 ∨ 0x80 ≤ r 0x9F

theorem Drops.refl (r : Ram) : Drops r r := ⟨⟨rfl, rfl⟩, .inl rfl⟩
theorem Drops.kept {r x y : Ram} (h : Drops r x) (e : ∀ i ∈ ([0x9F, 0x709, 0x70A] : List UInt16), y i = x i) : Drops r y :=
  ⟨⟨(e _ (by simp)).trans h.pull.1, (e _ (by simp)).trans h.pull.2⟩, by rw [e _ (by simp)]; exact h.speed⟩
theorem Drops.down {r x : Ram} (h : Drops r x) (d : r 0x9F < 0x80) : x 0x9F < 0x80 := by
  rcases h.speed with e | e | u
  · rw [e]; exact d
  · rw [e]; decide
  · exact absurd d (UInt8.not_lt.2 u)

/-- **On his way down he does not turn round in the collision**, or he holds the pole. -/
theorem collides_drops {r r' : Ram} (t : Trip false true flying (effs2 Falling.collides) r r') : Drops r r' ∨ r' 0x0E = 4 := by
  have still {a b : Ram} (s : flying.Still a b) (h : Drops r a) : Drops r b := h.kept (still_cells s (by native_decide))
  have go {j : Station late} {js : List (Station late)} {x : Ram} (hj : j.2.2 = flying) (o : j.1 = .opt) (ef : ∀ a b, j.2.1.eff a b → Drops r a → Drops r b)
      (next : ∀ {x}, Trip false true flying (effs2 js) x r' → Drops r x → Drops r r' ∨ r' 0x0E = 4)
      (t : Trip false true flying (effs2 (j :: js)) x r') (h : Drops r x) : Drops r r' ∨ r' 0x0E = 4 := by
    rcases t with ⟨_, t⟩ | ⟨e, _⟩ | ⟨a, b, s, e, t⟩
    · exact next t h
    · rw [o] at e; cases e
    · have t : Trip false true j.2.2 (effs2 js) b r' := t
      rw [hj] at t
      exact next t (ef a b e (still s h))
  have mark {a b : Ram} (e' : b = a) (h : Drops r a) : Drops r b := e' ▸ h
  -- his head only meets something on his way up
  have up {w : List (UInt16 × UInt16)} {v : UInt8} (hw : ([0x709, 0x70A] : List UInt16).all (fun a => !inRanges w a) = true) {a b : Ram} (d : Did (upFam w v) a b)
      (h : Drops r a) : Drops r b := by
    obtain ⟨F, hF, q, hq, pre, _, same⟩ := d
    obtain rfl := List.mem_singleton.1 hF
    obtain rfl := List.mem_singleton.1 hq
    have u : 0x80 ≤ a 0x9F := by simpa using mem_bytes.1 (pre (0x9F, bytes (0x80 ≤ ·)) (List.mem_singleton.2 rfl))
    have e : ∀ i ∈ ([0x709, 0x70A] : List UInt16), b i = a i := fun i hi => same i (by revert i; decide) (by simpa using List.all_eq_true.1 hw i hi)
    refine ⟨⟨(e _ (by simp)).trans h.pull.1, (e _ (by simp)).trans h.pull.2⟩, .inr (.inr ?_)⟩
    rcases h.speed with k | k | k
    · rw [← k]; exact u
    · rw [k] at u; exact absurd u (by decide)
    · exact k
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t (.refl r)
  refine go rfl rfl (fun a b e h => up (w := one9F) (v := 1) (by decide) e h) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => up (w := blockW) (v := 0) (by decide) e h) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => up (w := one9F) (v := 0xFE) (by decide) e h) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => ?_) (fun t h => ?_) t h
  · obtain ⟨F, hF, _, _, _, _, same⟩ : Did latePower a b := e
    obtain rfl := List.mem_singleton.1 hF
    exact h.kept fun i hi => same i (by revert i; decide) (by revert i; decide)
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => ?_) (fun t h => ?_) t h
  · obtain ⟨F, hF, q, hq, _, ⟨l, hl, post⟩, same⟩ : Did landFam a b := e
    obtain rfl := List.mem_singleton.1 hF
    obtain ⟨n, _, rfl⟩ := List.mem_map.1 hq
    obtain ⟨g, _, rfl⟩ := List.mem_map.1 hl
    replace same : ∀ a', a' < 0x800 → inRanges landW a' = false → b a' = a a' := same
    exact ⟨⟨(same _ (by decide) (by decide)).trans h.pull.1, (same _ (by decide) (by decide)).trans h.pull.2⟩,
      .inr (.inl (by simpa [VS.mem] using post (0x9F, .set [0]) (by simp)))⟩
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => h.kept fun i hi => (show Push.Pushed a b from e).1 i (by revert i; decide)) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t h
  rcases Trip.opt t with t | ⟨a, b, s, e, t⟩
  · exact .inl (still t.2 h)
  · right
    obtain ⟨F, hF, q, hq, _, ⟨l, hl, k⟩, _⟩ : Did poleFam a b := e
    obtain rfl := List.mem_singleton.1 hF
    obtain rfl := List.mem_singleton.1 hq
    obtain rfl := List.mem_singleton.1 hl
    rw [t.2.1 0x0E List.mem_cons_self]
    simpa [VS.mem] using k (0x0E, .set [4]) (List.mem_singleton.2 rfl)

theorem Collided.drops {q e : Ram} (C : Collided q e) (e8 : e 0x0E = 8) : Drops q e := by
  obtain ⟨d, t, s⟩ := C
  rcases collides_drops t with w | w
  · exact w.kept (still_cells s (by native_decide))
  · rcases Steer.glide_mode s with g | g
    · rw [e8, w] at g; cases g
    · rw [e8] at g; cases g

/-- `q` in front of the collision, `e` behind it: rising near the floor behind it, he rose the same before it. -/
def Unsped (q e : Ram) : Prop := q 0xB5 = 1 → q 0xCE < 0xB5 → Rising e → airOf e = airOf q

theorem not_down {r : Ram} (up : Rising r) : ¬ r 0x9F < 0x80 := fun h => by
  have w : 0x8000 ≤ Smb.Level.Play.cat (r 0x9F) (r 0x433) := up.2.1
  unfold Smb.Level.Play.cat at w; revert h w; generalize r 0x9F = a; generalize r 0x433 = b; intro h w; bv_decide
theorem high_byte {r : Ram} (up : Rising r) : 0xA2 ≤ r 0xCE := by
  have w : 0xA200 ≤ Smb.Level.Play.cat (r 0xCE) (r 0x416) := up.2.2
  unfold Smb.Level.Play.cat at w; revert w; generalize r 0xCE = a; generalize r 0x416 = b; intro w; bv_decide

theorem eased_unsped {q d e : Ram} (E : Eased q d) (s : gliding.Still d e) (e8 : e 0x0E = 8) : Unsped q e := fun _ _ up => by
  have v : ∀ i ∈ vert, e i = d i := still_cells s (by native_decide)
  rcases E with k | k | k
  · exact airOf_congr fun i hi => (v i (by revert i; decide)).trans (k i (by revert i; decide))
  · exact absurd (by rw [v _ (by decide)]; exact k) (not_down up)
  · rcases Steer.glide_mode s with g | g
    · rw [e8, k] at g; cases g
    · rw [e8] at g; cases g

/-- **From behind his movement to the enemies**: `collide_run`, with `Unsped` while he stays in normal control. -/
theorem rise_foes (ok : runOk = true) {c : Plan.Core} (h : Here 0xB15A 0xF7 .top c) (m : Has behindC c.p.ram) (f : Overhead c.p.ram)
    (st : c.p.ram 0x1D = 0 ∨ c.p.ram 0x1D = 1 ∨ c.p.ram 0x1D = 2) :
    Thru late.spec V c fun e => (Here 0xAEF6 0xF9 .top e ∧ Has bodyC e.p.ram ∧ (∀ a ∈ saved, e.p.ram a = c.p.ram a) ∧ Collided c.p.ram e.p.ram) ∧
      (e.p.ram 0x0E = 8 → Unsped c.p.ram e.p.ram) := by
  have e8 : c.p.ram 0x0E = 8 := by simpa [VS.mem] using m (0x0E, .set [8]) List.mem_cons_self
  by_cases C : Climbing c.p.ram
  · have b : Has (homeC ++ bodyC) c.p.ram := fun d hd => m d (by simp only [behindC, List.mem_cons]; exact .inr (.inr (.inr hd)))
    refine (rise_run h b f C).bind fun d ⟨h1, b1, s1, E, t⟩ => ?_
    have R : Runs (effs2 collides) c.p.ram d := ⟨h1, b1, s1, rise_collides t⟩
    exact (runs_foes R e8).mono fun e ⟨g, k, s, t'⟩ => ⟨⟨g, k, s, d.p.ram, R.2.2.2, t'⟩, eased_unsped E t'⟩
  · refine (collides_runs ok h m).bind fun d R => ?_
    refine (runs_foes R e8).mono fun e ⟨g, k, s, t'⟩ => ⟨⟨g, k, s, d.p.ram, R.2.2.2, t'⟩, fun e' one lo up => ?_⟩
    have L := (Steer.Collided.beside ⟨d.p.ram, R.2.2.2, t'⟩ e').1
    have hi : 0xA2 ≤ c.p.ram 0xCE := UInt8.le_trans (high_byte up) L.2.2
    have dn : c.p.ram 0x9F < 0x80 := UInt8.not_le.1 fun u => C ⟨e8, one, st, hi, lo, u⟩
    exact absurd ((Collided.drops ⟨d.p.ram, R.2.2.2, t'⟩ e').down dn) (not_down up)

#print axioms rise_foes
end Smb.Level.Surface.Falling

namespace Smb.Level.Surface.Soon
open Smb Smb.Model.Play Smb.Sim Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Falling (Airy Lower Unsped)

/-- He has stomped a goomba: 4 pixels a frame upwards, with the gravities of his movement, behind which he was falling by a pixel a frame or more, or came up from below. -/
structure Stomps (q r' : Ram) : Prop where
  up : r' 0x9F = 0xFC
  pull : r' 0x709 = q 0x709 ∧ r' 0x70A = q 0x70A
  fell : 1 ≤ q 0x9F

/-- **One run that is not paused**, as far as his height and speed near the floor go. `r`: his routine begins; `q`: behind it; `r'`: his routine in the next frame. -/
structure Rides (r q r' : Ram) : Prop where
  sink : Sink r q
  moves : r 0xB5 = 1 → Moves r
  air : Airy r
  low : Lower q r'
  /-- Pixel 3009.5: from there on the goombas are left of him. -/
  rises : Unsped q r' ∨ (placeR r < 770432 ∧ Stomps q r')

end Smb.Level.Surface.Soon

namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall
open Smb.Level.Room (lower)
open Smb.Level.Surface.Falling (Collided Overhead Unsped restRows rise_foes)

/-! ## From the start of a frame, whatever his size -/

/-- **Behind his movement**: `Crossing` without his size; `r` before the frame, `s` at his routine. -/
structure Passing (r s : Ram) (c : Plan.Core) : Prop where
  here : Here 0xB15A 0xF7 .top c
  stack : Has stackC c.p.ram
  steer : Has stSteer c.p.ram
  steered : Steered r s
  moved : Moved s c.p.ram
  box : Boxed c.p.ram
  base : ∀ a ∈ saved, c.p.ram a = r a
  held : ∀ a ∈ allKept.held, c.p.ram a = r a

private theorem kept_all : ∀ i ∈ allKept.held, (i < 0x800 ∧ inRanges moveRanges i = false) ∧ i ∈ cells := by
  have : (allKept.held.all fun i => (decide (i < 0x800) && !inRanges moveRanges i) && Steer.foes.contains i) = true := by native_decide
  intro i hi
  have := List.all_eq_true.1 this i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_iff_mem] at this
  exact ⟨this.1, foe_cell this.2⟩
private theorem saved_out : ∀ a ∈ saved, a < 0x800 ∧ inRanges moveRanges a = false := by decide

/-- **From the start of a frame to the collision**, or a paused frame; the cells `w` are as they were. `cross_with` for any size. -/
theorem pass_with {w : List UInt16} (F : Follows w) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (f : Fit7 c.p.ram) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) :
    Thru late.spec [] c fun c' => Halted c.p.ram c' ∨ ∃ s, Passing c.p.ram s c' ∧ ∀ a ∈ w, c'.p.ram a = c.p.ram a := by
  refine (to_routine_with F h hf h2 m (steer_has e8 z z7)).bind fun c1 k => ?_
  rcases k with ⟨k, _⟩ | ⟨k, _, _, kl⟩
  · exact Thru.here k.here.bad (k.mem.quiet late_limits) (.inl k)
  have sm : Same c.p.ram c1.p.ram := k.same
  have st := steer_has ((sm _ (by decide)).trans e8) ((sm _ (by decide)).trans z) ((sm _ (by decide)).trans z7)
  refine (Thru.drop (boxes c1 k.here k.stack ((sm _ (by decide)).trans e8) (f.steady m sm z))).mono fun c2 ⟨⟨h', k2, m2⟩, bx⟩ => .inr ⟨c1.p.ram, ?_, fun a ha => ?_⟩
  · exact {
      here := h', stack := k2, steered := ⟨sm, k.ticks⟩, moved := m2, box := bx
      steer := st.same fun d hd => by
        simp only [stSteer, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> exact m2.same _ (by decide) (by decide)
      base := fun i hi => (m2.same i (saved_out i hi).1 (saved_out i hi).2).trans (k.saved i hi)
      held := fun i hi => (m2.same i (kept_all i hi).1.1 (kept_all i hi).1.2).trans (sm i (kept_all i hi).2) }
  · have o := F.clear a ha
    exact (m2.same a o.1 o.2.2.1).trans (kl a ha)

/-! ## The frame -/

/-- What a frame in normal control does to his height and speed: nothing, or `Rides`. -/
def Rode (r r' : Ram) : Prop := Same r r' ∨ ∃ s q, Same r s ∧ Rides s q r'

private theorem ride_his : ∀ i ∈ (0x1D : UInt16) :: Falling.vert, i ∈ Hits.his := by decide

/-- **One tick from normal control into normal control**, short of pixel 3197.5, for any pad and any size. `over` is what is asked of the map in front of the collision. -/
theorem rise_tick {n : Nat} (hn : n ≤ 401) {c : Plan.Core} (E : Entry late.Between c) (f : Fit8 c.p.ram) (H : Herd n n c.p.ram) (w7 : Rested c.p.ram)
    (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) (hi : placeR c.p.ram < 818560)
    (over : ∀ q : Ram, (∀ a ∈ restRows, q a = c.p.ram a) → placeR c.p.ram ≤ placeR q + 640 → placeR q ≤ placeR c.p.ram + 640 → Overhead q) :
    ∀ m c', Tick oneOne c m c' → c'.p.ram 0x0E = 8 → Rode c.p.ram c'.p.ram := by
  have m := E.ram.mem
  refine fun k c' t => ((late_tick (R := fun r r' => r' 0x0E = 8 → Rode r r') E fun d h' hf e => ?_).2 k c' t).2.ram.2
  rw [← e] at m f H w7 e8 z z7 hi over
  refine (pass_with rest_follows h' hf (by rw [e]; exact E.ram.two) m f.toFit7 e8 z z7).bind fun c1 k => ?_
  rcases k with k | ⟨s, x, kl⟩
  · exact Thru.here k.here.bad (k.mem.quiet late_limits) ⟨k.here, k.flags, k.mem, k.two, k.saved, fun _ => .inl (of_all k.same)⟩
  have sm := x.steered.same
  have wh := f.moved m sm x.moved
  have eng : c1.p.ram 0x0E = 8 := by simpa [VS.mem] using x.steer (0x0E, .set [8]) (by simp [stSteer])
  have siz : c1.p.ram 0x70B = 0 := by simpa [VS.mem] using x.steer (0x70B, .set [0]) (by simp [stSteer])
  have st : c1.p.ram 0x1D = 0 ∨ c1.p.ram 0x1D = 1 ∨ c1.p.ram 0x1D = 2 := by
    have g : Fall.Falls (moveRam s) := by
      rw [Stride.moveRam_eq]
      exact move_falls' (sm.dry (mem_dry m).1) (f.falls sm) (by rw [sm _ (by decide), e8]; decide)
    exact (g.congr fun i hi => x.moved.agree i (by revert i; decide)).state
  refine Thru.drop ((rise_foes Falling.run_checked x.here (behind_of x.stack x.steer) (over _ kl wh.1 wh.2) st).bind fun c2 ⟨⟨h, b, sv, C⟩, U⟩ => ?_)
  have sr (i : UInt16) (hi : i ∈ saved) : c2.p.ram i = d.p.ram i := (sv i hi).trans (x.base i hi)
  have Hd := C.herd (H.same x.held)
  have gone (e : c2.p.ram 0x0E = 3 ∨ c2.p.ram 0x0E = 4 ∨ c2.p.ram 0x0E = 6) :
      Thru late.spec V c2 (late.Ran (fun r r' => r' 0x0E = 8 → Rode r r') d.p.ram) := by
    refine (else_half (by omega) e h b Hd rfl).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), fun e' => ?_⟩
    rcases R.rel.2 with o | ⟨o | ⟨_, o⟩, _⟩
    · exact absurd e' o.1.ne
    · rw [← o, e'] at e; exact absurd e (by decide)
    · rw [e'] at o; exact absurd o (by decide)
  rcases Collided.mode C eng with e | e | e | e
  · have two := Collided.two C e
    have fast := Collided.fast C e
    have B := Collided.beside C e
    have kept (i : UInt16) (hi : i ∈ wholeOf 0 ++ wholeOf 1) : i ∈ allKept.held := List.mem_append_left _ hi
    have w8 : Armed c2.p.ram := armed_of w7 ((two _ (by simp)).trans ((x.moved.same _ (by decide) (by decide)).trans (x.steered.ticks _ (by decide))))
      fun k hk g => (Falling.Collided.untouched C).downed hk (Falling.Untouched.downed hk (fun a ha => x.held a (kept a ha)) g)
    -- what he does behind the enemies
    have ends {e' : Ram} (v : ∀ i ∈ ([0xCE, 0xB5, 0x416, 0x1D, 0x709, 0x70A] : List UInt16), e' i = c2.p.ram i)
        (k : Unsped c1.p.ram e' ∨ (placeR d.p.ram < 770432 ∧ Stomps c1.p.ram e')) : Rode d.p.ram e' :=
      have es : placeR s = placeR d.p.ram := congrArg Foot.p sm.foot
      .inr ⟨s, c1.p.ram, sm, f.sink m e8 sm x.moved, f.moves m e8 sm, f.air sm,
        B.1.trans ⟨v _ (by simp), v _ (by simp), by rw [v _ (by simp)]; exact UInt8.le_refl _⟩, by rwa [es]⟩
    have calm {e' : Ram} (p : ∀ a ∈ Hits.his, e' a = c2.p.ram a) : Unsped c1.p.ram e' := fun one lo up => by
      have v (i : UInt16) (hi : i ∈ (0x1D : UInt16) :: Falling.vert) := p i (ride_his i hi)
      have ae : airOf e' = airOf c2.p.ram := airOf_congr fun i hi => v i (by revert i; decide)
      rw [ae]
      refine U e one lo ?_
      unfold Rising at up ⊢; rwa [ae, v 0x1D (by decide)] at up
    by_cases far : 770432 ≤ placeR d.p.ram
    · obtain ⟨p1, p2⟩ := aside_px B.2 (by omega) (by omega)
      obtain ⟨g, G⟩ := f.right m sm x.moved x.box (fun i hi => fast i (by revert i; decide)) e ⟨p1, p2.imp id (.imp id And.left)⟩ (by omega) (by omega)
      refine (Hits.half_far hn hn h b Hd G ((two _ (by simp)).trans siz) w8).mono fun _ R =>
        ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), fun e' => ?_⟩
      rcases R.rel.2 with o | p
      · exact absurd e' o.ne
      · exact ends (fun i hi => p i (by revert i; decide)) (.inl (calm p))
    · refine (half_after (by omega) (by omega) h b Hd e ((two _ (by simp)).trans siz) w8).mono fun _ R =>
        ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), fun e' => ?_⟩
      have D := C.drops e
      have stomp {v : UInt8} {z : Ram} (S : Hits.Stomped v c2.p.ram z) : Rode d.p.ram z := by
        refine ends (fun i hi => S.rest i (by revert i; decide)) (.inr ⟨by omega, S.up, ⟨(S.rest _ (by decide)).trans D.pull.1, (S.rest _ (by decide)).trans D.pull.2⟩, ?_⟩)
        rcases D.speed with k | k | k
        · rw [← k]; exact S.down.1
        · have := S.down.1; rw [k] at this; exact absurd this (by decide)
        · exact UInt8.le_trans (by decide) k
      rcases R.rel.1.2 with o | p | S | ⟨S, _⟩
      · exact absurd e' o.ne
      · exact ends (fun i hi => p i (by revert i; decide)) (.inl (calm p))
      · exact stomp S
      · exact stomp S
  · exact gone (.inl e)
  · exact gone (.inr (.inr e))
  · exact gone (.inr (.inl e))

#print axioms rise_tick
end Smb.Level.Surface.Steer
