import Smb.Level.Surface.SkyClimb
import Smb.Level.Surface.SkyRun
import Smb.Level.Surface.AboveRun
import Smb.Level.Surface.HitHalf
import Smb.Level.Surface.HitElse

/-!
# One frame keeps `High`

`High.frame`: a frame of normal control from `Sound`, `Herd` and `$B5` at most 1. On the way:

* his routine: `High.move`;
* the collision: with `$B5` = 0 it does nothing (`sky_run`); with `$B5` not 0 it leaves `$B5`, and gives him no speed upwards above 5 pixels (`Slow`), so he is on the screen;
* the enemies: a stomp sends him up with 4 pixels a frame, from the screen or from `$CE` at `$E0` or more, as above that he is out of sight (`Unseen`, `hid_kept`).

Nothing is asked of the level.
-/
namespace Smb.Level.Surface.Skies
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Surface.Steer Smb.Level.Surface.Soon
open Smb.Level.Surface.Falling (vert flying gripping gliding Collided Riding Elsewhere Downed Untouched still_cells one9F upFam blockW landFam landW
  poleFam poleJ runOk upC)

/-! ## The collision -/

/-- His gravity, and no speed upwards above 5 pixels a frame. -/
structure Slow (r : Ram) : Prop where
  pull : 0x1E ≤ r 0x70A ∧ (0x1E ≤ r 0x709 ∨ cat (r 0x9F) (r 0x433) = 0)
  speed : 0xFB ≤ r 0x9F ∨ r 0x9F < 0x80

theorem High.slow {r : Ram} (h : High r) : Slow r := ⟨h.pull, h.speed⟩

theorem Slow.kept {r r' : Ram} (h : Slow r) (e : ∀ i ∈ vert, r' i = r i) : Slow r' := by
  obtain ⟨p, s⟩ := h
  refine ⟨?_, ?_⟩
  · rw [e 0x70A (by decide), e 0x709 (by decide), e 0x9F (by decide), e 0x433 (by decide)]; exact p
  · rw [e 0x9F (by decide)]; exact s

theorem cat_up {a b : UInt8} (h : 0x80 ≤ a) : cat a b ≠ 0 := by unfold cat; intro e; bv_decide

/-- He bumps his head. -/
theorem Slow.set {w : List (UInt16 × UInt16)} {v : UInt8} {r r' : Ram} (h : Slow r) (d : Did (upFam w v) r r') (hv : 0xFB ≤ v ∨ v < 0x80)
    (hw : ([0x709, 0x70A] : List UInt16).all (fun a => !inRanges w a) = true) : Slow r' := by
  obtain ⟨F, hF, q, hq, pre, ⟨l, hl, post⟩, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  obtain rfl := List.mem_singleton.1 hq
  obtain rfl := List.mem_singleton.1 hl
  have e : ∀ i ∈ ([0x709, 0x70A] : List UInt16), r' i = r i := fun i hi => same i (by revert i; decide) (by simpa using List.all_eq_true.1 hw i hi)
  have up : 0x80 ≤ r 0x9F := by simpa using mem_bytes.1 (pre (0x9F, bytes (0x80 ≤ ·)) (List.mem_singleton.2 rfl))
  have v' : r' 0x9F = v := by simpa [VS.mem] using post (0x9F, .set [v]) (List.mem_singleton.2 rfl)
  exact ⟨⟨by rw [e _ (by decide)]; exact h.pull.1, .inl (by rw [e _ (by decide)]; exact h.pull.2.resolve_right (cat_up up))⟩, by rw [v']; exact hv⟩

/-- He lands. -/
theorem Slow.land {r r' : Ram} (h : Slow r) (d : Did landFam r r') : Slow r' := by
  obtain ⟨F, hF, q, hq, _, ⟨l, hl, post⟩, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  obtain ⟨n, _, rfl⟩ := List.mem_map.1 hq
  obtain ⟨g, _, rfl⟩ := List.mem_map.1 hl
  replace same : ∀ a, a < 0x800 → inRanges landW a = false → r' a = r a := same
  have c2 : r' 0x9F = 0 := by simpa [VS.mem] using post (0x9F, .set [0]) (by simp)
  have c4 : r' 0x433 = 0 := by simpa [VS.mem] using post (0x433, .set [0]) (by simp)
  exact ⟨⟨by rw [same _ (by decide) (by decide)]; exact h.pull.1, .inr (by rw [c2, c4]; decide)⟩, .inr (by rw [c2]; decide)⟩

/-- **The collision keeps `Slow`**, or he holds the pole. -/
theorem collides_slow {r r' : Ram} (t : Trip false true flying (effs2 Falling.collides) r r') (h : Slow r) : Slow r' ∨ r' 0x0E = 4 := by
  have go {j : Station late} {js : List (Station late)} {x : Ram} (hj : j.2.2 = flying) (o : j.1 = .opt) (ef : ∀ a b, j.2.1.eff a b → Slow a → Slow b)
      (next : ∀ {x}, Trip false true flying (effs2 js) x r' → Slow x → Slow r' ∨ r' 0x0E = 4)
      (t : Trip false true flying (effs2 (j :: js)) x r') (h : Slow x) : Slow r' ∨ r' 0x0E = 4 := by
    rcases t with ⟨_, t⟩ | ⟨e, _⟩ | ⟨a, b, s, e, t⟩
    · exact next t h
    · rw [o] at e; cases e
    · have t : Trip false true j.2.2 (effs2 js) b r' := t
      rw [hj] at t
      exact next t (ef a b e (h.kept (still_cells s (by native_decide))))
  have mark {a b : Ram} (e' : b = a) (h : Slow a) : Slow b := e' ▸ h
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => h.set (w := one9F) (v := 1) e (.inr (by decide)) (by decide)) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => h.set (w := blockW) (v := 0) e (.inr (by decide)) (by decide)) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => h.set (w := one9F) (v := 0xFE) e (.inl (by decide)) (by decide)) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => ?_) (fun t h => ?_) t h
  · obtain ⟨F, hF, _, _, _, _, same⟩ : Did latePower a b := e
    obtain rfl := List.mem_singleton.1 hF
    exact h.kept fun i hi => same i (by revert i; decide) (by revert i; decide)
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => h.land e) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => h.kept fun i hi => (show Push.Pushed a b from e).1 i (by revert i; decide)) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t h
  rcases Trip.opt t with t | ⟨a, b, s, e, t⟩
  · exact .inl (h.kept (still_cells t.2 (by native_decide)))
  · right
    obtain ⟨F, hF, q, hq, _, ⟨l, hl, k⟩, _⟩ : Did poleFam a b := e
    obtain rfl := List.mem_singleton.1 hF
    obtain rfl := List.mem_singleton.1 hq
    obtain rfl := List.mem_singleton.1 hl
    rw [t.2.1 0x0E List.mem_cons_self]
    simpa [VS.mem] using k (0x0E, .set [4]) (List.mem_singleton.2 rfl)

theorem collided_slow {r e : Ram} (C : Collided r e) (h : Slow r) (e8 : e 0x0E = 8) : Slow e := by
  obtain ⟨d, t, s⟩ := C
  rcases collides_slow t h with k | k
  · exact k.kept (still_cells s (by native_decide))
  · rcases s.2 (0x0E, .set [6]) (List.mem_singleton.2 rfl) with g | g
    · rw [e8, k] at g; cases g
    · have : e 0x0E = 6 := by simpa [VS.mem] using g
      rw [e8] at this; cases this

theorem w_up {a b : UInt8} (V : Nat) (v : UInt8) (hv : 0x10000 ≤ 256 * v.toNat + V) (h : v ≤ a ∨ a < 0x80) : (cat a b).toNat < 0x8000 ∨ 65536 ≤ (cat a b).toNat + V := by
  rcases h with h | h
  · right
    have : (cat a b).toNat = 256 * a.toNat + b.toNat := by
      have e : cat a b = a.toUInt16 * 256 + b.toUInt16 := by unfold cat; bv_decide
      have := a.toNat_lt; have := b.toNat_lt
      rw [e, UInt16.toNat_add, UInt16.toNat_mul, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16, show (256 : UInt16).toNat = 256 from by decide]
      omega
    have := UInt8.le_iff_toNat_le.1 h
    omega
  · left; exact w_nat.1 (by rw [cat_80]; exact h)

/-- **On the screen** `Slow` is enough. -/
theorem Slow.high {r : Ram} (h : Slow r) (b : r 0xB5 ≠ 0) (t : 0x810000 ≤ (tall r).toNat) : High r :=
  ⟨h.pull, h.speed, fun _ => b, Climb.slow 1280 (w_up 1280 0xFB (by decide) h.speed) (by omega) (by omega)⟩

/-! ## At the enemies -/

/-- At `$AEF6`, under control. -/
structure Poses (e : Ram) : Prop where
  mid : Falling.Midway e
  high : High e
  /-- He is on the screen, or `$B5` = 0. -/
  shown : e 0xB5 ≠ 0 → 0x810000 ≤ (tall e).toNat
  unseen : Unseen e

theorem page_on {b c m c' m' : UInt8} (z : b ≠ 0) (lo : 0x808D00 ≤ high24 b c m) (hi : high24 b c m ≤ 0x8205FF) : 0x810000 ≤ high24 b c' m' := by
  unfold high24 at *; bv_decide

theorem tall_on {r r' : Ram} (h : High r) (hi : tall r ≤ 0x8205FF) (b : r 0xB5 ≠ 0) (e : r' 0xB5 = r 0xB5) : 0x810000 ≤ (tall r').toNat := by
  have : 0x810000 ≤ tall r' := by
    unfold tall; rw [e]
    exact page_on b (c := r 0xCE) (m := r 0x416) (UInt32.le_iff_toNat_le.2 h.climb.1) hi
  exact UInt32.le_iff_toNat_le.1 this

theorem low_page {r : Ram} (c : 0xE0 ≤ r 0xCE) (z : r 0xB5 = 0) : 0x80E000 ≤ (tall r).toNat := by
  have : 0x80E000 ≤ tall r := by unfold tall high24; rw [z]; bv_decide
  exact UInt32.le_iff_toNat_le.1 this

/-- **A stomp** from there. -/
theorem Poses.stomped {e r : Ram} {v : UInt8} (P : Poses e) (s : Hits.Stomped v e r) (c : e 0xB5 = 0 → 0xE0 ≤ e 0xCE) : High r := by
  have k (i : UInt16) (hi : i ∈ Hits.rest) := s.rest i hi
  have t : tall r = tall e := tall_congr fun i hi => k i (by revert i; decide)
  have n : cat (e 0x9F) (e 0x433) ≠ 0 := by
    have := s.down.1; intro z; unfold cat at z; revert this z; generalize e 0x9F = a; generalize e 0x433 = b; intro h z; bv_decide
  refine ⟨⟨by rw [k _ (by decide)]; exact P.high.pull.1, .inl (by rw [k _ (by decide)]; exact P.high.pull.2.resolve_right n)⟩, .inl (by rw [s.up]; decide),
    by rw [k 0x1D (by decide), k 0xB5 (by decide)]; exact P.high.stands, ?_⟩
  have lo : 0x80E000 ≤ (tall r).toNat := by
    rw [t]
    by_cases z : e 0xB5 = 0
    · exact low_page (c z) z
    · exact Nat.le_trans (by decide) (P.shown z)
  exact Climb.slow 1024 (w_up 1024 0xFC (by decide) (.inl (by rw [s.up]; decide))) (by omega) (by omega)

/-- **The second half of a frame.** -/
theorem Poses.half {n0 n1 : Nat} (h0 : n0 ≤ 5000) (h1 : n1 ≤ 5000) {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (H : Herd n0 n1 c.p.ram)
    (P : Poses c.p.ram) : Thru late.spec V c (late.Ran (fun _ r' => r' 0x0E = 8 → High r') c.p.ram) := by
  have run := (Hits.slots_hit h0 h1 h b H P.mid.play.mode P.mid.armed).bind fun _ g => Hits.tail_hit P.mid.play.mode P.mid.play.size g
  have same {r' : Ram} (e : ∀ a ∈ Hits.his, r' a = c.p.ram a) : High r' := P.high.congr fun i hi => e i (by revert i; decide)
  by_cases z : c.p.ram 0xB5 = 0 ∧ c.p.ram 0xCE < 0xE0
  · refine (run.both (hid_kept h b P.mid.play.mode (P.unseen z.1 z.2)) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ x => x.1)).mono fun c' ⟨R, _, stay⟩ =>
      ⟨R.here, R.flags, R.mem, R.two, R.same, fun e8 => ?_⟩
    have no {v : UInt8} (hv : v ≠ 0) (s : Hits.Stomped v c.p.ram c'.p.ram) : False := hv (s.count.symm.trans (stay.trans s.none))
    rcases R.rel.2 with o | e | s | ⟨s, _⟩
    · exact absurd e8 o.ne
    · exact same e
    · exact (no (by decide) s).elim
    · exact (no (by decide) s).elim
  · have low (b0 : c.p.ram 0xB5 = 0) : 0xE0 ≤ c.p.ram 0xCE := (u8_split _ _).resolve_left fun l => z ⟨b0, l⟩
    refine run.mono fun c' R => ⟨R.here, R.flags, R.mem, R.two, R.same, fun e8 => ?_⟩
    rcases R.rel.2 with o | e | s | ⟨s, _⟩
    · exact absurd e8 o.ne
    · exact same e
    · exact P.stomped s low
    · exact P.stomped s low

/-! ## The first half -/

/-- At the enemies, `r` before the frame. -/
structure Halfway (n : Nat) (r : Ram) (c : Plan.Core) : Prop where
  here : Here 0xAEF6 0xF9 .top c
  body : Has bodyC c.p.ram
  saved : ∀ a ∈ saved, c.p.ram a = r a
  herd : Herd n n c.p.ram
  him : Poses c.p.ram ∨ Elsewhere c.p.ram

private theorem kept_move : ∀ i ∈ allKept.held, (i < 0x800 ∧ inRanges moveRanges i = false) ∧ i ∈ Steer.foes := by
  have : (allKept.held.all fun i => (decide (i < 0x800) && !inRanges moveRanges i) && Steer.foes.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem whole_kept : ∀ i ∈ wholeOf 0 ++ wholeOf 1, i ∈ allKept.held := by
  have : ((wholeOf 0 ++ wholeOf 1).all fun i => allKept.held.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem saved_move : ∀ a ∈ saved, a < 0x800 ∧ inRanges moveRanges a = false := by decide
private theorem steer_move' : ∀ d ∈ stSteer, d.1 < 0x800 ∧ inRanges moveRanges d.1 = false := by decide
private theorem sky_out : (((bodyC.map fun d : UInt16 × VS => d.1) ++ saved ++ allKept.held ++ vert ++ Falling.calm ++ [0x0E, 0x3D0]).all
    fun a => decide (a < 0x800) && !inRanges skyW a) = true := by native_decide

theorem near_hi {a b : UInt32} (h : Near24 a b) (t : a ≤ 0x81FFFF) : b ≤ 0x8205FF := by unfold Near24 at h; bv_decide

variable {n : Nat} {r : Ram}

/-- **From behind his movement to the enemies.** `q` is what is known there. -/
theorem to_enemies (ok : runOk = true) {c : Plan.Core} (h : Here 0xB15A 0xF7 .top c) (k : Has stackC c.p.ram) (st : Has stSteer c.p.ram) (H : Herd n n c.p.ram)
    (A : Falling.Aloft c.p.ram) (M : Falling.Midway c.p.ram) (K : High c.p.ram) (hi : tall c.p.ram ≤ 0x8205FF) (un : Unseen c.p.ram) (sv : ∀ a ∈ saved, c.p.ram a = r a) :
    Thru late.spec V c (Halfway n r) := by
  by_cases z : c.p.ram 0xB5 = 0
  · -- above the screen
    have kc : Has skyC c.p.ram := fun d hd => by
      have b := behind_of k st
      simp only [skyC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · simp [VS.mem, z]
      · exact b _ (by simp [Falling.behindC, Falling.homeC])
      · exact b _ (by simp [Falling.behindC, Falling.homeC])
    refine (sky_run h kc).mono fun d ⟨h', s, s1⟩ => ?_
    have e := clear_of s sky_out
    have ev (i : UInt16) (hi : i ∈ vert) : d.p.ram i = c.p.ram i := e i (by simp [hi])
    have t : tall d.p.ram = tall c.p.ram := tall_congr fun i hi => ev i (by revert i; decide)
    have U : Untouched c.p.ram d.p.ram := fun a ha => e a (by simp [whole_kept a ha])
    have k1 : d.p.ram 0x1D = 0 → c.p.ram 0x1D = 0 := fun e0 => by
      rcases s1 with g | g | g
      · exact g ▸ e0
      · rw [e0] at g; cases g
      · rw [e0] at g; cases g
    have sl := K.slow.kept ev
    refine ⟨h', fun x hx => ?_, fun a ha => (e a (by simp [ha])).trans (sv a ha), H.same fun a ha => e a (by simp [ha]), .inl ⟨⟨A.kept ev s1, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
    · rw [e x.1 (by simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (List.mem_map_of_mem hx))))))]
      exact behind_of k st x (by simp only [Falling.behindC, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr hx))))
    · exact ⟨(e _ (by simp)).trans M.play.mode, (e _ (by simp [Falling.calm])).trans M.play.freeze, (e _ (by simp [Falling.calm])).trans M.play.size⟩
    · rw [e 0x791 (by simp [Falling.calm])]
      exact M.armed.imp id fun ⟨a, b, c⟩ => ⟨a, U.downed (.inl rfl) b, U.downed (.inr rfl) c⟩
    · refine ⟨sl.pull, sl.speed, fun e0 => absurd z (K.stands (k1 e0)), ?_⟩
      rw [t, ev 0x9F (by decide), ev 0x433 (by decide)]; exact K.climb
    · intro b; exact absurd ((ev _ (by decide)).trans z) b
    · intro b l
      rw [ev _ (by decide)] at b l
      rw [e 0x3D0 (by simp)]; exact un b l
  · -- on the screen
    refine (Falling.collide_run ok h (behind_of k st)).mono fun d ⟨h', b, s, C⟩ => ⟨h', b, fun a ha => (s a ha).trans (sv a ha), C.herd H, ?_⟩
    rcases C.riding (r0 := c.p.ram) ⟨A, .inl M.play.mode, fun _ _ => rfl⟩ with ⟨G, e8⟩ | g
    · have pl : Falling.Lower c.p.ram d.p.ram := by
        rcases C.place with p | p | p
        · exact p.1
        · rw [e8] at p; cases p
        · rw [e8] at p; cases p
      have b' : d.p.ram 0xB5 ≠ 0 := by rw [pl.1]; exact z
      have on := tall_on K hi z pl.1
      refine .inl ⟨⟨G.aloft, ⟨e8, (G.calm _ (by decide)).trans M.play.freeze, (G.calm _ (by decide)).trans M.play.size⟩, ?_⟩,
        (collided_slow C K.slow e8).high b' on, fun _ => on, fun e => absurd e b'⟩
      rw [G.calm 0x791 (by decide)]
      exact M.armed.imp id fun ⟨a, b, c⟩ => ⟨a, C.untouched.downed (.inl rfl) b, C.untouched.downed (.inr rfl) c⟩
    · exact .inr g

/-- **From the start of a frame to the enemies**, or a paused frame. -/
theorem first (ok : runOk = true) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (S : Falling.Sound c.p.ram) (H : Herd n n c.p.ram) (page : c.p.ram 0xB5 ≤ 1) (K : High c.p.ram) :
    Thru late.spec [] c fun c' => Halted c.p.ram c' ∨ Halfway n c.p.ram c' := by
  have play {q : Ram} (a : q 0x0E = 8) (b : q 0x70B = 0) (c : q 0x747 = 0) : Has stSteer q := fun d hd => by
    simp only [stSteer, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simp [VS.mem, a]
    · simp [VS.mem, b]
    · simp [VS.mem, c]
  refine (to_routine_time h hf h2 m (play S.play.mode S.play.size S.play.freeze)).bind fun c1 k => ?_
  rcases k with ⟨k, _⟩ | ⟨k, _, _⟩
  · exact Thru.here k.here.bad (k.mem.quiet late_limits) (.inl k)
  have sm : Same c.p.ram c1.p.ram := k.same
  have e8 : c1.p.ram 0x0E = 8 := (sm _ (by decide)).trans S.play.mode
  have eB : c1.p.ram 0x70B = 0 := (sm _ (by decide)).trans S.play.size
  have e7 : c1.p.ram 0x747 = 0 := (sm _ (by decide)).trans S.play.freeze
  have dry := sm.dry (mem_dry m).1
  have air : Falling.Airy c1.p.ram := S.aloft.toAiry.keeps (fun i hi => sm i (by revert i; decide)) (.inl (sm _ (by decide)))
  have sta : c1.p.ram 0x1D = 0 ∨ c1.p.ram 0x1D = 1 ∨ c1.p.ram 0x1D = 2 := by rw [sm _ (by decide)]; exact S.aloft.state
  have falls : Fall.Falls c1.p.ram := ⟨air.speed, sta⟩
  have page1 : c1.p.ram 0xB5 ≤ 1 := by rw [sm _ (by decide)]; exact page
  have K1 := (K.congr fun i hi => sm i (by revert i; decide)).move dry e8 falls page1
  refine (Thru.drop (behind k.here k.stack e8 ⟨sta, Fall.walks dry falls eB⟩)).bind fun c2 ⟨⟨h2, k2, mv⟩, un⟩ => ?_
  have ag := mv.agree
  have g : Fall.Falls (moveRam c1.p.ram) := by
    rw [Stride.moveRam_eq]
    exact move_falls' dry falls (by rw [e8]; decide)
  have A : Falling.Aloft c2.p.ram := ⟨air.went sta dry (by rw [e8]; decide) ag, by rw [ag 0x1D (by decide)]; exact g.state⟩
  have hd : ∀ i ∈ allKept.held, c2.p.ram i = c.p.ram i := fun i hi =>
    (mv.same i (kept_move i hi).1.1 (kept_move i hi).1.2).trans (sm i (foe_cell (kept_move i hi).2))
  have U : Untouched c.p.ram c2.p.ram := fun a ha => hd a (whole_kept a ha)
  have eight : c2.p.ram 0x0E = 8 := (mv.same _ (by decide) (by decide)).trans e8
  have small : c2.p.ram 0x70B = 0 := (mv.same _ (by decide) (by decide)).trans eB
  have free : c2.p.ram 0x747 = 0 := (mv.same _ (by decide) (by decide)).trans e7
  have M : Falling.Midway c2.p.ram := by
    refine ⟨A, ⟨eight, free, small⟩, ?_⟩
    rw [mv.same 0x791 (by decide) (by decide), k.ticks 0x791 (by native_decide)]
    rcases S.quiet with q | q | ⟨q, a, b⟩
    · exact .inl (by rw [q]; rfl)
    · exact .inl (by rw [q]; rfl)
    · exact .inr ⟨by rw [q]; rfl, U.downed (.inl rfl) a, U.downed (.inr rfl) b⟩
  have t : tall c2.p.ram = tall (moveRam c1.p.ram) := tall_congr fun i hi => ag i (by revert i; decide)
  have pg := page_tall (c := c1.p.ram 0xCE) (m := c1.p.ram 0x416) page1
  have near := tall_move dry e8 sta (vok_byte falls.speed) (UInt32.le_trans (by decide) pg.1) (UInt32.le_trans pg.2 (by decide))
  exact (Thru.drop (to_enemies ok h2 k2 (play eight small free) (H.same hd) A M (K1.congr fun i hi => ag i (by revert i; decide))
    (by rw [t]; exact near_hi near pg.2) un fun a ha => (mv.same a (saved_move a ha).1 (saved_move a ha).2).trans (k.saved a ha))).mono fun _ x => .inr x

/-! ## The frame -/

theorem halted_high {c : Plan.Core} (k : Halted r c) (K : High r) : High c.p.ram := K.congr fun i hi => k.same i (all_cell (by revert i; decide))

/-- **The body of a frame.** -/
theorem body_high (ok : runOk = true) (hn : n ≤ 5000) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (S : Falling.Sound c.p.ram) (H : Herd n n c.p.ram) (page : c.p.ram 0xB5 ≤ 1) (K : High c.p.ram) :
    Thru late.spec [] c (late.Ran (fun _ r' => r' 0x0E = 8 → High r') c.p.ram) := by
  refine (first ok h hf h2 m S H page K).bind fun c1 x => ?_
  rcases x with k | x
  · exact Thru.here k.here.bad (k.mem.quiet late_limits) ⟨k.here, k.flags, k.mem, k.two, k.saved, fun _ => halted_high k K⟩
  · rcases x.him with P | g
    · exact (Thru.drop (P.half hn hn x.here x.body x.herd)).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (x.saved i hi), R.rel⟩
    · exact (Thru.drop (Hits.half_else hn hn x.here x.body x.herd g)).mono fun _ R =>
        ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (x.saved i hi), fun e => absurd e R.rel.2⟩

/-- **One frame of normal control keeps `High`**, for any pad, anywhere. -/
theorem High.frame (ok : runOk = true) (hn : n ≤ 5000) {c : Plan.Core} (he : Entry late.Between c) (S : Falling.Sound c.p.ram) (H : Herd n n c.p.ram) (page : c.p.ram 0xB5 ≤ 1)
    (K : High c.p.ram) : ∀ m c', Tick oneOne c m c' → c'.p.ram 0x0E = 8 → High c'.p.ram := fun m c' t =>
  ((late_tick he fun d h hf e => body_high ok hn h hf (by rw [e]; exact he.ram.two) (by rw [e]; exact he.ram.mem) (by rw [e]; exact S) (by rw [e]; exact H)
    (by rw [e]; exact page) (by rw [e]; exact K)).2 m c' t).2.ram.2

#print axioms High.frame
end Smb.Level.Surface.Skies
