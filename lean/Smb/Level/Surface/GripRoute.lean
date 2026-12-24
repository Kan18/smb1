import Smb.Level.Surface.GripPass
import Smb.Level.Surface.HaltRoute
import Smb.Level.Surface.WideTimeless

/-!
# A frame of normal control in `last`, at any size and at any time: the frame from its checks

`GripChecks` is what the solver has to say; `GripChecks.frame` is the frame. As in `WideTimeless` nothing is asked of the time: `Edgy` holds for the one step from 1300 to 1301.
-/
namespace Smb.Level.Surface.Grip
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Stride Fall
open Smb.Bound.Opening33 (X readX)
open Smb.Bound.SpeedLink (HC hc)
open Smb.Level.Surface.Halt (lastKit moveS Parts lane_is)

/-- Short of pixel 3190 in "frame" 1300, and of 3192.5 behind it. -/
def Edgy (n : Nat) (_ : X) (p : Nat) : Prop := 1300 ≤ n ∧ p < 816640 + 640 * (n - 1300)
theorem edgy : Runner lastKit.lane 1301 Edgy where
  move _ h f := by obtain ⟨d, _, hp, hd⟩ := f.succ; unfold Edgy at *; omega
  short hn h := by unfold Edgy at h; rw [lane_is]; omega
  slow h := by unfold Edgy at h; omega

variable {r : Ram} {l m : Nat} {c c' : Plan.Core}

/-- What the first half needs: behind his routine he is short of pixel 3196, and does not climb. -/
theorem grip_needs (U : Unjolted Edgy 1300 r) (T : Truck lastKit.watch last.listEnd 0 2683 l r) (hl : l + 3 < 0xFF00) (dk : r 0x74E ≠ 0) : Needs2 sightWait head r := by
  have W : ∀ c, LockReady r c → ∀ d y, lastKit.moveJ.eff c d → Near [] d y → Hale y ∧ pace y < lastKit.lane * 256 ∧ Truck lastKit.watch last.listEnd 3 2683 (l + 3) d := by
    intro c L d y h4 h5
    have rd := L.ready
    have gc := rd.drift.hale U.hale
    have zc : c 0x70B = 0 := (rd.keep _ (by decide)).trans U.size
    have c8 : c 0x0E = 8 := (rd.keep _ (by decide)).trans U.engine
    have Tc := T.congr rd.load
    obtain ⟨g', _, T'⟩ := moved_numbers gc zc (by rw [c8]; decide) Tc hl h4 h5 (.inl rfl)
    refine ⟨g', ?_, T'⟩
    have S : Steer c := ⟨zc, gc.firm.edge, gc.firm.shown, gc.firm.speed, gc.firm.falls⟩
    have P := paced_moved c8 (by rw [rd.keep _ (by decide)]; exact dk) S (Tc.world (by omega)) h4 h5.col (h5.same _ (by simp)) (.inl rfl) (v := y 0x57) (.inl rfl)
    have ex : readX c = { readX r with v := r 0x57 } := by rw [rd.drift.speeds, rd.keep _ (by decide)]
    rw [ex, rd.drift.pace] at P
    exact edgy.short (by decide) (edgy.move (by decide) (U.run _ (.inl rfl)) P)
  refine Needs2.cons (fun h => nomatch h) fun a0 h1 => ⟨trivial, fun a h2 => ?_⟩
  have h2 : a = a0 := h2
  subst h2
  refine Needs2.cons (fun h => nomatch h) fun a1 h3 => ⟨trivial, fun b h4 => ?_⟩
  refine Needs2.cons (fun h => nomatch h) fun b1 h5 => ⟨trivial, fun c1 h6 => ?_⟩
  refine Needs2.cons (fun h => nomatch h) fun c h7 => ?_
  have L : LockReady r c := .of ((sight_less h1).1.trans (sight_less h3).1) h4 (sight_less h5).1 h6 (sight_less h7).1
  obtain ⟨n1, _⟩ := Kit.needs_of (k := lastKit) (j := moveJointAt last lastKit.lim [8, 0xA] lastKit.move) (ex := []) (b := 3) (fun _ => trivial) (W c L) hl
  refine ⟨⟨n1, fun d _ e => ⟨_, List.mem_singleton.2 rfl, fun x hx => ?_⟩⟩, fun d _ => Needs2.trivial (fun j hj x => ?_) d⟩
  · obtain rfl := List.mem_singleton.1 hx
    have g := (W c L d d e (moving_near (.refl _ _))).1.firm.falls.state
    simpa [VS.mem] using g
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact True.intro

theorem tail_free : ∀ j ∈ tail, ∀ r, j.2.1.need r := by
  simp only [tail, List.mem_cons, List.not_mem_nil, or_false]
  rintro j (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) r <;> exact True.intro

/-- **What the solver has to say.** -/
theorem parts (h1 : last.tripOk headText (some (0xAEF6, ends)) none sightWait (cuts2 head) [gateBox st] [] = true) (h2 : ∀ e ∈ ([3, 6, 8, 4] : List UInt8), TailOk e) :
    Parts last cells st (0xAEF6, ends) sightWait head (withMore [0x755] (lockEnds (foes [0x70B] []))) tail where
  start := grip_start
  gate := ⟨_, grip_gate⟩
  head := ⟨_, h1⟩
  tails := fun y hy => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact h2 e he
  within := by native_decide
  ext := Area.routine last_loader
  low := last_low

theorem parts_frame (K : Parts last cells st (0xAEF6, ends) sightWait head (withMore [0x755] (lockEnds (foes [0x70B] []))) tail) (E : Entry last.Between c) (g : Hale c.p.ram)
    (e8 : c.p.ram 0x0E = 8) (z7 : c.p.ram 0x747 = 0) (z0 : c.p.ram 0x70B = 0) (free : c.p.ram 0x723 = 0) (task : c.p.ram 0x746 = 0) (short : pace c.p.ram < 816640)
    (low : 2683 ≤ Scroll.screen c.p.ram) (high : Scroll.screen c.p.ram ≤ 3940) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry last.Between c' ∧
      (SightStill c.p.ram c'.p.ram ∧ c'.p.ram 0x0E = 8 ∨ SightMove c.p.ram c'.p.ram ∧ c'.p.ram 0x0E ≠ 4 ∧ c'.p.ram 0x0E ≠ 5 ∨ Gripped c.p.ram c'.p.ram) := by
  have x := K.route E (by
      simp only [st, st8, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro d (rfl | rfl | rfl | rfl | rfl) <;> simp [VS.mem, e8, z7, z0, free, task])
    (grip_needs (l := 3940) ⟨g, e8, z7, z0, fun _ _ => ⟨Nat.le_refl _, short⟩⟩ ⟨fun i => i.elim, fun i => i.elim, low, high⟩ (by omega) (lastKit.dry _ E.ram.mem))
    fun s _ _ _ => Needs2.trivial tail_free s
  rw [last_spec] at x
  refine ⟨x.1, fun m c' t => ?_⟩
  obtain ⟨m1, e⟩ := x.2 m c' t
  refine ⟨m1, { e with ram := e.ram.1 }, ?_⟩
  rcases e.ram.2 with t | ⟨s, _, t1, t2⟩
  · obtain ⟨g, g1⟩ := sight_less (gate_end t (by simp))
    have q := waiting_quiet (locks_less g)
    exact .inl ⟨⟨⟨⟨q.keep _ (by decide), q.drift⟩, (locks_same g).1, (locks_same g).2⟩, g1⟩, ((locks_less g).1 _ (by decide)).trans e8⟩
  · exact .inr (grip_both t1 t2 e8)

/-! ## With `Whole` -/

/-- `Whole.short` with another bound. -/
theorem _root_.Smb.Level.Surface.Wide.Whole.short_of {p q : Nat} {r : Ram} (W : Wide.Whole p r) (hp : p ≤ 3200) (hq : 807040 ≤ q) (h : placeR r < q) : pace r < q := by
  have l := W.low; have u := W.high
  have w : (hc r).L < 0xFF03 := UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)
  obtain ⟨a, b, c, d⟩ := Wide.dist_shown W.hale.firm.shown w (by omega)
  by_cases g : 1 ≤ Wide.dist r
  · have c := c (by omega)
    have := Wide.pace_gap (r := r) (by omega) w
    omega
  · have := W.short hp (by have := Wide.place_px r; omega)
    omega

/-- **What is known behind a grab** of everybody who was `Whole` in front of the frame. `a` is the frame up to the grab, before that moves
him onto the pole: there he is on the screen, and the screen has only moved if he was 76 pixels from its edge (75 behind a push). -/
structure Grasped (r r' : Ram) : Prop where
  engine : r' 0x0E = 4 ∨ r' 0x0E = 5 ∨ r' 0x0E = 6 ∨ r' 0x0E ∈ hits
  count : r' 9 = r 9 + 1
  lock : r' 0x723 = 1
  /-- `$785` has gone on counting, or he has been pushed in this frame. -/
  side : r' 0x785 = Room.lower (r 0x785) ∨ r' 0x785 = 16
  /-- `$755` is his distance on the pole; or he was not drawn, and it is that of the frame before, in front of which it was up to date. -/
  seen : r' 0x755 = r' 0x86 - r' 0x71C ∨ r' 0x755 = r 0x755 ∧ r 0x755 = r 0x86 - r 0x71C ∧ r' 9 &&& 1 = 1 ∧ r' 0x79E ≠ 0
  edge : (hc r).L.toNat ≤ (hc r').L.toNat ∧ (hc r').L.toNat ≤ (hc r).L.toNat + 3
  front : ∃ a, SeeCore r a ∧ Hale a ∧ (∀ i ∈ frameCells, r' i = a i) ∧ -1 ≤ Wide.dist a ∧ Wide.dist a ≤ 240 ∧ Wide.dist r ≤ Wide.dist a + 4 ∧ Wide.dist a ≤ Wide.dist r + 4 ∧
    ((hc r').L.toNat = (hc r).L.toNat ∨ 75 ≤ Wide.dist a)

theorem gripped_whole {p : Nat} {r r' : Ram} (hp : p ≤ 65000) (W : Wide.Whole p r) (h : Gripped r r') (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) : Grasped r r' := by
  obtain ⟨a, q, _, o⟩ := h.front
  have l := W.low; have u := W.high
  have w3 : (hc r).L < 0xFF03 := UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)
  obtain ⟨H, c, d, R, ⟨a1, a2, a3⟩, _, ht, _, _, eL, k⟩ := Wide.frame_whole q W.hale z0 e8 (UInt16.lt_iff_toNat_lt.2 (by show _ < 65280; omega)) (by omega) (W.seen.read W.hale.firm.shown w3 (by omega))
  have R3 := R.shown; have R4 := R.near; have R5 := R.edge; have R6 := R.moves
  rw [a1] at R4; rw [a2] at R5 R6
  have eL := congrArg UInt16.toNat eL
  have L' : (hc r').L = (hc a).L := by simp only [hc, HC.L, o 0x71A (by decide), o 0x71C (by decide)]
  refine ⟨h.engine, h.count, h.lock, ?_, ?_, by rw [L']; omega, a, q, H, o, ?_, ?_, ?_, ?_, ?_⟩
  · rw [o _ (by decide)]
    rcases k with ⟨k, _⟩ | ⟨k, _⟩
    · exact .inl (k.trans ht)
    · exact .inr k
  · refine h.seen.imp id fun ⟨k1, odd, k3⟩ => ⟨k1, W.seen.2.resolve_right fun k => ?_, odd, k3⟩
    have k := k.1
    rw [h.count] at odd
    revert odd k; generalize r 9 = v; intro odd k; bv_decide
  all_goals first
    | (rw [L']; rcases k with k | ⟨_, _, k | k⟩ <;> omega)
    | (rcases k with k | ⟨_, _, k | k⟩ <;> omega)

/-- **He moves on**: paused, or a frame like any other. His distance from the screen's edge grows by 4 pixels at most, and not at all in a paused frame. -/
inductive Goes (p : Nat) (r r' : Ram) : Prop
  | still (h : SightStill r r') (whole : Wide.Whole p r') (gap : Wide.gap r' = Wide.gap r) (edge : (hc r').L = (hc r).L)
  /-- `gap` is 65535 where he is one pixel to the left of the screen, hence the premise; `near` holds without it. -/
  | move (h : SightMove r r') (whole : placeR r' < p * 256 → Wide.Whole p r') (near : Wide.dist r ≤ Wide.dist r' + 4 ∧ Wide.dist r' ≤ Wide.dist r + 4)
      (gap : 0 ≤ Wide.dist r' → Wide.gap r' ≤ Wide.gap r + 4) (edge : (hc r).L.toNat ≤ (hc r').L.toNat)

/-- With `p` = 3162 the premise of `Goes.move.gap` holds from pixel 3086 on. -/
theorem Goes.wider {p : Nat} {r r' : Ram} (h : Goes p r r') (far : (p - 76 : Int) * 256 ≤ placeR r') (left : placeR r' < p * 256) : Wide.gap r' ≤ Wide.gap r + 4 := by
  cases h with
  | still _ _ g => omega
  | move h W n g =>
    have w := W left
    have := w.high
    have := Wide.place_px r'
    exact g (by omega)

theorem goes_move {p : Nat} {r r' : Ram} (hp : p ≤ 65000) (W : Wide.Whole p r) (h : SightMove r r') (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) : Goes p r r' := by
  have l := W.low; have u := W.high
  have w3 : (hc r).L < 0xFF03 := UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)
  obtain ⟨H, c, d, R, ⟨a1, a2, a3⟩, _, ht, _, _, eL, k⟩ :=
    Wide.frame_whole h.toSeeCore W.hale z0 e8 (UInt16.lt_iff_toNat_lt.2 (by show _ < 65280; omega)) (by omega) (W.seen.read W.hale.firm.shown w3 (by omega))
  have R3 := R.shown; have R4 := R.near; have R5 := R.edge
  rw [a1] at R4; rw [a2] at R5
  have eL := congrArg UInt16.toNat eL
  have n : Wide.dist r ≤ Wide.dist r' + 4 ∧ Wide.dist r' ≤ Wide.dist r + 4 := by rcases k with k | ⟨_, _, k | k⟩ <;> omega
  refine .move h (fun left => (Wide.whole_step hp W h z0 e8 left).1) n (fun g => ?_) (by omega)
  have g' := (Wide.dist_shown H.firm.shown (UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)) (by omega)).2.2.1 g
  obtain ⟨_, _, c3, c4⟩ := Wide.dist_shown W.hale.firm.shown w3 (by omega)
  rcases Int.lt_or_le (Wide.dist r) 0 with s | s
  · have : Wide.gap r = 65535 := by unfold Wide.gap; rw [c4 s]; rfl
    omega
  · have := c3 s; omega

/-- **From pixel 3152.5 on**: whoever is `Whole` and in normal control stays `Whole`, or takes hold of the pole. -/
theorem parts_whole (K : Parts last cells st (0xAEF6, ends) sightWait head (withMore [0x755] (lockEnds (foes [0x70B] []))) tail) {p : Nat} (hp : p ≤ 3200) (E : Entry last.Between c)
    (W : Wide.Whole p c.p.ram) (e8 : c.p.ram 0x0E = 8) (z7 : c.p.ram 0x747 = 0) (z0 : c.p.ram 0x70B = 0) (free : c.p.ram 0x723 = 0) (task : c.p.ram 0x746 = 0)
    (short : placeR c.p.ram < 816640) (low : 2683 ≤ Scroll.screen c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry last.Between c' ∧
      (c'.p.ram 0x0E ≠ 4 ∧ c'.p.ram 0x0E ≠ 5 ∧ Goes p c.p.ram c'.p.ram ∨ Grasped c.p.ram c'.p.ram) := by
  have e := screen_left c.p.ram
  have u := W.high
  obtain ⟨s, x⟩ := parts_frame K E W.hale e8 z7 z0 free task (W.short_of hp (by decide) short) low (by omega)
  refine ⟨s, fun m c' t => ?_⟩
  obtain ⟨m1, E', h⟩ := x m c' t
  refine ⟨m1, E', ?_⟩
  rcases h with ⟨h, h8⟩ | ⟨h, h4, h5⟩ | h
  · exact .inl ⟨by rw [h8]; decide, by rw [h8]; decide, .still h (Wide.whole_still W h) (Wide.drift_gap h.still.drift).1 (Wide.dist_drift h.still.drift).2.1⟩
  · exact .inl ⟨h4, h5, goes_move (by omega) W h z0 e8⟩
  · exact .inr (gripped_whole (by omega) W h z0 e8)

end Smb.Level.Surface.Grip
