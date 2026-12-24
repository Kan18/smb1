import Smb.Level.Surface.CastleRightFrame
import Smb.Level.Surface.CastleRun
import Smb.Level.Play.CastleFrom
import Smb.Level.Surface.UnitStill
import Smb.Level.Surface.LastLeg
import Smb.Level.Surface.WideGraph

/-!
# From a low grab to the castle's door: 125 moves of `$77F`, or 101 from the pole's right side

`LowGrab` is what is asked behind the frame of a low grab (`$CE` = `$A2` or more at the grab), and `to_door` is `ToDoor` for it. `low_door` is the same with the nodes of
`WideGraph` in the place of `Aside`: neither is needed, he gets there (`low_leg`).

`Paced W`: what the proof needs of an abstract walk `W i` that is `i` frames in. `Castle` is one (`castle_paced`), with `castle_left` and `right_still`; `CastleBy` is another
(`slow_paced`), with `castle_slow`, for `$45` = 1 and `$700` below `$1C`.

`Within W i`: `i` moves behind the grab he is on the pole (`Grip`) or walks (`Walking`), and `W` is `i` frames in. So he is short of pixel 3267 for `T` frames, `$746` cannot leave 0, and the digits stand still (`Unit.Area.walks`).

`LowRight`: the grab from the right. He faces left already, so the first 24 moves are not there, and the abstract walk starts 24 frames in (`right_paced`). `right_leg` is 100
moves for all of them; `LowRightLate` are the kinds for which it is 101 (`right_late_leg`), the same as those of `LowGrab`.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room
open Smb.Bound.Sweep (Aligned)
open Map (Known)
open Smb.Exec.Launch Stride
open Smb.Bound.SpeedLink (HC hc)
open Smb.Bound.Opening33 (X readX)

/-- **Behind the frame of a low grab.** `mds`: what `$45` may be; `p`: the last place, in 1/256 pixel. -/
structure Low (mds : List UInt8) (p : Nat) (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  up : c.p.ram 0x759 = 0
  untouched : Untouched c.p.ram
  /-- `$0E` = 5, and `$70B`, `$746`, `$747` are 0. -/
  auto : Known autos c.p.ram
  /-- The blocks at rest, the map from the pole to the castle, and the loader's count. -/
  world : World c.p.ram
  grip : Grip c.p.ram
  low : 0xA0 ≤ c.p.ram 0xCE
  place : c.p.ram 0x86 = 0x59
  wait : c.p.ram 0x789 = 0x18
  run : c.p.ram 0x783 ≤ 0x18
  dir : c.p.ram 0x45 ∈ mds
  gain : pace c.p.ram ≤ p
  /-- `$700`, `$703`, `$45` and the screen's edges. -/
  swift : Swift c.p.ram

/-- The three kinds of low grab for which 125 frames are too few: `$45` = 2 with any fraction of his pixel 3161, any `$45` with a fraction below 48/256, or `$45` = 1 with a
fraction below 176/256 and `$700` below `$1C`. -/
def LowGrab (c : Plan.Core) : Prop :=
  Low [2] (3162 * 256 - 1) c ∨ Low [0, 1, 2] (3161 * 256 + 47) c ∨ (Low [1] (3161 * 256 + 0xAF) c ∧ c.p.ram 0x700 < 0x1C)

/-- **Behind the frame of a low grab on the pole's right side.** `mds` and `p` as in `Low`; `p` is 14 pixels to the left of the last place, so that it is the same number as there. -/
structure FromRight (mds : List UInt8) (p : Nat) (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  up : c.p.ram 0x759 = 0
  untouched : Untouched c.p.ram
  auto : Known autos c.p.ram
  world : World c.p.ram
  /-- At `$86` = `$67`, facing left, with `$CE` in `$A0`-`$A4`. -/
  grip : RightGrip c.p.ram
  wait : c.p.ram 0x789 = 0x18
  run : c.p.ram 0x783 ≤ 0x18
  dir : c.p.ram 0x45 ∈ mds
  gain : pace c.p.ram ≤ p + 14 * 256
  swift : Swift c.p.ram

/-- A low grab on the right side, with any `$45` and any fraction of his pixel 3175. -/
def LowRight (c : Plan.Core) : Prop := FromRight [0, 1, 2] (3162 * 256 - 1) c
/-- The kinds for which 101 frames are too few, as in `LowGrab`. -/
def LowRightLate (c : Plan.Core) : Prop :=
  FromRight [2] (3162 * 256 - 1) c ∨ FromRight [0, 1, 2] (3161 * 256 + 47) c ∨ (FromRight [1] (3161 * 256 + 0xAF) c ∧ c.p.ram 0x700 < 0x1C)

variable {mds : List UInt8} {goal p i : Nat} {r e : Ram} {W : Nat → Stroller → Prop} {T : Nat}

/-! ## What is needed of the abstract walk -/

/-- `T`: for how many frames. -/
structure Paced (T : Nat) (W : Nat → Stroller → Prop) : Prop where
  move : ∀ {i c c'}, i < T → W i c → Stroll false 3 c c' → W (i + 1) c'
  /-- A movement of the check. -/
  walks : ∀ {i c c'}, i < T → W i c → c.st ≠ 3 → c'.st ≠ 3 → c'.run = 0 → ∀ {d}, ((cut (ofX c'.x), c'.sure), d) ∈ castleSucc false (cut (ofX c.x), c.sure) →
    c'.p ≤ c.p + d → W (i + 1) c'
  near : ∀ {i c}, i ≤ T → W i c → c.p < 3267 * 256
  run : ∀ {i c}, W i c → c.st ≠ 3 → c.run = 0

theorem castle_paced (v : castleOk false 3 mds goal 77 = true) (far : p + 18 * 256 + goal < 3267 * 256) : Paced 125 (Castle false 3 mds 77 p) where
  move hi h s := h.move v hi s
  walks hi h a b c _ m hp := castle_walks v hi h a b c m hp
  near hi h := by have := h.near v hi; omega
  run h n := h.elim (fun x => absurd x.1 n) fun x => x.2.1

theorem slow_paced : Paced 125 (CastleBy false 3 Slow slowStarts 77 (3161 * 256 + 0xAF)) where
  move hi h s := h.move castle_slow slow_starts hi s
  walks hi h a b c _ m hp := h.walks castle_slow hi a b c m hp
  near hi h := by have := h.near castle_slow hi; omega
  run h n := h.elim (fun x => absurd x.1 n) fun x => x.2.1

/-- He faces left at the start, `K` movements before the end. -/
theorem right_paced {S : X → Prop} {xs : List LX} {K : Nat} (v : castleOkFrom false 3 xs goal K = true) (st : CastleStarts S xs) (far : p + 18 * 256 + goal < 3267 * 256) :
    Paced (24 + K) fun i => CastleBy false 3 S xs K p (i + 24) where
  move {i _ _} hi h s := by have := h.move v st (by omega) s; rwa [Nat.add_right_comm] at this
  walks {i _ _} hi h a b c _ m hp := by have := h.walks v (by omega) a b c m hp; rwa [Nat.add_right_comm] at this
  near hi h := by have := h.near v (by omega); omega
  run h n := h.elim (fun x => absurd x.1 n) fun x => x.2.1

/-- `Walking.room` for such a walk. -/
theorem Walking.within {s : Pacer} {xs : List UInt8} (w : Walking s xs r) (v : Paced T W) (hi : i < T) {n : Nat} (sure : n ≠ 0 → s.st = 0) (h : W i (stroller n r)) :
    s.moved.px < 0xC3 := by
  obtain ⟨m, hm, e, f⟩ := w.edge
  have wf := walk_fact w.state
  have p := pace_at w.cells (by omega) wf.2.2.2.2.2.2.2.2.2.1 hm e f
  have near : pace r + 16 * s.moved.v.toNat < 3267 * 256 :=
    v.near (c := ⟨0, s.moved.x, 0, 0, pace r + 16 * s.moved.v.toNat, n - 1⟩) hi (v.walks hi h (st_not3 w.state w.cells) (show (0 : UInt8) ≠ 3 by decide) rfl
      (pacer_succ w.state w.cells sure) (by rw [gain_speed (speed_low w.state)]; exact Nat.le_refl _))
  have mp := moved_pos s
  unfold Pacer.pos at mp p
  omega

/-- `Walking.castle` for such a walk. -/
theorem Walking.on {s t : Pacer} {xs : List UInt8} (w : Walking s xs r) (v : Paced T W) (hi : i < T) {n : Nat} (sure : n ≠ 0 → s.st = 0) (h : W i (stroller n r))
    (ht : t ∈ s.next) (px : t.px < 0xC3) (k : Known (t.cells [t.xa]) e) (stop : e 0x783 = 0) {m : Nat} (hm : m ∈ edges) (ed : Known (edgeCells m) e)
    (far : m + 0x22 ≤ 0xC00 + t.px) : W (i + 1) (stroller (n - 1) e) := by
  obtain ⟨m0, hm0, e0, f0⟩ := w.edge
  have wf := walk_fact w.state
  obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := next_x ht
  have p := pace_at w.cells (by omega) wf.2.2.2.2.2.2.2.2.2.1 hm0 e0 f0
  have p' := pace_at k (by omega) (by rw [x3]; exact Nat.mod_lt _ (by decide)) hm ed far
  have mp := moved_pos s
  have tp : t.pos = s.moved.pos := by unfold Pacer.pos; rw [x2, x3]
  obtain ⟨c1, c2⟩ := cut_read k (by rw [x5]; exact (rs_of w.state).2)
  have c1 : e 0x700 = t.xa := by simpa using c1
  have cx : cut (ofX (readX e)) = cut (ofX s.moved.x) := by rw [c2, c1, ← x1]; rfl
  refine v.walks hi h (st_not3 w.state w.cells) ?_ stop (d := gainL false s.moved.v) ?_ ?_
  · show e 0x1D ≠ 3
    rw [st_at k]; rcases x4 with z | ⟨z, _⟩ <;> rw [z] <;> decide
  · show ((cut (ofX (readX e)), n - 1), _) ∈ _
    rw [cx]; exact pacer_succ w.state w.cells sure
  · show pace e ≤ pace r + _
    rw [gain_speed (speed_low w.state), p, p', tp, mp]; omega

/-! ## The way -/

/-- Where he is, `i` moves in. -/
inductive Place (W : Nat → Stroller → Prop) (i : Nat) (r : Ram) : Prop
  | pole : Grip r → 0xA0 ≤ r 0xCE → Swift r → W i (stroller 0 r) → Place W i r
  /-- Behind the frame of a low grab on the right side. -/
  | right : RightGrip r → r 0x789 = 0x18 → Swift r → W i (stroller 0 r) → Place W i r
  | walk {s : Pacer} {xs : List UInt8} {n : Nat} : Walking s xs r → Early n r → W i (stroller n r) → Place W i r

/-- `i` moves behind the grab. -/
structure Within (W : Nat → Stroller → Prop) (i : Nat) (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  up : c.p.ram 0x759 = 0
  untouched : Untouched c.p.ram
  auto : Known autos c.p.ram
  world : World c.p.ram
  place : Place W i c.p.ram

section
attribute [local irreducible] last poleMap way loaderCells walkList startList falls beside

theorem Low.start {c : Plan.Core} (h : Low mds p c) (w : W 0 (stroller 0 c.p.ram)) : Within W 0 c :=
  ⟨h.entry, h.aligned, h.up, h.untouched, h.auto, h.world, .pole h.grip h.low h.swift w⟩

/-- He hangs on the pole and faces right. -/
theorem Low.hangs {c : Plan.Core} (h : Low mds p c) : ∀ w, w = stroller 0 c.p.ram → w.st = 3 ∧ w.x.v = 0 ∧ w.x.f = 0 ∧ w.x.md ∈ mds ∧ w.side ≠ 0 ∧
    w.x.face = 1 ∧ w.run ≤ w.side ∧ 24 ≤ w.side.toNat + 0 ∧ w.p ≤ p := by
  rintro _ rfl
  obtain ⟨_, sc, _, z, _, q, hq, k⟩ := h.grip
  have one {a : UInt16} {v : UInt8} (h : (a, VS.set [v]) ∈ gripCells sc z q.1 q.2.1 [q.2.2]) : c.p.ram a = v := by simpa [VS.mem] using k _ h
  have x : q.1 = 0x59 := (one (a := 0x86) (by simp [gripCells])).symm.trans h.place
  have f := ((grips_onward q hq).2.1 x).1
  have side : (stroller 0 c.p.ram).side = 0x18 := h.wait
  refine ⟨one (a := 0x1D) (by simp [gripCells]), one (a := 0x57) (by simp [gripCells]), one (a := 0x705) (by simp [gripCells]), h.dir, by rw [side]; decide,
    ?_, by rw [side]; exact h.run, by rw [side]; decide, h.gain⟩
  exact (one (a := 0x33) (by simp [gripCells])).trans f

theorem Low.castle {c : Plan.Core} (h : Low mds p c) : Within (Castle false 3 mds 77 p) 0 c := by
  obtain ⟨a, b, d, e, f, g⟩ := h.hangs _ rfl
  exact h.start (.inl ⟨a, b, d, e, f, .inl g⟩)
theorem Low.slow {c : Plan.Core} (h : Low [1] p c) (s : c.p.ram 0x700 < 0x1C) : Within (CastleBy false 3 Slow slowStarts 77 p) 0 c := by
  obtain ⟨a, b, d, e, f, g⟩ := h.hangs _ rfl
  exact h.start (.inl ⟨a, b, d, ⟨List.mem_singleton.1 e, s⟩, f, .inl g⟩)

/-- He hangs on the pole and faces left. -/
theorem FromRight.start {S : X → Prop} {xs : List LX} {K : Nat} {c : Plan.Core} (h : FromRight mds p c) (s : S (readX c.p.ram)) :
    Within (fun i => CastleBy false 3 S xs K p (i + 24)) 0 c := by
  refine ⟨h.entry, h.aligned, h.up, h.untouched, h.auto, h.world, .right h.grip h.wait h.swift (.inl ?_)⟩
  obtain ⟨sc, _, z, _, k⟩ := h.grip.cells
  have one {a : UInt16} {v : UInt8} (h : (a, VS.set [v]) ∈ gripCells sc z 0x67 2 [c.p.ram 0xCE]) : c.p.ram a = v := by simpa [VS.mem] using k _ h
  have side : (stroller 0 c.p.ram).side = 0x18 := h.wait
  exact ⟨one (a := 0x1D) (by simp [gripCells]), one (a := 0x57) (by simp [gripCells]), one (a := 0x705) (by simp [gripCells]), s, by rw [side]; decide,
    .inr ⟨one (a := 0x33) (by simp [gripCells]), by rw [side]; exact h.run, by rw [side]; decide, h.gain⟩⟩

/-- `stroller_same` without the lock. -/
theorem stroller_his {sure : Nat} (h : ∀ a ∈ hisAt, e a = r a) : stroller sure e = stroller sure r := by
  have k (i : UInt16) (hi : i ∈ hisAt) : e i = r i := h i hi
  have hL : (hc e).L = (hc r).L := by simp only [hc, HC.L, k 0x71A (by decide), k 0x71C (by decide)]
  have hD : (hc e).D = (hc r).D := by unfold HC.D; rw [hL]; simp only [hc, HC.P, k 0x6D (by decide), k 0x86 (by decide)]
  have hs : (hc e).sub = (hc r).sub := k 0x400 (by decide)
  have hp : pace e = pace r := by unfold pace q32; rw [hL, hD, hs]
  simp only [stroller, readX, hp, k 0x1D (by decide), k 0x33 (by decide), k 0x45 (by decide), k 0x57 (by decide), k 0x700 (by decide), k 0x703 (by decide),
    k 0x705 (by decide), k 0x789 (by decide), k 0x783 (by decide)]

/-- What a frame does to his place: nothing and `$77F` stays, or it is one frame more and `$77F` moves. -/
def Onward (W : Nat → Stroller → Prop) (i : Nat) (r e : Ram) : Prop :=
  (e 0x77F = r 0x77F ∧ Place W i e) ∨ (e 0x77F = phaseTick (r 0x77F) ∧ Place W (i + 1) e)

/-- `$CE` is nothing to the abstract walk. -/
theorem stroller_settle {sure : Nat} : stroller sure (settle r) = stroller sure r := rfl
theorem Swift.settle (h : Swift r) : Swift (settle r) := by
  obtain ⟨n, hn, x, far⟩ := h.edge
  refine ⟨h.anim, h.set, h.dir, n, hn, fun d hd => ?_, far⟩
  have m : d.1 ≠ 0xCE := by
    simp only [edgeCells, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  rw [settle_other m]; exact x d hd

theorem perched_on (v : Paced T W) (hi : i < T) (g : Grip r) (low : 0xA0 ≤ r 0xCE) (sw : Swift r) (w : W i (stroller 0 r))
    (m : last.Mem e) (auto : Known autos e) (wd : World e) (k : Perched r e) : Onward W i r e := by
  cases k with
  | paused h k =>
    refine .inl ⟨h, .pole ?_ (by rw [k 0xCE (by decide)]; exact low) (sw.keep (.inl k)) (by rw [stroller_same k]; exact w)⟩
    exact g.move (fun i hi _ _ => k i hi) (by rw [k _ (by decide)]; exact g.1) wd.map
  | moved h k f =>
    refine .inr ⟨h, ?_⟩
    rcases k.stroll (push := false) (ground := 3) (sure := 0) g wd.map with ⟨s, g'⟩ | ⟨s, d⟩
    · exact .pole g' (k.low low).1 (sw.keep k) (v.move hi w s)
    · have w' := v.move hi w s
      obtain ⟨z, hz, q⟩ := k.lands g low d.spot.2
      have st : e 0x1D = 0 := one_of q (by simp [gripPost])
      have run : e 0x783 = 0 := by
        exact v.run w' (show e 0x1D ≠ 3 by rw [st]; decide)
      obtain ⟨s, xs, wk, ea⟩ := drops m auto (sw.keep k) hz q (f d.spot.2) run
      exact .walk wk ea w'

theorem righted_on (v : Paced T W) (hi : i < T) (g : RightGrip r) (fresh : r 0x789 = 0x18) (sw : Swift r) (w : W i (stroller 0 r)) (m : last.Mem e) (auto : Known autos e)
    (wd : World e) (k : (e 0x77F = r 0x77F ∧ ∀ a ∈ gripCellsAt, e a = r a) ∨ (e 0x77F = phaseTick (r 0x77F) ∧ Gripped (settle r) e ∧ e 0x86 = 0x67)) : Onward W i r e := by
  rcases k with ⟨h, k⟩ | ⟨h, k, x⟩
  · refine .inl ⟨h, .right ⟨?_, (k _ (by decide)).trans g.place, by rw [k _ (by decide)]; exact g.height, by rw [k _ (by decide)]; exact g.wait⟩ ((k _ (by decide)).trans fresh)
      (sw.keep (.inl k)) (by rw [stroller_same k]; exact w)⟩
    refine g.grip.move (fun i hi _ _ => ?_) (by rw [settle_other (by decide), k _ (by decide), fresh]; decide) fun d hd => ?_
    · by_cases c : i = 0xCE
      · subst c; rw [settle_same, settle_same]
      · rw [settle_other c, settle_other c]; exact k i hi
    · rw [settle_other (pole_height d hd)]; exact wd.map d hd
  · exact perched_on (r := settle r) v hi g.grip (by rw [settle_same]; decide) sw.settle w m auto wd (.moved h k fun p6 => by rw [x] at p6; exact absurd p6 (by decide))

theorem strode_on (v : Paced T W) (hi : i < T) {s : Pacer} {xs : List UInt8} {n : Nat} (wk : Walking s xs r) (ea : Early n r)
    (w : W i (stroller n r)) (k : Strode s xs r e) : Onward W i r e := by
  have er := wk.early ea
  cases k with
  | paused h k wk' =>
    refine .inl ⟨h, .walk wk' ?_ (by rw [stroller_his k]; exact w)⟩
    unfold Early at ea ⊢
    rw [k 0x86 (by decide), k 0x400 (by decide), k 0x57 (by decide)]; exact ea
  | @moved t h ht px wk' =>
    obtain ⟨m, hm, x, far⟩ := wk'.edge
    exact .inr ⟨h, .walk wk' (er.2 t ht px e wk'.cells) (wk.on v hi er.1 w ht px wk'.cells (one_of wk'.body (by simp [bodyCells])) hm x far)⟩

/-- **One frame on the way to the door.** -/
theorem Within.frame (v : Paced T W) (hi : i < T) {c : Plan.Core} (h : Within W i c) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry last.Between c' ∧ World c'.p.ram ∧ Known autos c'.p.ram ∧ c'.p.ram 0x759 = 0 ∧
      Onward W i c.p.ram c'.p.ram := by
  have en := Area.ending_entry last_fits h.entry h.untouched.timer.toTimed
  have coins : Known slotCells c.p.ram := fun d hd => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    exact slotBound_mem.2 ((clock_mem (passing_mem.1 en.ram.mem)).slots a ha)
  cases h.place with
  | pole g low sw w =>
    have x := pole_frame h.entry coins h.auto h.world g low
    refine ⟨x.1, fun n c' t => ?_⟩
    obtain ⟨n1, e⟩ := x.2 n c' t
    obtain ⟨b, wd, au, up, k⟩ := e.ram
    exact ⟨n1, { e with ram := b }, wd, au, up.trans h.up, perched_on v hi g low sw w b.mem au wd k⟩
  | right g fresh sw w =>
    have x := right_frame h.entry coins h.auto h.world g fresh
    refine ⟨x.1, fun n c' t => ?_⟩
    obtain ⟨n1, e⟩ := x.2 n c' t
    obtain ⟨b, wd, au, up, k⟩ := e.ram
    exact ⟨n1, { e with ram := b }, wd, au, up.trans h.up, righted_on v hi g fresh sw w b.mem au wd k⟩
  | walk wk ea w =>
    have x := stride_frame h.entry coins h.auto h.world wk (wk.within v hi (wk.early ea).1 w)
    refine ⟨x.1, fun n c' t => ?_⟩
    obtain ⟨n1, e⟩ := x.2 n c' t
    obtain ⟨b, wd, au, up, k⟩ := e.ram
    exact ⟨n1, { e with ram := b }, wd, au, up.trans h.up, strode_on v hi wk ea w k⟩

theorem auto_of {a : UInt16} {v : UInt8} (h : Known autos r) (m : (a, VS.set [v]) ∈ autos) : r a = v := one_of h m

/-- The same with the clock and the digits. -/
theorem Within.next (v : Paced T W) (hi : i < T) {c : Plan.Core} (h : Within W i c)
    {N E q : Nat} (ph : Phased (N + i) E q c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ count c'.p.ram = count c.p.ram ∧
      ((Within W i c' ∧ Phased (N + i) E (q + 1) c'.p.ram) ∨ (Within W (i + 1) c' ∧ Phased (N + (i + 1)) E (q + 1) c'.p.ram)) := by
  have x := h.frame v hi
  have y := Unit.Area.walks last_fits h.entry h.untouched (auto_of h.auto (by simp)) (auto_of h.auto (by simp)) ph.small
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e, wd, au, up, on⟩ := x.2 n c' t
  obtain ⟨_, ⟨st, _⟩ | o⟩ := y.2 n c' t
  rotate_left
  · exact (o.ram.task_ne e.ram.mem.base.2.1).elim
  have al : Aligned c' := e.aligned x.1 t (by simpa [VS.mem] using VS.sub_sound last_flags (e.ram.mem.glob 0x1FD))
  have un := st.untouched (auto_of au (by simp))
  refine ⟨n1, Unit.count_of st.digits, ?_⟩
  rcases on with ⟨s, pl⟩ | ⟨s, pl⟩
  · obtain ⟨m, h1, h2, h3⟩ := ph
    exact .inl ⟨⟨e, al, up, un, au, wd, pl⟩, m, h1, by omega, s.trans h3⟩
  · refine .inr ⟨⟨e, al, up, un, au, wd, pl⟩, ?_⟩
    have := ph.moved (r' := c'.p.ram) (by rw [s, phaseTick_eq ph.small]) 0
    exact this.mono (by omega) (by omega)

/-- **From a low grab to the door**, with any abstract walk that starts there. -/
theorem low_leg (v : Paced T W) (some : 0 < T) {P : Plan.Core → Prop} (start : ∀ c, P c → Within W 0 c) (N E k : Nat) :
    Leg oneOne 1910 (fun q c => P c ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
      fun q c => Unit.Door c ∧ k ≤ count c.p.ram ∧ Phased (N + T) E q c.p.ram := by
  refine Leg.of_inv (fun q c => ∃ i, i < T ∧ Within W i c ∧ k ≤ count c.p.ram ∧ Phased (N + i) E q c.p.ram)
    (fun q c h => ⟨0, some, start c h.1, h.2.1, h.2.2⟩) (fun q c _ ⟨i, hi, h, _, ph⟩ => (h.next v hi ph).1) ?_
  rintro q c n c' _ ⟨i, hi, h, hk, ph⟩ t _
  obtain ⟨rfl, ct, ⟨h', ph'⟩ | ⟨h', ph'⟩⟩ := (h.next v hi ph).2 n c' t
  · exact .inl ⟨i, hi, h', by rw [ct]; exact hk, ph'⟩
  · by_cases l : i + 1 < T
    · exact .inl ⟨i + 1, l, h', by rw [ct]; exact hk, ph'⟩
    · have e : i + 1 = T := by omega
      rw [e] at ph'
      exact .inr ⟨⟨h'.entry, h'.aligned, h'.up, auto_of h'.auto (by simp), auto_of h'.auto (by simp), h'.untouched⟩, by rw [ct]; exact hk, ph'⟩

theorem grab_leg (N E k : Nat) : Leg oneOne 1910 (fun q c => LowGrab c ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => Unit.Door c ∧ k ≤ count c.p.ram ∧ Phased (N + 125) E q c.p.ram := by
  rintro q₀ c₀ ⟨h | h | h, h2⟩
  · exact low_leg (castle_paced castle_left (by decide)) (by decide) (fun _ h => Low.castle h) N E k q₀ c₀ ⟨h, h2⟩
  · exact low_leg (castle_paced right_still (by decide)) (by decide) (fun _ h => Low.castle h) N E k q₀ c₀ ⟨h, h2⟩
  · exact low_leg slow_paced (by decide) (P := fun c => Low [1] (3161 * 256 + 0xAF) c ∧ c.p.ram 0x700 < 0x1C) (fun _ h => h.1.slow h.2) N E k q₀ c₀ ⟨h, h2⟩

/-- **`ToDoor` for low grabs.** -/
theorem to_door (b : Nat) : Unit.ToDoor b fun _ c => LowGrab c := fun N E k => (grab_leg N E k).mono (fun _ _ h => h) fun _ _ _ h => .inl h

/-- The hypothesis `D` of `Wide.bound_1943_of_strides` at the wait 0. -/
theorem low_door {X : Cls} (N E k : Nat) : Leg oneOne 1910 (fun q c => LowGrab c ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => Unit.Door c ∧ k ≤ count c.p.ram ∧ Phased (N + 125 + 0) E q c.p.ram ∨ Wide.Rest X q c := (grab_leg N E k).mono (fun _ _ h => h) fun _ _ _ h => .inl h

/-- **From a low grab on the right side to the door: 100 moves of `$77F`.** -/
theorem right_leg (N E k : Nat) : Leg oneOne 1910 (fun q c => LowRight c ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => Unit.Door c ∧ k ≤ count c.p.ram ∧ Phased (N + 100) E q c.p.ram :=
  low_leg (right_paced from_ground (heads_starts _) (by decide)) (by decide) (fun _ h => h.start h.dir) N E k

/-- **101 for the kinds of `LowRightLate`.** -/
theorem right_late_leg (N E k : Nat) : Leg oneOne 1910 (fun q c => LowRightLate c ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => Unit.Door c ∧ k ≤ count c.p.ram ∧ Phased (N + 101) E q c.p.ram := by
  rintro q₀ c₀ ⟨h | h | h, h2⟩
  · exact low_leg (right_paced from_left (heads_starts _) (by decide)) (by decide) (fun _ h => FromRight.start h h.dir) N E k q₀ c₀ ⟨h, h2⟩
  · exact low_leg (right_paced from_still (heads_starts _) (by decide)) (by decide) (fun _ h => FromRight.start h h.dir) N E k q₀ c₀ ⟨h, h2⟩
  · exact low_leg (right_paced (p := 3161 * 256 + 0xAF) castle_slow slow_starts (by decide)) (by decide)
      (P := fun c => FromRight [1] (3161 * 256 + 0xAF) c ∧ c.p.ram 0x700 < 0x1C) (fun _ h => h.1.start ⟨List.mem_singleton.1 h.1.dir, h.2⟩) N E k q₀ c₀ ⟨h, h2⟩

/-- The same beside the nodes of `WideGraph`. -/
theorem right_door {X : Cls} (N E k : Nat) : Leg oneOne 1910 (fun q c => LowRight c ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => Unit.Door c ∧ k ≤ count c.p.ram ∧ Phased (N + 100) E q c.p.ram ∨ Wide.Rest X q c := (right_leg N E k).mono (fun _ _ h => h) fun _ _ _ h => .inl h
theorem right_late_door {X : Cls} (N E k : Nat) : Leg oneOne 1910 (fun q c => LowRightLate c ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => Unit.Door c ∧ k ≤ count c.p.ram ∧ Phased (N + 101) E q c.p.ram ∨ Wide.Rest X q c := (right_late_leg N E k).mono (fun _ _ h => h) fun _ _ _ h => .inl h
end

#print axioms right_late_leg
#print axioms right_door
#print axioms to_door
#print axioms low_door
end Smb.Level.Surface.Home
