import Smb.Level.Surface.StrollPoleLeg
import Smb.Level.Surface.StrollNear
import Smb.Level.Play.CastleFrom
import Smb.Exec.CastleFoot

/-!
# From the foot of the pole to the door, counted

From `PoleFoot`, at rest at pixel `$C6B`, he is `Clear` and in front of pixel 3267 at every tick for 65 moves of `$77F` (`foot_leg`), and for 76 from the block
(`foot_leg_ground`). The counts are over every way through his speed cells (`Counted`); in the air he turns round faster, so the first three movements matter. From some speed cells and fractions of
his pixel it is one move more (`counted_left`, `counted_slow`, `counted_still`).
With the 25 moves of `slid_leg` that is more than `Descent` asks for (`descent_of_far`), if the tiles of `farSky` are known where the slide ends.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Smb.Bound.Sweep (Aligned)
open Smb.Exec.Launch
open Map (Known)
open Smb.Bound.SpeedLink (HC hc)
open Smb.Bound.Opening33 (X readX stepX stopped)

variable {r e s : Ram} {v y : UInt8} {k K p i : Nat} {xs : List LX}

/-! ## The count -/

abbrev dirs : List UInt8 := [0, 1, 2, 3]

/-- From the speed cells `xs` and at `p` 1/256 pixels at most: `K` moves in which he stays in front of pixel 3267, if the first `k` are on the ground. In the first `k - 1` he stays on
the block. -/
structure Counted (k K p : Nat) (xs : List LX) : Prop where
  ok : ∃ goal, castleOkFrom false k xs goal K = true ∧ p + goal < 3267 * 256
  early : earlyFrom k xs K k 256 = true
  low : p < 3180 * 256

theorem Counted.gain {k K p n : Nat} {xs : List LX} (v : Counted k K p xs) (hn : n ≤ K) {c : Stroller} (h : BehindFrom false k xs K n p c) : c.p < 3267 * 256 := by
  obtain ⟨g, ok, far⟩ := v.ok
  have := h.gain ok hn
  omega
theorem Counted.step {k K p n : Nat} {xs : List LX} (v : Counted k K p xs) (hn : n < K) {c c' : Stroller} (h : BehindFrom false k xs K n p c) {d : Nat}
    (s : ((cut (ofX c'.x), c'.sure), d) ∈ castleSucc false (cut (ofX c.x), c.sure)) (hp : c'.p ≤ c.p + d) : BehindFrom false k xs K (n + 1) p c' := by
  obtain ⟨g, ok, _⟩ := v.ok
  exact h.step ok hn s hp

/-- The end of pixel 3179, in 1/256 pixels. -/
def footEnd : Nat := 3180 * 256 - 1

/-- `$45` = 2. -/
theorem counted_left : Counted 3 77 footEnd (anyStarts [2]) := ⟨⟨_, from_left, by decide⟩, left_early, by decide⟩
/-- `$45` = 1, `$700` below `$1C`, a fraction below `$B0`. -/
theorem counted_slow : Counted 3 77 (3179 * 256 + 0xAF) slowStarts := ⟨⟨_, castle_slow, by decide⟩, slow_early, by decide⟩
/-- A fraction below `$30`. -/
theorem counted_still : Counted 3 77 (3179 * 256 + 0x2F) footStarts := ⟨⟨_, still_count, by decide⟩, still_early, by decide⟩

/-- He stands on the block. -/
def Planted (r : Ram) : Prop := r 0x1D = 0 ∧ r 0xCE = 0xA0 ∧ r 0x86 < 0x6D

/-- `n` movements behind the pole: his gain is one of layer `n`. -/
abbrev Gone (k K p : Nat) (xs : List LX) (n : Nat) (r : Ram) : Prop := BehindFrom false k xs K n p (stroller (k - n) r)

/-- The step that `Stroll` asks for. -/
theorem Gone.succ (v : Counted k K p xs) {n : Nat} (hn : n < K) (h : Gone k K p xs n r) (on : k - n ≠ 0 → r 0x1D = 0) (n3 : r 0x1D ≠ 3) (run : e 0x783 = 0)
    (s : Stroll false 0 (stroller 0 r) (stroller 0 e)) : Gone k K p xs n e ∧ stroller 0 e = stroller 0 r ∨ Gone k K p xs (n + 1) e := by
  generalize hc' : stroller 0 e = c' at s ⊢
  cases s with
  | paused =>
    refine .inl ⟨?_, rfl⟩
    have a : stroller (k - n) e = stroller (k - n) r := by
      have a : (⟨(stroller 0 e).st, (stroller 0 e).x, (stroller 0 e).side, (stroller 0 e).run, (stroller 0 e).p, k - n⟩ : Stroller) =
        ⟨(stroller 0 r).st, (stroller 0 r).x, (stroller 0 r).side, (stroller 0 r).run, (stroller 0 r).p, k - n⟩ := by rw [hc']
      exact a
    show BehindFrom _ _ _ _ _ _ _; rw [a]; exact h
  | hangs a => exact absurd a n3
  | over a => exact absurd a n3
  | off a => exact absurd a n3
  | walks s1 s2 _ _ t ha hc hy hv hx hp =>
    subst hc'
    have r0 : (stroller 0 e).run = 0 := run
    rw [r0] at hy
    have m := auto_succ (push := false) (x := readX r) (x' := readX e) (k := k - n) on hc ha hy hv hx
    refine .inr (v.step hn h (c' := stroller (k - (n + 1)) e) (by rw [show k - (n + 1) = k - n - 1 by omega]; exact m) hp)

/-- By the count he is in front of the door behind his next movement too. -/
theorem Gone.short (v : Counted k K p xs) {n : Nat} (hn : n < K) (h : Gone k K p xs n r) (on : k - n ≠ 0 → r 0x1D = 0) (amb : Ambling r) (dry : r 0x74E ≠ 0) (inside : 1 ≤ (hc r).D) : Short r := by
  have g : pace r < 3267 * 256 := v.gain (by omega) h
  let y := stepX (readX r) (r 0x1D) 1 (r 0x74E) 0 0 5 1 (r 0x490)
  have m := auto_succ (push := false) (x := readX r) (x' := stopped y y.v) (y := y) (k := k - n) (coll := r 0x490) (area := r 0x74E) on amb.free dry rfl (.inl rfl) rfl
  have b := v.step hn h (c' := ⟨0, stopped y y.v, 0, 0, pace r + gainL false (nextV r), k - n - 1⟩) m (Nat.le_refl _)
  exact ⟨inside, g, v.gain (by omega) b⟩

/-- In the first movements he is still on the block. -/
theorem Gone.on_block (v : Counted k K p xs) {n : Nat} (hn : n < k) (h : Gone k K p xs n r) (amb : Ambling r) : r 0x86 < 0x6D := by
  obtain ⟨g, hg, le⟩ := h
  have g256 : g ≤ 256 := by
    have x := v.early
    simp only [earlyFrom, List.all_eq_true, List.mem_range] at x
    have x := x n hn
    rw [← Array.all_toList, List.all_eq_true] at x
    simpa using x _ hg
  have le : pace r ≤ p + g := le
  have lp := v.low
  have p := page_c _ amb.steer.shown amb.far amb.world (UInt32.lt_iff_toNat_lt.2 (show pace r < 814336 by omega))
  obtain ⟨_, m⟩ := pixel_of (r := r) amb.far (by generalize (hc r).P = u at p ⊢; bv_decide)
  have p := UInt16.lt_iff_toNat_lt.1 p
  rw [show (0xC6D : UInt16).toNat = 0xC6D from rfl] at p
  exact UInt8.lt_iff_toNat_lt.2 (show _ < 0x6D by omega)

/-! ## Where he starts -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- At pixel `$..6B`, with the screen's left edge at `$C49` or further left, he is at `$C6B`. -/
theorem foot_pace (a : HC) (px : a.px = 0x6B) (hi : a.L ≤ 0xC49) (seen : a.D < 0xF0) (far : 0xC6B ≤ a.P) : q32 a = 813824 + a.sub.toUInt32 ∧ 1 ≤ a.D := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [HC.L, HC.P, HC.D, Smb.Bound.SpeedLink.pos16, q32] at *
  bv_decide

/-- At most `i` moves of `$77F` behind the pole. -/
structure FromFoot (k K p : Nat) (xs : List LX) (i : Nat) (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  untouched : Untouched c.p.ram
  up : c.p.ram 0x759 = 0
  free : c.p.ram 0x747 = 0
  clear : Clear c.p.ram
  inside : 1 ≤ (hc c.p.ram).D
  gone : ∃ n, n ≤ i ∧ Gone k K p xs n c.p.ram ∧ (k - n ≠ 0 → Planted c.p.ram)

theorem FromFoot.door {c : Plan.Core} (h : FromFoot k K p xs i c) : Unit.Door c := ⟨h.entry, h.aligned, h.up, h.clear.amb.engine, h.free, h.untouched⟩

theorem onto_seen (f : Foot r) : (hc r).D < 0xF0 := by
  rcases f.shoved.seen with a | ⟨a, _⟩
  · exact a
  · have b := px_P (r := r)
    unfold Push.px at b
    rw [f.spot, a, show (0x6B : UInt8).toNat = 0x6B from rfl, show (0xC6E : UInt16).toNat = 0xC6E from rfl] at b
    omega

/-- What a state at the foot has kept since `s`, and his place: at pixel 3179 with the fraction that he had. -/
theorem PoleFoot.place {w : UInt8} {c : Plan.Core} (h : PoleFoot w s c) (left : (hc s).L ≤ 0xC49) : pace c.p.ram = 3179 * 256 + (s 0x400).toNat ∧ 1 ≤ (hc c.p.ram).D := by
  have kp {a : UInt16} (ha : a ∈ poleKept) : c.p.ram a = s a := h.kept a ha
  have f := h.state
  have L : (hc c.p.ram).L ≤ 0xC49 := by
    have : (hc c.p.ram).L = (hc s).L := by simp only [hc, HC.L]; rw [kp (a := 0x71A) (by decide), kp (a := 0x71C) (by decide)]
    rw [this]; exact left
  obtain ⟨p, in_⟩ := foot_pace (hc c.p.ram) f.spot L (onto_seen f) f.shoved.amb.far
  refine ⟨?_, in_⟩
  have u := (s 0x400).toNat_lt
  unfold pace
  rw [p, UInt32.toNat_add, show (hc c.p.ram).sub = s 0x400 from kp (by decide), UInt8.toNat_toUInt32]
  show (813824 + _) % 4294967296 = _
  omega

theorem rest_starts {md : UInt8} {mds : List UInt8} (h : md ∈ mds) (xa rs : UInt8) : cut (ofX ⟨0, 0, 2, md, xa, rs⟩) ∈ anyStarts mds := by
  refine List.mem_flatMap.2 ⟨md, h, List.mem_flatMap.2 ⟨xa.toNat, List.mem_range.2 xa.toNat_lt, List.mem_map.2 ⟨if rs = 0 then 0 else 1, by split <;> simp, ?_⟩⟩⟩
  have a : xa.toNat.toUInt8 = xa := UInt8.ofNat_toNat
  simp only [cut, ofX, a]
  split <;> rename_i z <;> simp [z]
theorem slow_rest {xa : UInt8} (h : xa < 0x1C) (rs : UInt8) : cut (ofX ⟨0, 0, 2, 1, xa, rs⟩) ∈ slowStarts := by
  refine List.mem_flatMap.2 ⟨xa.toNat, List.mem_range.2 (UInt8.lt_iff_toNat_lt.1 h), List.mem_map.2 ⟨if rs = 0 then 0 else 1, by split <;> simp, ?_⟩⟩
  have a : xa.toNat.toUInt8 = xa := UInt8.ofNat_toNat
  simp only [cut, ofX, a]
  split <;> rename_i z <;> simp [z]

theorem PoleFoot.speeds {w : UInt8} {c : Plan.Core} (h : PoleFoot w s c) : readX c.p.ram = ⟨0, 0, 2, s 0x45, s 0x700, s 0x703⟩ := by
  have kp {a : UInt16} (ha : a ∈ poleKept) : c.p.ram a = s a := h.kept a ha
  have f := h.state
  unfold readX; rw [f.rest.1, f.rest.2, f.face, kp (a := 0x45) (by decide), kp (a := 0x700) (by decide), kp (a := 0x703) (by decide)]

/-- **The start of a count**, from what the frames on the pole have kept. If the count asks for the ground he has to be on the block. -/
theorem PoleFoot.leaves (v : Counted k K p xs) {w : UInt8} {c : Plan.Core} (h : PoleFoot w s c) (left : (hc s).L ≤ 0xC49) (right : 0xB80 ≤ (hc s).L) (mem : cut (ofX ⟨0, 0, 2, s 0x45, s 0x700, s 0x703⟩) ∈ xs)
    (le : 3179 * 256 + (s 0x400).toNat ≤ p) (on : k ≠ 0 → w = 0xA0) : FromFoot k K p xs 0 c := by
  have kp {a : UInt16} (ha : a ∈ poleKept) : c.p.ram a = s a := h.kept a ha
  have f := h.state
  obtain ⟨pl, in_⟩ := h.place left
  obtain ⟨goal, ok, _⟩ := v.ok
  have L : 0xB80 ≤ (hc c.p.ram).L := by
    have : (hc c.p.ram).L = (hc s).L := by simp only [hc, HC.L]; rw [kp (a := 0x71A) (by decide), kp (a := 0x71C) (by decide)]
    rw [this]; exact right
  have x := h.speeds
  refine ⟨h.entry, h.aligned, h.untouched, h.up, h.free, f.clear L, in_, 0, Nat.le_refl _, ?_, fun n => ?_⟩
  · obtain ⟨g, hg⟩ := (from_parts ok).1 _ mem
    refine ⟨g, ?_, ?_⟩
    · show ((cut (ofX (readX c.p.ram)), k - 0), g) ∈ _
      rw [x]; exact hg
    · show pace c.p.ram ≤ _
      omega
  · have a : c.p.ram 0xCE = 0xA0 := h.level.trans (on n)
    exact ⟨f.stands a, a, by rw [f.spot]; decide⟩

section
attribute [local irreducible] last poleMap way loaderCells highRows slidMap sizes counts locks heights slidStays clearSky farSky

/-- **One frame**: a pause, or one move more. -/
theorem FromFoot.next (v : Counted k K p xs) (hi : i < K) {c : Plan.Core} (h : FromFoot k K p xs i c) {N E q : Nat} (ph : Phased N E q c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ count c'.p.ram = count c.p.ram ∧
      ((FromFoot k K p xs i c' ∧ Phased N E (q + 1) c'.p.ram) ∨ (FromFoot k K p xs (i + 1) c' ∧ Phased (N + 1) E (q + 1) c'.p.ram)) := by
  have en := Area.ending_entry last_fits h.entry h.untouched.timer.toTimed
  have coins : Known slotCells c.p.ram := fun d hd => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    exact slotBound_mem.2 ((clock_mem (passing_mem.1 en.ram.mem)).slots a ha)
  obtain ⟨m, hm, b, on⟩ := h.gone
  have dry := Halt.last_dry _ h.entry.ram.mem
  have x := short_frame h.entry coins h.clear.amb.steer.size h.clear (b.short v (by omega) (fun a => (on a).1) h.clear.amb dry h.inside)
  have w := Unit.Area.walks last_fits h.entry h.untouched h.free h.clear.amb.engine ph.small
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  obtain ⟨_, ⟨st, _⟩ | o⟩ := w.2 n c' t
  rotate_left
  · exact (o.ram.task_ne e.ram.1.mem.base.2.1).elim
  have e' : Entry last.Between c' := { e with ram := e.ram.1 }
  have al : Aligned c' := e'.aligned x.1 t (by simpa [VS.mem] using VS.sub_sound last_flags (e.ram.1.mem.glob 0x1FD))
  have up' : c'.p.ram 0x759 = 0 := e.ram.2.1.trans h.up
  refine ⟨n1, Unit.count_of st.digits, ?_⟩
  cases e.ram.2.2.2 with
  | paused kp ce cl =>
    have kp {a : UInt16} (ha : a ∈ strollTail.held) := kp a ha
    have same : stroller (k - m) c'.p.ram = stroller (k - m) c.p.ram := by
      have pc : pace c'.p.ram = pace c.p.ram := same_pace fun a ha => kp (by revert ha; revert a; decide)
      unfold stroller readX
      rw [pc, kp (a := 0x1D) (by decide), kp (a := 0x57) (by decide), kp (a := 0x705) (by decide), kp (a := 0x33) (by decide), kp (a := 0x45) (by decide),
        kp (a := 0x700) (by decide), kp (a := 0x703) (by decide), kp (a := 0x789) (by decide), kp (a := 0x783) (by decide)]
    have dd := (same_place (e := c'.p.ram) (r := c.p.ram) fun a ha => kp (by revert ha; revert a; decide)).2.2
    obtain ⟨j, h1, h2, h3⟩ := ph
    refine .inl ⟨⟨e', al, st.untouched cl.amb.task, up', (kp (by decide)).trans h.free, cl, by rw [dd]; exact h.inside, m, hm, by show BehindFrom _ _ _ _ _ _ _; rw [same]; exact b, fun a => ?_⟩,
      j, h1, by omega, (kp (by decide)).trans h3⟩
    obtain ⟨o1, o2, o3⟩ := on a
    exact ⟨(kp (by decide)).trans o1, ce.trans o2, by rw [kp (by decide)]; exact o3⟩
  | moved tick s1 cl in_ stands =>
    obtain ⟨z7, p7⟩ := tick.of_zero h.free
    have ph' : Phased (N + 1) E (q + 1) c'.p.ram := (ph.moved (r' := c'.p.ram) (by rw [p7, phaseTick_eq ph.small]) 0).mono (by omega) (by omega)
    have n3 : c.p.ram 0x1D ≠ 3 := by rcases h.clear.state with a | a <;> rw [a] <;> decide
    have stay {j : Nat} (hj : k - j ≠ 0) (g : Gone k K p xs j c'.p.ram) (o : Planted c.p.ram) : Planted c'.p.ram := by
      have px := g.on_block v (by omega) cl.amb
      obtain ⟨a, b⟩ := stands (by rw [o.2.1]; unfold floorAt; rw [ite_eq_left o.2.2]) px
      exact ⟨a, b, px⟩
    refine .inr ⟨⟨e', al, st.untouched cl.amb.task, up', z7, cl, in_, ?_⟩, ph'⟩
    rcases b.succ v (by omega) (fun a => (on a).1) n3 cl.amb.run s1 with ⟨g, _⟩ | g
    · exact ⟨m, by omega, g, fun a => stay a g (on a)⟩
    · exact ⟨m + 1, by omega, g, fun a => stay a g (on (by omega))⟩

/-- **From the foot of the pole to the door**, for a count. He is `Clear` at every tick up to there. -/
theorem counted_leg (v : Counted k K p xs) (some : 0 < K) (N E m : Nat) : Leg oneOne 1910 (fun q c => FromFoot k K p xs 0 c ∧ m ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => (Unit.Door c ∧ Clear c.p.ram) ∧ m ≤ count c.p.ram ∧ Phased (N + K) E q c.p.ram := by
  refine Leg.of_inv (fun q c => ∃ i, i < K ∧ FromFoot k K p xs i c ∧ m ≤ count c.p.ram ∧ Phased (N + i) E q c.p.ram)
    (fun q c h => ⟨0, some, h⟩) (fun q c _ ⟨i, hi, h, _, ph⟩ => (h.next v hi ph).1) ?_
  rintro q c n c' _ ⟨i, hi, h, hk, ph⟩ t _
  obtain ⟨rfl, ct, ⟨h', ph'⟩ | ⟨h', ph'⟩⟩ := (h.next v hi ph).2 n c' t
  · exact .inl ⟨i, hi, h', by rw [ct]; exact hk, ph'⟩
  · by_cases l : i + 1 < K
    · exact .inl ⟨i + 1, l, h', by rw [ct]; exact hk, ph'⟩
    · exact .inr ⟨⟨h'.door, h'.clear⟩, by rw [ct]; exact hk, ph'.mono (by omega) (by omega)⟩

theorem foot_low (u : UInt8) : 3179 * 256 + u.toNat ≤ footEnd := by have := u.toNat_lt; unfold footEnd; omega

/-! ## With the push of the block

With the screen's left edge from `$B7C` to `$B7E` its right edge holds him on the block or just beside it, and there the block pushes him (`Shoved`). The count allows a push whenever
he has no speed. While he has to be on the ground, the count without a push goes along with it: it says that he is still on the block. -/

theorem free_foot : footEnd + castleGoal < 3267 * 256 := by decide

structure CountedPush (k K : Nat) : Prop where
  ok : castleOkFrom true k footStarts castleGoal K = true
  plain : castleOkFrom false k footStarts castleGoal K = true
  early : earlyFrom k footStarts K (k + 1) 256 = true

theorem pushed_any : CountedPush 0 65 := ⟨free_pushed, free_count, free_early⟩
theorem pushed_ground : CountedPush 3 76 := ⟨ground_pushed, ground_count, ground_early⟩
theorem CountedPush.toPlain (v : CountedPush k K) : Counted k K footEnd footStarts := ⟨⟨_, v.plain, free_foot⟩, by
  have e := v.early
  simp only [earlyFrom, List.all_eq_true, List.mem_range] at e ⊢
  exact fun n hn => e n (by omega), by decide⟩

/-- A step of `Stroll`, as the counts see it. -/
theorem stroll_counts (s : Stroll true 0 (stroller 0 r) (stroller 0 e)) (n3 : r 0x1D ≠ 3) (dry : r 0x74E ≠ 0) (free : r 0x490 &&& 1 = 1) (run : e 0x783 = 0) :
    (∀ j, stroller j e = stroller j r) ∨ (pace e ≤ pace r + gainL true (nextV r) ∧
      ∀ push j, (j ≠ 0 → r 0x1D = 0) → ((cut (ofX (readX e)), j - 1), gainL push (nextV r)) ∈ castleSucc push (cut (ofX (readX r)), j)) := by
  generalize hc' : stroller 0 e = c' at s
  cases s with
  | paused =>
    refine .inl fun j => ?_
    have a : (⟨(stroller 0 e).st, (stroller 0 e).x, (stroller 0 e).side, (stroller 0 e).run, (stroller 0 e).p, j⟩ : Stroller) =
      ⟨(stroller 0 r).st, (stroller 0 r).x, (stroller 0 r).side, (stroller 0 r).run, (stroller 0 r).p, j⟩ := by rw [hc']
    exact a
  | hangs a => exact absurd a n3
  | over a => exact absurd a n3
  | off a => exact absurd a n3
  | walks s1 s2 sure sure' t ha hc hy hv hx hp =>
    subst hc'
    rename_i side coll area y
    have hy : y = stepX (readX r) (r 0x1D) 1 area 0 0 5 1 coll := by
      have r0 : (stroller 0 e).run = 0 := run
      rw [r0] at hy; exact hy
    have v : y.v = nextV r := by
      rw [hy]
      have c := congrArg X.v ((auto_cls (readX r) (r 0x1D) coll area hc ha).trans (auto_cls (readX r) (r 0x1D) (r 0x490) (r 0x74E) free dry).symm)
      exact c
    refine .inr ⟨by rw [← v]; exact hp, fun push j on => ?_⟩
    rw [← v]
    exact auto_succ (push := push) (x := readX r) (x' := readX e) (k := j) on hc ha hy hv hx

/-- At most `i` moves of `$77F` behind the pole, a push allowed. -/
structure FromShove (k K i : Nat) (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  untouched : Untouched c.p.ram
  up : c.p.ram 0x759 = 0
  free : c.p.ram 0x747 = 0
  shoved : Shoved c.p.ram
  gone : ∃ n, n ≤ i ∧ BehindFrom true k footStarts K n footEnd (stroller (k - n) c.p.ram) ∧ (k - n ≠ 0 → Planted c.p.ram ∧ Gone k K footEnd footStarts n c.p.ram)

theorem FromShove.door {c : Plan.Core} (h : FromShove k K i c) : Unit.Door c := ⟨h.entry, h.aligned, h.up, h.shoved.amb.engine, h.free, h.untouched⟩

theorem PoleFoot.shoves (v : CountedPush k K) {w : UInt8} {c : Plan.Core} (h : PoleFoot w s c) (left : (hc s).L ≤ 0xC49) (dir : s 0x45 ∈ dirs) (on : k ≠ 0 → w = 0xA0) : FromShove k K 0 c := by
  have f := h.state
  obtain ⟨pl, in_⟩ := h.place left
  have x := h.speeds
  have low : pace c.p.ram ≤ footEnd := by have := (s 0x400).toNat_lt; unfold footEnd; omega
  have mem : cut (ofX (readX c.p.ram)) ∈ footStarts := by rw [x]; exact rest_starts dir _ _
  have start {push : Bool} (ok : castleOkFrom push k footStarts castleGoal K = true) : BehindFrom push k footStarts K 0 footEnd (stroller (k - 0) c.p.ram) := by
    obtain ⟨g, hg⟩ := (from_parts ok).1 _ mem
    exact ⟨g, hg, Nat.le_trans low (Nat.le_add_right _ _)⟩
  refine ⟨h.entry, h.aligned, h.untouched, h.up, h.free, f.shoved, 0, Nat.le_refl _, start v.ok, fun n => ⟨?_, start v.plain⟩⟩
  have a : c.p.ram 0xCE = 0xA0 := h.level.trans (on n)
  exact ⟨f.stands a, a, by rw [f.spot]; decide⟩

/-- **One frame**: a pause, or one move more. -/
theorem FromShove.next (v : CountedPush k K) (hi : i < K) {c : Plan.Core} (h : FromShove k K i c) {N E q : Nat} (ph : Phased N E q c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ count c'.p.ram = count c.p.ram ∧
      ((FromShove k K i c' ∧ Phased N E (q + 1) c'.p.ram) ∨ (FromShove k K (i + 1) c' ∧ Phased (N + 1) E (q + 1) c'.p.ram)) := by
  have en := Area.ending_entry last_fits h.entry h.untouched.timer.toTimed
  have coins : Known slotCells c.p.ram := fun d hd => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    exact slotBound_mem.2 ((clock_mem (passing_mem.1 en.ram.mem)).slots a ha)
  obtain ⟨m, hm, b, on⟩ := h.gone
  have dry := Halt.last_dry _ h.entry.ram.mem
  have amb := h.shoved.amb
  have hK : m < K := by omega
  -- the next layer, whatever the frame does
  have ahead {push : Bool} (ok : castleOkFrom push k footStarts castleGoal K = true) (b : BehindFrom push k footStarts K m footEnd (stroller (k - m) c.p.ram)) :
      ∃ x : X, BehindFrom push k footStarts K (m + 1) footEnd ⟨0, x, 0, 0, pace c.p.ram + gainL push (nextV c.p.ram), k - m - 1⟩ := by
    let y := stepX (readX c.p.ram) (c.p.ram 0x1D) 1 (c.p.ram 0x74E) 0 0 5 1 (c.p.ram 0x490)
    have s := auto_succ (push := push) (x := readX c.p.ram) (x' := stopped y y.v) (y := y) (k := k - m) (coll := c.p.ram 0x490) (area := c.p.ram 0x74E)
      (fun a => (on a).1.1) amb.free dry rfl (.inl rfl) rfl
    exact ⟨stopped y y.v, b.step ok hK (c' := ⟨0, stopped y y.v, 0, 0, pace c.p.ram + gainL push (nextV c.p.ram), k - m - 1⟩) s (Nat.le_refl _)⟩
  have more : gainL false (nextV c.p.ram) ≤ gainL true (nextV c.p.ram) := by unfold gainL; split <;> simp
  have short : Short c.p.ram := by
    have g1 : pace c.p.ram ≤ footEnd + castleGoal := b.gain v.ok (by omega)
    obtain ⟨x, b'⟩ := ahead v.ok b
    have g2 : pace c.p.ram + gainL true (nextV c.p.ram) ≤ footEnd + castleGoal := b'.gain v.ok (by omega)
    have := free_foot
    exact ⟨h.shoved.inside, by omega, by omega⟩
  have x := shove_frame h.entry coins amb.steer.size h.shoved short
  have w := Unit.Area.walks last_fits h.entry h.untouched h.free amb.engine ph.small
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  obtain ⟨_, ⟨st, _⟩ | o⟩ := w.2 n c' t
  rotate_left
  · exact (o.ram.task_ne e.ram.1.mem.base.2.1).elim
  have e' : Entry last.Between c' := { e with ram := e.ram.1 }
  have al : Aligned c' := e'.aligned x.1 t (by simpa [VS.mem] using VS.sub_sound last_flags (e.ram.1.mem.glob 0x1FD))
  have up' : c'.p.ram 0x759 = 0 := e.ram.2.1.trans h.up
  refine ⟨n1, Unit.count_of st.digits, ?_⟩
  cases e.ram.2.2 with
  | paused kp ce sh =>
    have kp {a : UInt16} (ha : a ∈ strollTail.held) := kp a ha
    have same : stroller (k - m) c'.p.ram = stroller (k - m) c.p.ram := by
      have pc : pace c'.p.ram = pace c.p.ram := same_pace fun a ha => kp (by revert ha; revert a; decide)
      unfold stroller readX
      rw [pc, kp (a := 0x1D) (by decide), kp (a := 0x57) (by decide), kp (a := 0x705) (by decide), kp (a := 0x33) (by decide), kp (a := 0x45) (by decide),
        kp (a := 0x700) (by decide), kp (a := 0x703) (by decide), kp (a := 0x789) (by decide), kp (a := 0x783) (by decide)]
    obtain ⟨j, h1, h2, h3⟩ := ph
    refine .inl ⟨⟨e', al, st.untouched sh.amb.task, up', (kp (by decide)).trans h.free, sh, m, hm, by rw [same]; exact b, fun a => ?_⟩, j, h1, by omega, (kp (by decide)).trans h3⟩
    obtain ⟨⟨o1, o2, o3⟩, g⟩ := on a
    refine ⟨⟨(kp (by decide)).trans o1, ce (by rw [o2]; unfold floorAt; rw [ite_eq_left o3]) o3, by rw [kp (by decide)]; exact o3⟩, ?_⟩
    show BehindFrom _ _ _ _ _ _ _; rw [same]; exact g
  | moved tick s1 sh early =>
    obtain ⟨z7, p7⟩ := tick.of_zero h.free
    have ph' : Phased (N + 1) E (q + 1) c'.p.ram := (ph.moved (r' := c'.p.ram) (by rw [p7, phaseTick_eq ph.small]) 0).mono (by omega) (by omega)
    have n3 : c.p.ram 0x1D ≠ 3 := by rcases h.shoved.state with a | a <;> rw [a] <;> decide
    -- on the block, by the count without a push
    have near (a : k - m ≠ 0) : pace c.p.ram + gainL false (nextV c.p.ram) < 3181 * 256 := by
      obtain ⟨x, g, hg, le⟩ := ahead v.plain (on a).2
      have g256 : g ≤ 256 := by
        have y := v.early
        simp only [earlyFrom, List.all_eq_true, List.mem_range] at y
        have y := y (m + 1) (by omega)
        rw [← Array.all_toList, List.all_eq_true] at y
        simpa using y _ hg
      have le : pace c.p.ram + gainL false (nextV c.p.ram) ≤ footEnd + g := le
      unfold footEnd at le; omega
    refine .inr ⟨⟨e', al, st.untouched sh.amb.task, up', z7, sh, ?_⟩, ph'⟩
    rcases stroll_counts s1 n3 dry amb.free sh.amb.run with same | ⟨far, succ⟩
    · refine ⟨m, by omega, by rw [same]; exact b, fun a => ?_⟩
      obtain ⟨⟨o1, o2, o3⟩, g⟩ := on a
      have g' : Gone k K footEnd footStarts m c'.p.ram := by show BehindFrom _ _ _ _ _ _ _; rw [same]; exact g
      obtain ⟨p1, p2⟩ := (early (near a)).2 (by rw [o2]; unfold floorAt; rw [ite_eq_left o3])
      exact ⟨⟨p1, p2, g'.on_block v.toPlain (by omega) sh.amb⟩, g'⟩
    · refine ⟨m + 1, by omega, ?_, fun a => ?_⟩
      · have s := succ true (k - m) fun a => (on a).1.1
        rw [show k - m - 1 = k - (m + 1) by omega] at s
        exact b.step v.ok hK (c' := stroller (k - (m + 1)) c'.p.ram) s far
      · have a0 : k - m ≠ 0 := by omega
        obtain ⟨⟨o1, o2, o3⟩, g⟩ := on a0
        obtain ⟨far', stands⟩ := early (near a0)
        have s := succ false (k - m) fun _ => o1
        rw [show k - m - 1 = k - (m + 1) by omega] at s
        have g' : Gone k K footEnd footStarts (m + 1) c'.p.ram := g.step v.plain hK (c' := stroller (k - (m + 1)) c'.p.ram) s far'
        obtain ⟨p1, p2⟩ := stands (by rw [o2]; unfold floorAt; rw [ite_eq_left o3])
        exact ⟨⟨p1, p2, g'.on_block v.toPlain (by omega) sh.amb⟩, g'⟩

/-- **From the foot of the pole to the door**, for a count, a push allowed. -/
theorem pushed_leg (v : CountedPush k K) (some : 0 < K) (N E m : Nat) : Leg oneOne 1910 (fun q c => FromShove k K 0 c ∧ m ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => (Unit.Door c ∧ Shoved c.p.ram) ∧ m ≤ count c.p.ram ∧ Phased (N + K) E q c.p.ram := by
  refine Leg.of_inv (fun q c => ∃ i, i < K ∧ FromShove k K i c ∧ m ≤ count c.p.ram ∧ Phased (N + i) E q c.p.ram)
    (fun q c h => ⟨0, some, h⟩) (fun q c _ ⟨i, hi, h, _, ph⟩ => (h.next v hi ph).1) ?_
  rintro q c n c' _ ⟨i, hi, h, hk, ph⟩ t _
  obtain ⟨rfl, ct, ⟨h', ph'⟩ | ⟨h', ph'⟩⟩ := (h.next v hi ph).2 n c' t
  · exact .inl ⟨i, hi, h', by rw [ct]; exact hk, ph'⟩
  · by_cases l : i + 1 < K
    · exact .inl ⟨i + 1, l, h', by rw [ct]; exact hk, ph'⟩
    · exact .inr ⟨⟨h'.door, h'.shoved⟩, by rw [ct]; exact hk, ph'.mono (by omega) (by omega)⟩

/-- **From any foot of the pole: 65 moves of `$77F`**, whatever his height, with any screen from which he comes off there. -/
theorem foot_leg (N E m : Nat) :
    Leg oneOne 1910 (fun q c => (∃ w s, PoleFoot w s c ∧ (hc s).L ≤ 0xC49 ∧ s 0x45 ∈ dirs) ∧ m ≤ count c.p.ram ∧ Phased N E q c.p.ram)
      fun q c => (Unit.Door c ∧ Shoved c.p.ram) ∧ m ≤ count c.p.ram ∧ Phased (N + 65) E q c.p.ram :=
  (pushed_leg pushed_any (by decide) N E m).mono (fun _ _ ⟨⟨_, _, h, l, d⟩, h2⟩ => ⟨h.shoves pushed_any l d (fun n => absurd rfl n), h2⟩) fun _ _ _ h => h

/-- **From the block: 76 moves.** -/
theorem foot_leg_ground (N E m : Nat) :
    Leg oneOne 1910 (fun q c => (∃ s, PoleFoot 0xA0 s c ∧ (hc s).L ≤ 0xC49 ∧ s 0x45 ∈ dirs) ∧ m ≤ count c.p.ram ∧ Phased N E q c.p.ram)
      fun q c => (Unit.Door c ∧ Shoved c.p.ram) ∧ m ≤ count c.p.ram ∧ Phased (N + 76) E q c.p.ram :=
  (pushed_leg pushed_ground (by decide) N E m).mono (fun _ _ ⟨⟨_, h, l, d⟩, h2⟩ => ⟨h.shoves pushed_ground l d fun _ => rfl, h2⟩) fun _ _ _ h => h

/-- What makes it a move more: `$45` = 2, or `$45` = 1 with a fraction below `$B0` and `$700` below `$1C`, or a fraction below `$30`. -/
def Tardy (s : Ram) : Prop := s 0x45 = 2 ∨ (s 0x45 = 1 ∧ s 0x400 < 0xB0 ∧ s 0x700 < 0x1C) ∨ s 0x400 < 0x30

/-- **From the block, `Tardy`: 77 moves.** -/
theorem foot_leg_late (N E m : Nat) :
    Leg oneOne 1910 (fun q c => (∃ s, PoleFoot 0xA0 s c ∧ (0xB80 ≤ (hc s).L ∧ (hc s).L ≤ 0xC49) ∧ s 0x45 ∈ dirs ∧ Tardy s) ∧ m ≤ count c.p.ram ∧ Phased N E q c.p.ram)
      fun q c => (Unit.Door c ∧ Clear c.p.ram) ∧ m ≤ count c.p.ram ∧ Phased (N + 77) E q c.p.ram := by
  rintro q c ⟨⟨s, h, ⟨l0, l⟩, d, a | ⟨a, b, z⟩ | b⟩, h2⟩
  · exact counted_leg counted_left (by decide) N E m q c ⟨h.leaves counted_left l l0 (rest_starts (by rw [a]; decide) _ _) (foot_low _) fun _ => rfl, h2⟩
  · have b := UInt8.lt_iff_toNat_lt.1 b
    rw [show (0xB0 : UInt8).toNat = 176 from rfl] at b
    exact counted_leg counted_slow (by decide) N E m q c ⟨h.leaves counted_slow l l0 (by rw [a]; exact slow_rest z _) (by omega) fun _ => rfl, h2⟩
  · have b := UInt8.lt_iff_toNat_lt.1 b
    rw [show (0x30 : UInt8).toNat = 48 from rfl] at b
    exact counted_leg counted_still (by decide) N E m q c ⟨h.leaves counted_still l l0 (rest_starts d _ _) (by omega) fun _ => rfl, h2⟩

/-! ## With the slide -/

theorem kept_places : ∀ a ∈ ([0x45, 0x71A, 0x71C] : List UInt16), a ∈ slidStays := by native_decide

/-- What `foot_leg` asks of `s`, from the end of the slide. -/
theorem SlideEnd.base {c : Plan.Core} (h : SlideEnd y s c) : (hc s).L ≤ 0xC49 ∧ s 0x45 ∈ dirs := by
  have k {a : UInt16} (ha : a ∈ ([0x45, 0x71A, 0x71C] : List UInt16)) : s a = c.p.ram a := (h.kept a (kept_places a ha)).symm
  constructor
  · obtain ⟨n, hn, ke, le⟩ := h.swift.edge
    obtain ⟨-, e1, _, _, e4⟩ := edge_shots n hn
    have L : (hc s).L = n.toUInt16 := by
      simp only [hc, HC.L]
      rw [k (a := 0x71A) (by decide), k (a := 0x71C) (by decide), one_of ke (a := 0x71A) (by simp [edgeCells]; rfl), one_of ke (a := 0x71C) (by simp [edgeCells]; rfl)]; exact e1
    rw [L]; exact e4 le
  · rw [k (by decide)]
    rcases h.swift.dir with a | a <;> rw [a] <;> decide

/-- **From the end of the slide to the door: 90 moves**, from any height, if the tiles of `farSky` are known there. -/
theorem descent_far (hy : 0x08 ≤ y) (s : Ram) (N E k : Nat) : Leg oneOne 1910 (fun q c => (SlideEnd y s c ∧ Known farSky c.p.ram) ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => Unit.Door c ∧ k ≤ count c.p.ram ∧ Phased (N + 90) E q c.p.ram := by
  rintro q₀ c₀ ⟨⟨h, far⟩, h2⟩
  obtain ⟨left, dir⟩ := h.base
  have a := (slid_leg y hy s N E k).mono (fun _ _ h => h) (E' := fun q c => ((∃ w s, PoleFoot w s c ∧ (hc s).L ≤ 0xC49 ∧ s 0x45 ∈ dirs) ∧ k ≤ count c.p.ram ∧ Phased (N + 25) E q c.p.ram) ∨
    (Unit.Door c ∧ k ≤ count c.p.ram ∧ Phased (N + 25 + 65) E q c.p.ram)) fun _ _ _ ⟨⟨w, h⟩, h2⟩ => .inl ⟨⟨w, s, h, left, dir⟩, h2⟩
  have b := (foot_leg (N + 25) E k).mono (fun _ _ h => h) (E' := fun q c => Unit.Door c ∧ k ≤ count c.p.ram ∧ Phased (N + 25 + 65) E q c.p.ram) fun _ _ _ h => ⟨h.1.1, h.2⟩
  exact (a.comp b) q₀ c₀ ⟨⟨h, far⟩, h2⟩

/-- **`Descent`**, with `farSky` at the end of the slide as the only premise. -/
theorem descent_of_far (hy : 0x08 ≤ y) (far : ∀ c, SlideEnd y s c → Known farSky c.p.ram) : Descent y s :=
  fun N E k => (descent_far hy s N E k).mono (fun _ c h => ⟨⟨h.1, far c h.1⟩, h.2⟩) fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.mono (by omega) (by omega)⟩
end

#print axioms foot_leg
#print axioms foot_leg_ground
#print axioms foot_leg_late
#print axioms descent_far
#print axioms descent_of_far
end Smb.Level.Surface.Home
