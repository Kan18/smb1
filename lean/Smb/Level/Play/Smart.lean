import Smb.Level.Play.Twin
import Smb.Level.Play.DueLate
import Smb.Level.Surface.BedStations

/-!
# A frame in which he is hurt and his own routine runs

`$0E` = `$A` and `$747` from `$F0` down to `$CA`. His size may be changing meanwhile (`$70B` = 1): then he does not move, but the screen may go on by what is left of an earlier frame.

`Area.Smarts` is what is run for an area, for both; `Area.Smarts.frame` the frame. It says what `SmartWent` says of him: he is where he was (a paused frame), or his routine has run, once, and the
collision with the blocks behind it, and nothing else has moved him; the loader is in time (`Keel`). Nothing here is of 1-1.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.SpeedLink (HC hc)

/-! ## The checks -/

/-- He is hurt, and his own routine runs. `z` is `$70B`: whether his size is changing. -/
def stSmart (z : UInt8) : Cells := [(0x0E, .set [0xA]), (0x747, bytes (within 0xCA 0xF0)), (0x70B, .set [z])]
/-- At the enemies, and the loader will not be skipped. -/
def lastSmart : List Box := [clean (tailBox [] 0xA [] [(0x747, bytes (within 0xC9 0xEF))])]

section
variable {A : Area} {s0 top : Nat}

/-- `Area.Kit.runsAlt` with the timers' count, for any movement `j`. -/
def Area.Kit.goes (k : A.Kit s0 top) (j : Joint A) (alts : List Cells) : List (Station A) :=
  [(.must, pauseJoint A k.lim, poised), (.gate, k.tickJ, poised), (.each, altJoint j (k.alts.flatMap fun l => alts.map (· ++ l)), moving []), (.opt, k.aim, moving []),
    (.opt, k.sink, moving []), (.opt, pushJoint A k.lim k.push, pushed [])]
def Area.Kit.stepJ (k : A.Kit s0 top) : Joint A := moveJointAt A k.lim [8, 0xA] k.move
def Area.Kit.stayJ (k : A.Kit s0 top) : Joint A := sizeJoint A k.lim [0xA] k.size

/-- The loader's cut, with a reason if it does nothing. -/
def Area.Kit.load0 (k : A.Kit s0 top) : Joint A := loadJoint0 A k.lim k.need (fun r _ h => k.fits r h) k.loads loadAll k.keeps
def Area.Kit.tailSmart (k : A.Kit s0 top) : List (Station A) := [(.opt, hitJoint A k.lim [0xB] k.hitB, foes [] small), (.must, k.load0, foes [] small)]

/-- **What is run for an area.** `ups`: what is given of his height behind his movement; `stands`: while his size changes. -/
structure Area.Smarts (k : A.Kit s0 top) (ups stands : List Cells) : Prop where
  start : A.startOk poisedCells = true
  gate : ∃ h, A.gateOk h poisedCells = true
  moves : ∃ h, A.tripOk h (some (0xAEF6, lastSmart)) none poised (cuts2 (k.goes k.stepJ ups)) [gateBox (stSmart 0)] [] = true
  sizes : ∃ h, A.tripOk h (some (0xAEF6, lastSmart)) none poised (cuts2 (k.goes k.stayJ stands)) [gateBox (stSmart 1)] [] = true
  tail : ∃ h, A.tripOk h none none (foes [] small) (cuts2 k.tailSmart) lastSmart [] = true
  ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!
  low : (gAt A.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true

/-! ## The first half -/

/-- From the start of a frame to his routine: but for the two counts all that is held is as it was. -/
def Delayed2 (r c : Ram) : Prop := ∀ a ∈ poised.held, a ≠ 9 → a ≠ 0x747 → c a = r a
/-- Whatever `J` does behind that, one of `alts` holds. -/
def Awaits (J : Ram → Ram → Prop) (alts : List Cells) (r : Ram) : Prop := ∀ c d, Delayed2 r c → J c d → ∃ l ∈ alts, ∀ x ∈ l, x.2.mem (d x.1) = true

/-- What is asked of the movement `J`. -/
def SmartFine (k : A.Kit s0 top) (b l : Nat) (J : Ram → Ram → Prop) (r : Ram) : Prop :=
  ∀ c d y z, Ready r c → J c d → Near [] d y → (z = y ∨ Push.Pushed y z) →
    Hale z ∧ pace z ≤ pace r + 768 ∧ Truck k.watch A.listEnd (b + 3) s0 (l + 3) d ∧ Keel 3 d ∧ d 0x72C = c 0x72C ∧ ∀ a ∈ ([0x0E, 0x747, 9, 0x70B, 0x70D, 0x756] : List UInt16), d a = c a

/-- **What the frame does with him**, up to the enemies: `J` once, from the state `c`, and the collision, which holds his place and his speeds but for the push of a wall. -/
structure SmartWay (J : Ram → Ram → Prop) (r r' : Ram) : Prop where
  way : ∃ c d y z, Delayed2 r c ∧ J c d ∧ Near [] d y ∧ (z = y ∨ Push.Pushed y z) ∧ Drift z r'

variable {k : A.Kit s0 top} {j : Joint A} {alts : List Cells} {b l : Nat} {r r' : Ram}

theorem still_poised {x y : Ram} (h : poised.Still x y) : waiting.Still x y := ⟨fun a ha => h.1 a (List.mem_append_left _ ha), fun _ hc => nomatch hc⟩
theorem delayed2 {a b c : Ram} (h1 : poised.Still r a) (h2 : Tocked a b) (h3 : poised.Still b c) : Delayed2 r c := fun i hi n m =>
  (h3.1 i hi).trans ((h2.2.2.2 i m n).trans (h1.1 i hi))

/-- Such a trip is one that `runs_head` knows, with `Delayed2` besides. -/
theorem Kit.goes_head (t : Trip false true poised (effs2 (k.goes j alts)) r r') :
    ∃ c d y z, Ready r c ∧ Delayed2 r c ∧ (c 0x747).toNat + 1 = (r 0x747).toNat ∧ j.eff c d ∧ Near [] d y ∧ (z = y ∨ Push.Pushed y z) ∧ (moving []).Still z r' := by
  obtain ⟨a, b, h1, h2, t⟩ := t.must
  have h2 : b = a := h2
  subst h2
  obtain ⟨a', b', h3, h4, t⟩ := t.goes
  obtain ⟨c, d, h5, h6, t⟩ := t.each
  have h4 : Tocked a' b' := h4
  obtain ⟨rd, u, _⟩ := ready_tick (still_poised (h1.trans h3)) h4 (still_poised h5)
  have h6 : j.eff c d := h6
  have hex : ∀ a ∈ ([] : List UInt16), a = 0x756 := fun _ h => absurd h List.not_mem_nil
  have dl := delayed2 (h1.trans h3) h4 h5
  suffices W : ∃ y z, Near [] d y ∧ (z = y ∨ Push.Pushed y z) ∧ (moving []).Still z r' by
    obtain ⟨y, z, w⟩ := W
    exact ⟨c, d, y, z, rd, dl, u, h6, w⟩
  have last1 {x : Ram} (q : Near [] d x) (tr : Trip false true (moving []) [(.opt, Push.Pushed, pushed [])] x r') :
      ∃ y z, Near [] d y ∧ (z = y ∨ Push.Pushed y z) ∧ (moving []).Still z r' := by
    rcases tr.opt with tr | ⟨y, z, g1, g2, tr⟩
    · exact ⟨x, x, q, .inl rfl, tr.2⟩
    · exact ⟨y, z, q.trans (moving_near g1), .inr g2, tr.2⟩
  have last {x : Ram} (q : Near [] d x) (tr : Trip false true (moving []) [(.opt, k.sink.eff, moving []), (.opt, Push.Pushed, pushed [])] x r') :
      ∃ y z, Near [] d y ∧ (z = y ∨ Push.Pushed y z) ∧ (moving []).Still z r' := by
    rcases tr.opt with tr | ⟨y, z, g1, g2, tr⟩
    · exact last1 q tr
    · exact last1 ((q.trans (moving_near g1)).trans (sunk_near hex (k.sink_eff _ _ g2))) tr
  rcases Trip.opt t with tr | ⟨x, y, g1, g2, tr⟩
  · exact last (moving_near (.refl _ _)) tr
  · exact last ((moving_near g1).trans (footed_near hex (k.aim_eff _ _ g2))) tr

/-- What is known at the enemies. -/
structure SmartMid (k : A.Kit s0 top) (b l : Nat) (J : Ram → Ram → Prop) (r r' : Ram) : Prop where
  way : SmartWay J r r'
  hale : Hale r'
  pace : pace r' ≤ pace r + 768
  truck : Truck k.watch A.listEnd (b + 3) s0 (l + 3) r'
  keel : Keel 3 r'
  timer : (r' 0x747).toNat + 1 = (r 0x747).toNat
  size : r' 0x70B = r 0x70B
  object : r' 0x72C = r 0x72C

theorem Kit.goes_mid (t : Trip false true poised (effs2 (k.goes j alts)) r r') (F : SmartFine k b l j.eff r) : SmartMid k b l j.eff r r' := by
  obtain ⟨c, d, y, z, rd, dl, u, e, h5, h6, h7⟩ := Kit.goes_head t
  obtain ⟨g, p, T, q, o7, o⟩ := F c d y z rd e h5 h6
  obtain ⟨dr, ld, es, _⟩ := runs_end (by simp) h5 h6 h7
  exact ⟨⟨c, d, y, z, dl, e, h5, h6, dr⟩, dr.hale g, by rw [dr.pace]; exact p, T.congr ld, q.congr ld, by rw [es _ (by decide), o _ (by decide)]; exact u,
    by rw [es _ (by decide), o _ (by decide)]; exact rd.keep _ (by decide), (ld _ (by decide)).trans (o7.trans (rd.load _ (by decide)))⟩

theorem Kit.goes_needs (hj : ∀ x, j.need x) (F : SmartFine k b l j.eff r) (lane : pace r + 768 < k.lane * 256) (hl : l + 3 < 0xFF00) (up : Awaits j.eff alts r) :
    Needs2 poised (k.goes j alts) r := by
  have push1 {x : Ram} : Needs2 (moving []) [(.opt, pushJoint A k.lim k.push, pushed [])] x := .cons (fun _ => trivial) fun _ _ => ⟨trivial, fun _ _ => trivial⟩
  have push {x : Ram} : Needs2 (moving []) [(.opt, k.sink, moving []), (.opt, pushJoint A k.lim k.push, pushed [])] x :=
    .cons (fun _ => push1) fun _ _ => ⟨k.sink_free _, fun _ _ => push1⟩
  refine Needs2.cons (fun h => nomatch h) fun a0 g1 => ⟨trivial, fun a g2 => ?_⟩
  have g2 : a = a0 := g2
  subst g2
  refine Needs2.cons (fun h => nomatch h) fun a1 g3 => ⟨trivial, fun b' h2 => ?_⟩
  refine Needs2.cons (fun h => nomatch h) fun c g5 => ?_
  have h2 : Tocked a1 b' := h2
  have wt := delayed2 (g1.trans g3) h2 g5
  obtain ⟨rd, _⟩ := ready_tick (still_poised (g1.trans g3)) h2 (still_poised g5)
  have old := Kit.needs_of (k := k) (ex := []) (j := j) (c := c) (b := b + 3) hj (fun d y h4 h5 => by
    obtain ⟨g, p, T, _⟩ := F c d y y rd h4 h5 (.inl rfl)
    exact ⟨g, by omega, T⟩) hl
  refine ⟨⟨hj c, fun d m e => ?_⟩, fun d h6 => Needs2.cons (fun _ => push) fun y h7 => ⟨old.2 d y h6 (moving_near h7), fun _ _ => push⟩⟩
  obtain ⟨l, hl, kl⟩ := old.1.2 d m e
  obtain ⟨u, hu, ku⟩ := up c d wt e
  exact ⟨u ++ l, List.mem_flatMap.2 ⟨l, hl, List.mem_map.2 ⟨u, hu, rfl⟩⟩, fun x hx => (List.mem_append.1 hx).elim (ku x) (kl x)⟩

/-- His routine is fine, if he is hurt or in normal control. -/
theorem fine_step (g : Hale r) (z : r 0x70B = 0) (n : r 0x0E ≠ 0x0B) (T : Truck k.watch A.listEnd b s0 l r) (q : Keel 0 r) (hl : l + 3 < 0xFF00) : SmartFine k b l Stepped r := by
  intro c d y z' rd st h5 h6
  have gc := rd.drift.hale g
  have zc : c 0x70B = 0 := (rd.keep _ (by decide)).trans z
  have Tc := T.congr rd.load
  obtain ⟨g', p', T'⟩ := moved_numbers gc zc (by rw [rd.keep _ (by decide)]; exact n) Tc hl st h5 h6
  have S : Steer c := ⟨zc, gc.firm.edge, gc.firm.shown, gc.firm.speed, gc.firm.falls⟩
  obtain ⟨u, hu, h73, hsc⟩ := move_both st.dry.spring S.speed S.edge
  have ag := st.agree (steady st.dry S)
  have e : Scroll.screen d = Scroll.screen (moveRam c) := by unfold Scroll.screen; rw [ag 0x71A (by decide), ag 0x71C (by decide)]
  have hi := Tc.high
  refine ⟨g', by have := rd.drift.pace; omega, T', Keel.scroll (r := c) (q.congr rd.load) hu (by omega) ((ag 0x73D (by decide)).trans h73) (e.trans hsc) fun i hi => ?_,
    st.same _ (by decide) (by decide), fun a ha => st.same a (outside ha).1 (outside ha).2⟩
  exact st.same i (by revert i; decide) (by revert i; decide)

/-- The same while his size changes. -/
theorem fine_stay (g : Hale r) (T : Truck k.watch A.listEnd b s0 l r) (q : Keel 0 r) (hl : l + 3 < 0xFF00) : SmartFine k b l Sizing r := by
  intro c d y z' rd st h5 h6
  have gc := rd.drift.hale g
  have Tc := T.congr rd.load
  obtain ⟨g', p', T'⟩ := sized_numbers gc Tc hl st h5 h6
  have ag := st.agree gc.firm.falls.state
  obtain ⟨u, hu, h73, hsc⟩ := sized_both gc.firm gc.stale ag
  have hi := Tc.high
  refine ⟨g', by have := rd.drift.pace; omega, T', Keel.scroll (r := c) (q.congr rd.load) hu (by omega) h73 hsc fun i hi => ?_,
    st.same _ (by decide) (by decide), fun a ha => st.same a (outside ha).1 (outside ha).2⟩
  exact st.same i (by revert i; decide) (by revert i; decide)

/-! ## The frame -/

/-- **How it ends**: a paused frame; or he is dying, as the time is up; or `J` has moved him, and he is hurt still. -/
inductive SmartWent (J : Ram → Ram → Prop) (r r' : Ram) : Prop
  | paused (same : ∀ a ∈ poised.held, r' a = r a)
  | dies (does : r' 0x0E = 0xB) (small : r' 0x756 = 0)
  | goes (way : SmartWay J r r') (does : r' 0x0E = 0xA) (timer : (r' 0x747).toNat + 1 = (r 0x747).toNat)

/-- The loader's turn. -/
theorem Keel.turn {fin : UInt8} {col : Nat} {x y : Ram} (g : Keel 3 x) (h : Undue x y ∨ Tasked fin col x y) (n : x 0x72C ≠ fin) (f : x 0x72C ≠ 0xFF)
    (o : y 0x72C = 0x62 → 202 ≤ Smb.Sum.column y) : Keel 0 y := by
  rcases h with h | ⟨a, b, t, p⟩
  · exact g.undue h
  · obtain ⟨t1, t2, t3, _⟩ := t n
    exact g.served ⟨a, b, fun _ => ⟨t1, t2, t3, fun _ => Nat.zero_le _⟩, o, f, p⟩

theorem Tasked.loads {fin : UInt8} {col : Nat} {x y : Ram} (h : Undue x y ∨ Tasked fin col x y) : Loaded fin col x y := h.elim (fun h => .inl h.1) .inr

/-- What the enemies' half leaves. -/
structure SmartLeft (k : A.Kit s0 top) (b l : Nat) (r r' : Ram) : Prop where
  him : r' 0x0E = 0xB ∧ r' 0x756 = 0 ∨ Drift r r' ∧ r' 0x0E = 0xA ∧ r' 0x747 = r 0x747
  truck : Truck k.watch A.listEnd b s0 l r'
  keel : (r 0x72C ≠ A.listEnd ∧ r 0x72C ≠ 0xFF) → (r' 0x72C = 0x62 → 202 ≤ Smb.Sum.column r') → Keel 0 r'

variable {ups stands : List Cells} {c : Plan.Core}

theorem Kit.smart_tail (t : Trip true true (foes [] small) (effs2 k.tailSmart) r r') (eA : r 0x0E = 0xA) (T : Truck k.watch A.listEnd b s0 l r) (hb : k.watch → b < 16 * A.lastCol)
    (q : Keel 3 r) : SmartLeft k b l r r' := by
  -- from in front of the loader
  have one {x : Ram} (t : Trip true true (foes [] small) [(.must, (fun u v => (Undue u v ∨ Tasked A.listEnd A.lastCol u v) ∧ ∀ a ∈ loadAll, v a = u a), foes [] small)] x r')
      (T : Truck k.watch A.listEnd b s0 l x) (q : Keel 3 x) (e2 : x 0x72C = r 0x72C) :
      Drift x r' ∧ (∀ a ∈ ([9, 0x0E, 0x747] : List UInt16), r' a = x a) ∧ (r' 0x756 = x 0x756 ∨ r' 0x756 = 0) ∧ Truck k.watch A.listEnd b s0 l r' ∧
        ((r 0x72C ≠ A.listEnd ∧ r 0x72C ≠ 0xFF) → (r' 0x72C = 0x62 → 202 ≤ Smb.Sum.column r') → Keel 0 r') := by
    obtain ⟨u, v, h1, ⟨h2, h3⟩, h4⟩ := t.must
    have q1 := foes_quiet h1
    have q2 := foes_quiet h4.2
    have dr : Drift u v := .of_same fun a ha => h3 a (by revert a; decide)
    refine ⟨(q1.drift.trans dr).trans q2.drift, fun a ha => ?_, ?_, ((T.congr q1.load).loaded hb (Tasked.loads h2)).congr q2.load, fun n o => ?_⟩
    · rw [q2.keep a (List.mem_append_left _ ha), h3 a (by revert a; decide), q1.keep a (List.mem_append_left _ ha)]
    · exact shrunk_trans (shrunk (List.mem_append_right _ mem_small) h1) (shrunk_trans (.inl (h3 _ (by decide))) (shrunk (List.mem_append_right _ mem_small) h4.2))
    · have eu : u 0x72C = r 0x72C := (q1.load _ (by decide)).trans e2
      refine ((q.congr q1.load).turn h2 (by rw [eu]; exact n.1) (by rw [eu]; exact n.2) fun z => ?_).congr q2.load
      have := o (by rw [q2.load _ (by decide)]; exact z)
      unfold Smb.Sum.column at this ⊢
      rwa [q2.load 0x725 (by decide), q2.load 0x726 (by decide)] at this
  rcases Trip.opt t with t | ⟨x, y, h1, h2, t⟩
  · obtain ⟨d, e, _, T', K⟩ := one t T q rfl
    exact ⟨.inr ⟨d, (e _ (by decide)).trans eA, e _ (by decide)⟩, T', K⟩
  · have q1 := foes_quiet h1
    have h2 : Struck [0xB] x y := h2
    obtain ⟨_, l2, e2, _⟩ := struck h2
    have eB : y 0x0E = 0xB := by simpa using e2
    obtain ⟨_, e, s, T', K⟩ := one t ((T.congr q1.load).congr l2) ((q.congr q1.load).congr l2) ((l2 _ (by decide)).trans (q1.load _ (by decide)))
    exact ⟨.inl ⟨(e _ (by decide)).trans eB, s.elim (·.trans (h2.2.2.2.2.2 eB)) id⟩, T', K⟩

/-- He is hurt, and his own routine runs. -/
def Hurts (r : Ram) : Prop := r 0x0E = 0xA ∧ within 0xCA 0xF0 (r 0x747) = true

/-- What a frame leaves: how it went, and the loader. -/
structure SmartEnd (k : A.Kit s0 top) (b l : Nat) (J : Ram → Ram → Prop) (r r' : Ram) : Prop where
  went : SmartWent J r r'
  alive : r' 0x0E = 0xB ∧ r' 0x756 = 0 ∨ Hale r' ∧ pace r' ≤ pace r + 768 ∧ r' 0x0E = 0xA
  truck : Truck k.watch A.listEnd (b + 3) s0 (l + 3) r'
  keel : Keel 0 r'

theorem knows_smart {s : Ram} (h : Knows lastSmart s) : s 0x0E = 0xA := by
  obtain ⟨y, hy, k⟩ := h
  obtain rfl := List.mem_singleton.1 hy
  simpa [VS.mem] using k (0x0E, .set [0xA]) (by simp [clean, tailBox])

/-- **The frame**, for one movement `j` and the check `head` of it. -/
theorem Area.Smarts.frame_of (K : A.Smarts k ups stands) {z : UInt8}
    (head : ∃ h, A.tripOk h (some (0xAEF6, lastSmart)) none poised (cuts2 (k.goes j alts)) [gateBox (stSmart z)] [] = true) (hj : ∀ x, j.need x)
    (he : Entry A.Between c) (h : Hurts c.p.ram) (hz : c.p.ram 0x70B = z) (g : Hale c.p.ram) (F : SmartFine k b l j.eff c.p.ram) (lane : pace c.p.ram + 768 < k.lane * 256)
    (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top) (hl : l + 3 < 0xFF00) (up : Awaits j.eff alts c.p.ram) (q : Keel 0 c.p.ram)
    (n : c.p.ram 0x72C ≠ A.listEnd ∧ c.p.ram 0x72C ≠ 0xFF) (o : ∀ x, A.Mem x → x 0x72C = 0x62 → 202 ≤ Smb.Sum.column x) :
    Safe A.spec c ∧ ∀ m c', Tick A.spec c m c' → m = 1 ∧ Entry (fun r => A.Between r ∧ SmartEnd k b l j.eff c.p.ram r) c' := by
  have kd : A.Kinds poisedCells (stSmart z) (0xAEF6, lastSmart) poised (k.goes j alts) (foes [] small) k.tailSmart :=
    ⟨K.start, K.gate, head, K.tail, by simp only [stSmart, List.map]; decide, K.ext, K.low⟩
  have room := k.room
  have up3 {r : Ram} (T : Truck k.watch A.listEnd b s0 l r) : Truck k.watch A.listEnd (b + 3) s0 (l + 3) r := T.mono (by omega) (Nat.le_refl _) (by omega)
  have x := kd.route he (fun d hd => by
      simp only [stSmart, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · simp [VS.mem, h.1]
      · exact mem_bytes.2 h.2
      · simp [VS.mem, hz])
    (Kit.goes_needs hj F lane hl up) fun s _ _ t => tail_needs hb k.room (fun m' hm => by
        simp only [Area.Kit.tailSmart, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, or_self] at hm
        subst hm; exact foes_holds _) (fun j hj => by
        simp only [Area.Kit.tailSmart, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact ⟨fun _ _ => struck_loads, fun _ _ => trivial⟩
        · exact ⟨fun _ _ h => Tasked.loads h.1, k.stage⟩) (Kit.goes_mid t F).truck
  refine ⟨x.1, fun m c' t => ⟨(x.2 m c' t).1, ?_⟩⟩
  have e := (x.2 m c' t).2
  refine { e with ram := ⟨e.ram.1, ?_⟩ }
  rcases e.ram.2 with t | ⟨s, kn, t1, t2⟩
  · have st := gate_end t (by simp)
    have w := waiting_quiet (still_poised st)
    exact ⟨.paused st.1, .inr ⟨w.drift.hale g, by rw [w.drift.pace]; omega, (w.keep _ (by decide)).trans h.1⟩, up3 (T.congr w.load), q.congr w.load⟩
  · have M := Kit.goes_mid t1 F
    have L := Kit.smart_tail t2 (knows_smart kn) M.truck (fun i => by have := room i; have := hb i; omega) M.keel
    have nd := M.object
    refine ⟨?_, ?_, L.truck, L.keel (by rw [nd]; exact n) (o _ e.ram.1.mem)⟩
    · rcases L.him with ⟨a, b⟩ | ⟨d, a, u⟩
      · exact .dies a b
      · obtain ⟨c1, d1, y, z, h1, h2, h3, h4, h5⟩ := M.way.way
        exact .goes ⟨c1, d1, y, z, h1, h2, h3, h4, h5.trans d⟩ a (by rw [u]; exact M.timer)
    · exact L.him.imp id fun ⟨d, a, _⟩ => ⟨d.hale M.hale, by rw [d.pace]; exact M.pace, a⟩

#print axioms Area.Smarts.frame_of
end
end Smb.Level.Play
