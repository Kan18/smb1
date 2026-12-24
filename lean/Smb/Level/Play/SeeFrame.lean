import Smb.Level.Play.LockFrame
import Smb.Level.Play.SeeEnd

/-!
# A frame of small Mario, with all that the scroll handler reads

`Area.SeeChecks.frame`: in any area with these checks, from normal control with `$756` = `$79E` = 0, a frame that is not paused is `SeeMove`. His routine finds the scroll lock `$723` and the
place `$755` of the frame before, and `$785` lowered by one; behind the frame `$755` is his distance from the screen's left edge, `$86` - `$71C`, whatever the frame ends in. A paused frame
leaves `$755`, `$723`, `$785` and `$79E` alone (`SeeStill`).

Not covered: a frame in which `$79E` is not 0, that is, the time behind an injury. He is then drawn in every other frame only, and `$755` can be older.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.Opening33 (X)
open Smb.Level.Room (lower)

/-- Up to the enemies, and what of it holds to the end. -/
structure SeeCore (r r' : Ram) : Prop where
  count : r' 9 = r 9 + 1
  lock : r' 0x723 = r 0x723 ∨ r' 0x723 = 1 ∧ 2 ≤ r' 0xB5
  run : ∃ c d y z, Ready r c ∧ c 0x723 = r 0x723 ∧ c 0x785 = lower (r 0x785) ∧ c 0x755 = r 0x755 ∧ Stepped c d ∧ Near [] d y ∧ (z = y ∨ Push.Shoved y z) ∧
    Drift z r' ∧ y 0x785 = c 0x785 ∧ r' 0x785 = z 0x785

/-- A frame of small Mario that is not paused. -/
structure SeeMove (r r' : Ram) : Prop extends SeeCore r r' where
  seen : r' 0x755 = r' 0x86 - r' 0x71C
  calm : r' 0x79E = 0

theorem SeeCore.locked {r r' : Ram} (h : SeeCore r r') (m : r 0x747 ≤ 1) : LockMove r r' := by
  obtain ⟨c, d, y, z, h1, h2, h3, _, h5, h6, h7, h8, h9, h10⟩ := h.run
  exact ⟨h.count, h.lock, c, d, y, z, h1, h2, .inl ⟨m, h3⟩, h5, h6, h9, h7, h8, h10⟩

theorem SeeCore.one {r r' : Ram} (h : SeeCore r r') : OneMove r r' := by
  obtain ⟨c, d, y, z, h1, _, _, _, h5, h6, h7, h8, _⟩ := h.run
  exact ⟨h.count, c, d, y, z, h1, h5, h6, h7.imp id (·.pushed), h8⟩

/-- A paused frame. -/
structure SeeStill (r r' : Ram) : Prop extends LockStill r r' where
  seen : r' 0x755 = r 0x755
  calm : r' 0x79E = r 0x79E

theorem SeeCore.step {r x y : Ram} (q : SeeCore r x) (d : Drift x y) (e : y 9 = x 9) (s : Locks x y) (b : y 0xB5 = x 0xB5) : SeeCore r y := by
  obtain ⟨c, d', u, z, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := q.run
  exact ⟨e.trans q.count, q.lock.imp s.1.trans fun h => ⟨s.1.trans h.1, by rw [b]; exact h.2⟩, c, d', u, z, h1, h2, h3, h4, h5, h6, h7, h8.trans d, h9, s.2.trans h10⟩

section
variable {A : Area} {s0 top : Nat} {k : A.Kit s0 top} {F : Nat → X → Nat → Prop} {N n b l : Nat} {r r' : Ram}
  {hc : A.casesOk stillHints 0x8100 0x8119 0xFC clockRanges stillCases = true} {hh : A.puts holeCells = true}
  {hr : A.puts relCells = true} {hs : A.puts seeCells = true} {h : A.loadKeeps seeAll = true}

theorem wait_less {x y : Ram} (s : seeWait.Still x y) : (lockHolds waiting).Still x y ∧ y 0x755 = x 0x755 ∧ y 0x79E = x 0x79E :=
  ⟨⟨fun a ha => s.1 a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)), s.2⟩, s.1 _ List.mem_cons_self, s.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- The head: up to the enemies. -/
theorem see_head (t : Trip false true seeWait (effs2 (k.seeHead hc hh)) r r') :
    SeeCore r r' ∧ ∃ c d y z, Ready r c ∧ Stepped c d ∧ Near [] d y ∧ (z = y ∨ Push.Pushed y z) ∧ ∀ a ∈ loading.held, r' a = d a := by
  obtain ⟨a0, a, h1, h2, t⟩ := Trip.must t
  have h2 : a = a0 := h2
  subst h2
  obtain ⟨a1, b, h3, h4, t⟩ := t.goes
  obtain ⟨b1, c1, h5, h6, t⟩ := t.must
  obtain ⟨c, d, h7, h8, t⟩ := t.each
  obtain ⟨w1, s1, _⟩ := wait_less h1
  obtain ⟨w3, s3, _⟩ := wait_less h3
  obtain ⟨w5, s5, _⟩ := wait_less h5
  obtain ⟨w7, s7, _⟩ := wait_less h7
  have h4 : Cooled a1 b := h4
  have h6 : Counted b1 c1 := h6
  have h8 : Stepped c d := h8
  have L : LockReady r c := .of (w1.trans w3) h4 w5 h6 w7
  obtain ⟨y, z, h9, e5, hp, h10, e7⟩ := lock_rest (hh := hh) t
  have o {a : UInt16} (h1 : a < 0x800 := by decide) (h2 : inRanges moveRanges a = false := by decide) : d a = c a := h8.same a h1 h2
  obtain ⟨dr, ld, es, _⟩ := runs_end (by simp) h9 (hp.imp id Push.Shoved.pushed) h10
  have z3 : z 0x723 = y 0x723 := by
    rcases hp with rfl | p
    · rfl
    · exact p.1 _ (by decide)
  refine ⟨⟨?_, ?_, c, d, y, z, L.ready, L.lock, L.side, ?_, h8, h9, hp, dr, e5.2.trans o, e7.1⟩, c, d, y, z, L.ready, h8, h9, hp.imp id Push.Shoved.pushed, ld⟩
  · rw [es _ (by decide), o, L.count]
  · refine e7.2.imp (fun e => ?_) id
    rw [e, z3, e5.1, o, L.lock]
  · rw [s7, h6.2 _ (by decide), s5, h4.same _ (by decide) (by decide), s3, s1]

theorem see_needs (z : r 0x79E = 0) (W : ∀ c, LockReady r c → k.moveJ.need c ∧ ∀ d y, k.moveJ.eff c d → Near [] d y → k.aim.need y) : Needs2 seeWait (k.seeHead hc hh) r := by
  refine Needs2.cons (fun h => nomatch h) fun a0 h1 => ⟨trivial, fun a h2 => ?_⟩
  have h2 : a = a0 := h2
  subst h2
  obtain ⟨w1, _, s1⟩ := wait_less h1
  refine Needs2.cons (fun h => nomatch h) fun a1 h3 => ?_
  obtain ⟨w3, _, s3⟩ := wait_less h3
  refine ⟨(s3.trans s1).trans z, fun b h4 => ?_⟩
  refine Needs2.cons (fun h => nomatch h) fun b1 h5 => ⟨trivial, fun c1 h6 => ?_⟩
  refine Needs2.cons (fun h => nomatch h) fun c h7 => ?_
  obtain ⟨n1, n2⟩ := W c (.of (w1.trans w3) h4 (wait_less h5).1 h6 (wait_less h7).1)
  exact ⟨n1, fun d h8 => rest_needs (hh := hh) fun y => n2 d y h8⟩

/-! ## The tail -/

theorem end_core {ex : List UInt16} {lo : Cells} {x y : Ram} (s : (seeEnds ex (foes [0x70B] lo)).Still x y) (q : SeeCore r x) : SeeCore r y := by
  have s' : (lockEnds (foes [0x70B] lo)).Still x y := ⟨fun a ha => s.1 a (List.mem_append_right _ (List.mem_cons_of_mem _ ha)), s.2⟩
  have f := foes_quiet (ends_less s')
  exact q.step f.drift (f.keep _ (by decide)) (ends_same s').1 (ends_same s').2
theorem end_same {ex : List UInt16} {lo : Cells} {x y : Ram} (s : (seeEnds ex (foes [0x70B] lo)).Still x y) : (∀ a ∈ ex, y a = x a) ∧ y 0x86 = x 0x86 ∧ y 0x71C = x 0x71C ∧ y 0x79E = x 0x79E := by
  have g (a : UInt16) (ha : a ∈ (0x79E : UInt16) :: (lockEnds (foes [0x70B] [])).held) : y a = x a := s.1 a (List.mem_append_right _ ha)
  exact ⟨fun a ha => s.1 a (List.mem_append_left _ ha), g _ (by decide), g _ (by decide), g _ (by decide)⟩

/-- A step that sets only cells of its own. -/
theorem core_same {x y : Ram} (q : SeeCore r x) (o : ∀ a ∈ (0xB5 : UInt16) :: 0x723 :: 0x785 :: 9 :: 0x57 :: 0x1D :: 0x9F :: 0x433 :: mine, y a = x a) : SeeCore r y :=
  q.step (.of_same fun a ha => o a (by revert a; decide)) (o _ (by decide)) ⟨o _ (by decide), o _ (by decide)⟩ (o _ (by decide))

theorem core_struck {vs : List UInt8} {x y : Ram} (s : Struck vs x y) (q : SeeCore r x) : SeeCore r y := by
  have o := s.2.2.2.2.1
  exact q.step (struck s).1 ((struck s).2.2.2.2 _ (by decide)) ⟨o _ (by decide) (by decide) (by decide) (by decide), o _ (by decide) (by decide) (by decide) (by decide)⟩
    (o _ (by decide) (by decide) (by decide) (by decide))
theorem struck_cells {vs : List UInt8} {x y : Ram} (s : Struck vs x y) : y 0x86 = x 0x86 ∧ y 0x71C = x 0x71C ∧ y 0x79E = x 0x79E ∧ y 0x755 = x 0x755 := by
  have o := s.2.2.2.2.1
  exact ⟨o _ (by decide) (by decide) (by decide) (by decide), o _ (by decide) (by decide) (by decide) (by decide), o _ (by decide) (by decide) (by decide) (by decide),
    o _ (by decide) (by decide) (by decide) (by decide)⟩

/-- Behind the draw. -/
def Drawn (r x : Ram) : Prop := SeeCore r x ∧ x 0x755 = x 0x86 - x 0x71C ∧ x 0x79E = 0

theorem Drawn.ends {ex : List UInt16} {lo : Cells} {x y : Ram} (q : Drawn r x) (h : 0x755 ∈ ex) (s : (seeEnds ex (foes [0x70B] lo)).Still x y) : Drawn r y := by
  obtain ⟨e1, e2, e3, e4⟩ := end_same s
  exact ⟨end_core s q.1, by rw [e1 _ h, e2, e3]; exact q.2.1, e4.trans q.2.2⟩

theorem see_tail {x : Ram} (q : SeeCore r x) (z : x 0x79E = 0) (t : Trip true true (seeEnds [] openMode) (effs2 (k.seeTail hr hs h)) x r') : SeeMove r r' := by
  -- behind the last draw
  have load {ex : List UInt16} {lo : Cells} {x : Ram} (h5 : 0x755 ∈ ex) (q : Drawn r x) (t : Trip true true (seeEnds ex (foes [0x70B] lo)) (effs2 [(.must, k.seeLoad h, seeEnds [0x755] openMode)]) x r') :
      SeeMove r r' := by
    obtain ⟨a, b, h1, h2, t⟩ := t.must
    have q := q.ends h5 h1
    have h2 : ∀ i ∈ seeAll, b i = a i := h2.2
    have q : Drawn r b := ⟨core_same q.1 fun i hi => h2 i (by revert i; decide), by rw [h2 _ (by decide), h2 0x86 (by decide), h2 0x71C (by decide)]; exact q.2.1, (h2 _ (by decide)).trans q.2.2⟩
    have q := q.ends (List.mem_cons_self) t.2
    exact ⟨q.1, q.2.1, q.2.2⟩
  have hit {ex : List UInt16} {lo : Cells} {x : Ram} (h5 : 0x755 ∈ ex) (q : Drawn r x) (t : Trip true true (seeEnds ex (foes [0x70B] lo))
      (effs2 [(.opt, hitJoint A k.lim [0xB] k.hitB, seeEnds [0x755] openMode), (.must, k.seeLoad h, seeEnds [0x755] openMode)]) x r') : SeeMove r r' := by
    rcases t.opt with t | ⟨a, b, h1, h2, t⟩
    · exact load h5 q t
    · have q := q.ends h5 h1
      have h2 : Struck _ a b := h2
      obtain ⟨e1, e2, e3, e4⟩ := struck_cells h2
      exact load (List.mem_cons_self) ⟨core_struck h2 q.1, by rw [e4, e1, e2]; exact q.2.1, e3.trans q.2.2⟩ t
  have draw {ex : List UInt16} {lo : Cells} {x : Ram} (q : SeeCore r x) (z : x 0x79E = 0) (t : Trip true true (seeEnds ex (foes [0x70B] lo))
      (effs2 ((.each, drawnJoint A k.lim, seeEnds [] openMode) :: (k.seeTail hr hs h).tail.tail.tail)) x r') : SeeMove r r' := by
    obtain ⟨a, b, h1, h2, t⟩ := t.each
    have h2 : b = a := h2.1
    subst h2
    have q := end_core h1 q
    have z := (end_same h1).2.2.2.trans z
    obtain ⟨a, b, h1, h2, t⟩ := t.each
    have q := end_core h1 q
    have z := (end_same h1).2.2.2.trans z
    have h2 : Related a b := h2
    have q := core_same q fun i hi => h2.2 i (by revert i; decide)
    have z := (h2.2 0x79E (by decide)).trans z
    have p : b 0x3AD = b 0x86 - b 0x71C := by rw [h2.1, h2.2 0x86 (by decide), h2.2 0x71C (by decide)]
    obtain ⟨u, v, h1, h2, t⟩ := t.each
    have q := end_core h1 q
    obtain ⟨e1, e2, e3, e4⟩ := end_same h1
    have z := e4.trans z
    have p : u 0x3AD = u 0x86 - u 0x71C := by rw [e1 _ List.mem_cons_self, e2, e3]; exact p
    have h2 : Seen u v := h2
    have q : Drawn r v := ⟨core_same q fun i hi => h2.2 i (by revert i; decide), by rw [h2.1, h2.2 0x86 (by decide), h2.2 0x71C (by decide)]; exact p, (h2.2 _ (by decide)).trans z⟩
    have p : v 0x3AD = v 0x86 - v 0x71C := by rw [h2.2 0x3AD (by decide), h2.2 0x86 (by decide), h2.2 0x71C (by decide)]; exact p
    rcases t.opt with t | ⟨u', v', h1, h2, t⟩
    · exact hit List.mem_cons_self q t
    · have q := q.ends List.mem_cons_self h1
      obtain ⟨e1, e2, e3, e4⟩ := end_same h1
      have p : u' 0x3AD = u' 0x86 - u' 0x71C := by rw [e1 0x3AD (by decide), e2, e3]; exact p
      have h2 : Seen u' v' := h2
      exact hit List.mem_cons_self ⟨core_same q.1 fun i hi => h2.2 i (by revert i; decide), by rw [h2.1, h2.2 0x86 (by decide), h2.2 0x71C (by decide)]; exact p,
        (h2.2 _ (by decide)).trans q.2.2⟩ t
  have hit1 {ex : List UInt16} {lo : Cells} {x : Ram} (q : SeeCore r x) (z : x 0x79E = 0) (t : Trip true true (seeEnds ex (foes [0x70B] lo))
      (effs2 (k.seeTail hr hs h).tail) x r') : SeeMove r r' := by
    rcases t.opt with t | ⟨a, b, h1, h2, t⟩
    · exact draw q z t
    · have h2 : Struck _ a b := h2
      exact draw (core_struck h2 (end_core h1 q)) ((struck_cells h2).2.2.1.trans ((end_same h1).2.2.2.trans z)) t
  rcases t.opt with t | ⟨a, b, h1, h2, t⟩
  · exact hit1 q z t
  · have h2 : Struck _ a b := h2
    exact hit1 (core_struck h2 (end_core h1 q)) ((struck_cells h2).2.2.1.trans ((end_same h1).2.2.2.trans z)) t

theorem knows_see {ds : List UInt8} {s : Ram} (h : Knows (lastSee ds) s) : s 0x79E = 0 := by
  obtain ⟨y, hy, f⟩ := h
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 hy
  simpa [VS.mem] using f (0x79E, .set [0]) (List.mem_append_right _ List.mem_cons_self)

/-- **A frame of small Mario from normal control, with `$723`, `$755` and `$785`**, in any area. -/
theorem Area.SeeChecks.frame (S : A.SeeChecks k) (K : A.Checks k) (R : Runner k.lane N F) (hn : n < N) {c c' : Plan.Core} (he : Entry A.Between c)
    (h : Unjolted F n c.p.ram) (z6 : c.p.ram 0x756 = 0) (zE : c.p.ram 0x79E = 0) (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top) (hl : l + 3 < 0xFF00) {m : Nat}
    (t : Tick A.spec c m c') : SeeStill c.p.ram c'.p.ram ∨ SeeMove c.p.ram c'.p.ram := by
  have dk := k.dry _ he.ram.mem
  have kd : A.Kinds seeWatch stOpen (0xAEF6, lastSee k.downs) seeWait (k.seeHead S.cool S.hole) (seeEnds [] openMode) (k.seeTail S.rel S.see S.keeps) :=
    ⟨S.start, S.gate, S.head, S.tail, by decide, K.ext, K.low⟩
  have steer {c0 : Ram} (rd : Play.Ready c.p.ram c0) : Hale c0 ∧ c0 0x70B = 0 ∧ c0 0x0E = 8 ∧ Truck k.watch A.listEnd b s0 l c0 :=
    ⟨rd.drift.hale h.hale, (rd.keep _ (by decide)).trans h.size, (rd.keep _ (by decide)).trans h.engine, T.congr rd.load⟩
  have st : ∀ d ∈ stOpen, d.2.mem (c.p.ram d.1) = true := by
    simp only [stOpen, List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl | rfl) <;> simp [VS.mem, h.engine, h.timer, h.size, z6]
  have needs : Needs2 seeWait (k.seeHead S.cool S.hole) c.p.ram := by
    refine see_needs zE fun c0 L => Kit.needs_of (b := b + 3) (fun _ => trivial) (fun d y h4 h5 => ?_) hl
    have rd := L.ready
    obtain ⟨gc, zc, c8, Tc⟩ := steer rd
    obtain ⟨g', _, T'⟩ := moved_numbers gc zc (by rw [c8]; decide) Tc hl h4 h5 (.inl rfl)
    refine ⟨g', ?_, T'⟩
    have S : Steer c0 := ⟨zc, gc.firm.edge, gc.firm.shown, gc.firm.speed, gc.firm.falls⟩
    have P := paced_moved c8 (by rw [rd.keep _ (by decide)]; exact dk) S (Tc.world (by omega)) h4 h5.col (h5.same _ (by simp)) (.inl rfl) (v := y 0x57) (.inl rfl)
    have ex : Smb.Bound.Opening33.readX c0 = { Smb.Bound.Opening33.readX c.p.ram with v := c.p.ram 0x57 } := by rw [rd.drift.speeds, rd.keep _ (by decide)]
    rw [ex, rd.drift.pace] at P
    exact R.short hn (R.move hn (h.run _ (.inl rfl)) P)
  obtain ⟨_, x⟩ := kd.route he st needs fun s _ _ t => by
    obtain ⟨c0, d, y, z, rd, h4, h5, h6, ld⟩ := (see_head t).2
    obtain ⟨gc, zc, c8, Tc⟩ := steer rd
    obtain ⟨_, _, T'⟩ := moved_numbers gc zc (by rw [c8]; decide) Tc hl h4 h5 h6
    refine tail_needs hb k.room (fun m' hm a ha => ?_) (fun j hj => ?_) (T'.congr ld)
    · simp only [Area.Kit.seeTail, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (foes_holds _ a ha)))))
    · simp only [Area.Kit.seeTail, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨fun _ _ => struck_loads, fun _ _ => trivial⟩
      · exact ⟨fun _ _ => struck_loads, fun _ _ => trivial⟩
      · exact ⟨fun _ _ h => .inl fun a _ => by rw [h.1], fun _ _ => trivial⟩
      · exact ⟨fun _ _ h => .inl fun a ha => h.2 a (by revert a; decide), fun _ _ => trivial⟩
      · exact ⟨fun _ _ h => .inl fun a ha => h.2 a (by revert a; decide), fun _ _ => trivial⟩
      · exact ⟨fun _ _ h => .inl fun a ha => h.2 a (by revert a; decide), fun _ _ => trivial⟩
      · exact ⟨fun _ _ => struck_loads, fun _ _ => trivial⟩
      · exact ⟨fun _ _ h => h.1, k.stage⟩
  obtain ⟨_, e⟩ := x m c' t
  rcases e.ram.2 with t | ⟨s, kn, t1, t2⟩
  · obtain ⟨g, g1, g2⟩ := wait_less (gate_end t (by simp [Area.Kit.seeRest]))
    have q := waiting_quiet (locks_less g)
    exact .inl ⟨⟨⟨q.keep _ (by decide), q.drift⟩, (locks_same g).1, (locks_same g).2⟩, g1, g2⟩
  · exact .inr (see_tail (see_head t1).1 (knows_see kn) t2)
end

#print axioms Area.SeeChecks.frame
end Smb.Level.Play
