import Smb.Level.Play.LockKit
import Smb.Level.Play.OneMove

/-!
# A frame of normal control, with `$723` and `$785`

`Area.LockChecks.frame`: in any area with these checks, at any size, a frame from normal control that is not paused is `LockMove`: `OneMove` (`LockMove.one`), `$723` is as it was, and `$785`
goes down by one in front of his routine and is `$10` behind a push. In a paused frame both cells stay. `$723` has one exception: if he ends the frame below the screen (`$B5` ≥ 2), it can
have been set to 1 (`PlayerHole`).

The timers' loop only runs while the master timer `$747` is 0 or 1. In normal control it is 0; while he is hurt or grows it is not, and `$785` stands still. `SideTimer` says so, so that
`LockMove` is right for such a frame too; `frame` is only proved from normal control.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.Opening33 (X)
open Smb.Level.Room (lower)

/-- `$785` in front of his routine: one less, if the master timer `$747` lets the timers run. -/
def SideTimer (r c : Ram) : Prop := r 0x747 ≤ 1 ∧ c 0x785 = lower (r 0x785) ∨ 2 ≤ r 0x747 ∧ c 0x785 = r 0x785

/-- A frame that is not paused, as `OneMove`: his routine starts in `c` and ends in `d`; the push finds `y` and leaves `z`. -/
structure LockMove (r r' : Ram) : Prop where
  count : r' 9 = r 9 + 1
  lock : r' 0x723 = r 0x723 ∨ r' 0x723 = 1 ∧ 2 ≤ r' 0xB5
  run : ∃ c d y z, Ready r c ∧ c 0x723 = r 0x723 ∧ SideTimer r c ∧ Stepped c d ∧ Near [] d y ∧ y 0x785 = c 0x785 ∧ (z = y ∨ Push.Shoved y z) ∧ Drift z r' ∧ r' 0x785 = z 0x785

theorem LockMove.one {r r' : Ram} (h : LockMove r r') : OneMove r r' := by
  obtain ⟨c, d, y, z, h1, _, _, h2, h3, _, h4, h5, _⟩ := h.run
  exact ⟨h.count, c, d, y, z, h1, h2, h3, h4.imp id (·.pushed), h5⟩

/-- A paused frame. -/
structure LockStill (r r' : Ram) : Prop where
  still : NoMove r r'
  lock : r' 0x723 = r 0x723
  side : r' 0x785 = r 0x785

section
variable {A : Area} {s0 top : Nat} {k : A.Kit s0 top} {F : Nat → X → Nat → Prop} {N n b l : Nat} {r r' : Ram}
  {hc : A.casesOk coolHints 0x8100 0x8119 0xFC clockRanges (Room.lowerCases 0x785) = true} {hh : A.puts holeCells = true} {h : A.loadKeeps (0x723 :: 0x785 :: 0xB5 :: loadAll) = true}

theorem locks_less {m : Follow} (s : (lockHolds m).Still r r') : m.Still r r' := ⟨fun a ha => s.1 a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)), s.2⟩
theorem locks_same {m : Follow} (s : (lockHolds m).Still r r') : r' 0x723 = r 0x723 ∧ r' 0x785 = r 0x785 := ⟨s.1 _ List.mem_cons_self, s.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- The two cells stay. -/
def Locks (x y : Ram) : Prop := y 0x723 = x 0x723 ∧ y 0x785 = x 0x785
theorem ends_less {m : Follow} (s : (lockEnds m).Still r r') : m.Still r r' := ⟨fun a ha => s.1 a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))), s.2⟩
theorem ends_same {m : Follow} (s : (lockEnds m).Still r r') : Locks r r' ∧ r' 0xB5 = r 0xB5 :=
  ⟨⟨s.1 _ List.mem_cons_self, s.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩, s.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

/-- From the push on: `$723` can be set below the screen. -/
def Out (x y : Ram) : Prop := y 0x785 = x 0x785 ∧ (y 0x723 = x 0x723 ∨ y 0x723 = 1 ∧ 2 ≤ y 0xB5)
theorem Locks.out {x y : Ram} (s : Locks x y) : Out x y := ⟨s.2, .inl s.1⟩
theorem Out.trans {x y z : Ram} (a : Out x y) (b : Locks y z) (c : z 0xB5 = y 0xB5) : Out x z := ⟨b.2.trans a.1, a.2.imp b.1.trans fun h => ⟨b.1.trans h.1, by rw [c]; exact h.2⟩⟩

theorem Locks.trans {x y z : Ram} (a : Locks x y) (b : Locks y z) : Locks x z := ⟨b.1.trans a.1, b.2.trans a.2⟩

theorem cooled_ready {x y : Ram} (s : Cooled x y) : Ready x y ∧ y 9 = x 9 ∧ y 0x747 = x 0x747 := by
  have o {l : List UInt16} (hl : l.all (fun a => decide (a < 0x800) && !inRanges clockRanges a) = true) : ∀ a ∈ l, y a = x a := fun a ha => by
    have := List.all_eq_true.1 hl a ha
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact s.same a this.1 this.2
  exact ⟨⟨.of_same (o (by decide)), o (by decide), o (by decide)⟩, s.same _ (by decide) (by decide), s.same _ (by decide) (by decide)⟩

/-- Up to his routine. -/
structure LockReady (r c : Ram) : Prop where
  ready : Ready r c
  count : c 9 = r 9 + 1
  master : c 0x747 = r 0x747
  lock : c 0x723 = r 0x723
  side : c 0x785 = lower (r 0x785)

theorem LockReady.of {a b b' c' c : Ram} (h1 : (lockHolds waiting).Still r a) (h2 : Cooled a b) (h3 : (lockHolds waiting).Still b b') (h4 : Counted b' c')
    (h5 : (lockHolds waiting).Still c' c) : LockReady r c := by
  obtain ⟨g1, g2, g3⟩ := cooled_ready h2
  obtain ⟨g4, g5⟩ := ready_inc (locks_less h3) h4 (locks_less h5)
  have e1 := locks_same h1; have e3 := locks_same h3; have e5 := locks_same h5
  refine ⟨((Ready.of_quiet (locks_less h1)).trans g1).trans g4, ?_, ?_, ?_, ?_⟩
  · rw [(locks_less h5).1 9 (by decide), h4.1, (locks_less h3).1 9 (by decide), g2, (locks_less h1).1 9 (by decide)]
  · rw [g5, g3, (locks_less h1).1 0x747 (by decide)]
  · rw [e5.1, h4.2 _ (by decide), e3.1, h2.same _ (by decide) (by decide), e1.1]
  · rw [e5.2, h4.2 _ (by decide), e3.2, h2.timer, e1.2]

/-- The stations of `lockHead` behind his routine. -/
def Area.Kit.lockRest (k : A.Kit s0 top) (hh : A.puts holeCells = true) : List (Station A) :=
  [(.opt, k.aim, lockHolds (moving [])), (.opt, k.sink, lockHolds (moving [])), (.opt, shoveJoint A k.lim k.push, lockHolds (pushed [])), (.opt, holeJoint A k.lim hh, lockEnds (pushed []))]

/-- From his routine up to the enemies. -/
theorem lock_rest {d : Ram} (t : Trip false true (lockHolds (moving [])) (effs2 (k.lockRest hh)) d r') :
    ∃ y z, Near [] d y ∧ Locks d y ∧ (z = y ∨ Push.Shoved y z) ∧ (moving []).Still z r' ∧ Out z r' := by
  have go {x y : Ram} (s : (lockHolds (moving [])).Still x y) : Near [] x y ∧ Locks x y := ⟨moving_near (locks_less s), locks_same s⟩
  have hole {x : Ram} (t : Trip false true (lockHolds (moving [])) [(.opt, Holed, lockEnds (pushed []))] x r') : (moving []).Still x r' ∧ Out x r' := by
    rcases t.opt with t | ⟨y, z, g1, g2, t⟩
    · exact ⟨locks_less t.2, Locks.out (locks_same t.2)⟩
    · have q : (moving []).Still y z := ⟨fun a ha => g2.1 a (by revert a; decide), fun d hd => .inl (g2.1 d.1 (by revert d; decide))⟩
      have e := g2.1 0x785 (by decide)
      have b := g2.1 0xB5 (by decide)
      obtain ⟨l1, l2⟩ := ends_same t.2
      refine ⟨((locks_less g1).trans q).trans (ends_less t.2), Out.trans ⟨e.trans (locks_same g1).2, ?_⟩ l1 l2⟩
      exact g2.2.imp (·.trans (locks_same g1).1) fun h => ⟨h.1, by rw [b]; exact h.2⟩
  have last1 {x : Ram} (q : Near [] d x ∧ Locks d x) (t : Trip false true (lockHolds (moving [])) [(.opt, Push.Shoved, lockHolds (pushed [])), (.opt, Holed, lockEnds (pushed []))] x r') :
      ∃ y z, Near [] d y ∧ Locks d y ∧ (z = y ∨ Push.Shoved y z) ∧ (moving []).Still z r' ∧ Out z r' := by
    rcases t.opt with t | ⟨y, z, g1, g2, t⟩
    · exact ⟨x, x, q.1, q.2, .inl rfl, hole t⟩
    · exact ⟨y, z, q.1.trans (go g1).1, q.2.trans (go g1).2, .inr g2, hole t⟩
  have last2 {x : Ram} (q : Near [] d x ∧ Locks d x) (t : Trip false true (lockHolds (moving [])) [(.opt, k.sink.eff, lockHolds (moving [])), (.opt, Push.Shoved, lockHolds (pushed [])), (.opt, Holed, lockEnds (pushed []))] x r') :
      ∃ y z, Near [] d y ∧ Locks d y ∧ (z = y ∨ Push.Shoved y z) ∧ (moving []).Still z r' ∧ Out z r' := by
    rcases t.opt with t | ⟨y, z, g1, g2, t⟩
    · exact last1 q t
    · have g2 := k.sink_eff _ _ g2
      exact last1 ⟨(q.1.trans (go g1).1).trans (sunk_near (by simp) g2), (q.2.trans (go g1).2).trans ⟨g2.2.2 _ (by decide) (by decide), g2.2.2 _ (by decide) (by decide)⟩⟩ t
  rcases t.opt with t | ⟨y, z, g1, g2, t⟩
  · exact last2 ⟨moving_near (.refl _ _), rfl, rfl⟩ t
  · have g2 := k.aim_eff _ _ g2
    exact last2 ⟨(go g1).1.trans (footed_near (by simp) g2), (go g1).2.trans ⟨g2 _ (by decide), g2 _ (by decide)⟩⟩ t

/-- The head: up to the enemies. -/
theorem lock_head (t : Trip false true (lockHolds waiting) (effs2 (k.lockHead hc hh)) r r') :
    ∃ c d y z, LockReady r c ∧ Stepped c d ∧ Near [] d y ∧ Locks d y ∧ (z = y ∨ Push.Shoved y z) ∧ (moving []).Still z r' ∧ Out z r' := by
  obtain ⟨a0, a, h1, h2, t⟩ := Trip.must t
  have h2 : a = a0 := h2
  subst h2
  obtain ⟨a1, b, h3, h4, t⟩ := t.goes
  obtain ⟨b1, c1, h5, h6, t⟩ := t.must
  obtain ⟨c, d, h7, h8, t⟩ := t.each
  have L : LockReady r c := .of (h1.trans h3) h4 h5 h6 h7
  obtain ⟨y, z, g⟩ := lock_rest (hh := hh) t
  exact ⟨c, d, y, z, L, h8, g⟩

/-- The needs from the end of his routine on. -/
theorem rest_needs {d : Ram} (n : ∀ y, Near [] d y → k.aim.need y) : Needs2 (lockHolds (moving [])) (k.lockRest hh) d := by
  have hole {m : Follow} {x : Ram} : Needs2 m [(.opt, holeJoint A k.lim hh, lockEnds (pushed []))] x := .cons (fun _ => trivial) fun _ _ => ⟨trivial, fun _ _ => trivial⟩
  have push1 {x : Ram} : Needs2 (lockHolds (moving [])) [(.opt, shoveJoint A k.lim k.push, lockHolds (pushed [])), (.opt, holeJoint A k.lim hh, lockEnds (pushed []))] x :=
    .cons (fun _ => hole) fun _ _ => ⟨trivial, fun _ _ => hole⟩
  have push {x : Ram} : Needs2 (lockHolds (moving [])) [(.opt, k.sink, lockHolds (moving [])), (.opt, shoveJoint A k.lim k.push, lockHolds (pushed [])), (.opt, holeJoint A k.lim hh, lockEnds (pushed []))] x :=
    .cons (fun _ => push1) fun _ _ => ⟨k.sink_free _, fun _ _ => push1⟩
  exact Needs2.cons (fun _ => push) fun y h9 => ⟨n y (moving_near (locks_less h9)), fun _ _ => push⟩

/-- The needs of the head, from those of his routine. -/
theorem lock_needs (W : ∀ c, LockReady r c → k.moveJ.need c ∧ ∀ d y, k.moveJ.eff c d → Near [] d y → k.aim.need y) : Needs2 (lockHolds waiting) (k.lockHead hc hh) r := by
  refine Needs2.cons (fun h => nomatch h) fun a0 h1 => ⟨trivial, fun a h2 => ?_⟩
  have h2 : a = a0 := h2
  subst h2
  refine Needs2.cons (fun h => nomatch h) fun a1 h3 => ⟨trivial, fun b h4 => ?_⟩
  refine Needs2.cons (fun h => nomatch h) fun b1 h5 => ⟨trivial, fun c1 h6 => ?_⟩
  refine Needs2.cons (fun h => nomatch h) fun c h7 => ?_
  obtain ⟨n1, n2⟩ := W c (.of (h1.trans h3) h4 h5 h6 h7)
  exact ⟨n1, fun d h8 => rest_needs (hh := hh) fun y => n2 d y h8⟩

/-- The tail: the enemies and the loader leave him and the two cells alone. -/
theorem LockMove.tail {x : Ram} (q : LockMove r x) (t : Trip true true (lockEnds (foes [0x70B] [])) (effs2 (k.lockTail h)) x r') : LockMove r r' := by
  have step {x y : Ram} (q : LockMove r x) (d : Drift x y) (e : y 9 = x 9) (s : Locks x y) (b : y 0xB5 = x 0xB5) : LockMove r y := by
    obtain ⟨c, d', u, z, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := q.run
    exact ⟨e.trans q.count, q.lock.imp s.1.trans fun h => ⟨s.1.trans h.1, by rw [b]; exact h.2⟩, c, d', u, z, h1, h2, h3, h4, h5, h6, h7, h8.trans d, s.2.trans h9⟩
  refine Trip.inv (LockMove r) (fun m hm x y s q => ?_) (fun e he x y s q => ?_) t q
  · simp only [Area.Kit.lockTail, effs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> exact step q (foes_quiet (ends_less s)).drift ((foes_quiet (ends_less s)).keep _ (by decide)) (ends_same s).1 (ends_same s).2
  · simp only [Area.Kit.lockTail, effs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · have s : Struck _ x y := s
      have o := s.2.2.2.2.1
      exact step q (struck s).1 ((struck s).2.2.2.2 _ (by decide)) ⟨o _ (by decide) (by decide) (by decide) (by decide), o _ (by decide) (by decide) (by decide) (by decide)⟩ (o _ (by decide) (by decide) (by decide) (by decide))
    · have s : Struck _ x y := s
      have o := s.2.2.2.2.1
      exact step q (struck s).1 ((struck s).2.2.2.2 _ (by decide)) ⟨o _ (by decide) (by decide) (by decide) (by decide), o _ (by decide) (by decide) (by decide) (by decide)⟩ (o _ (by decide) (by decide) (by decide) (by decide))
    · have s : ∀ a ∈ (0x723 : UInt16) :: 0x785 :: 0xB5 :: loadAll, y a = x a := s.2
      exact step q (.of_same fun a ha => s a (by revert a; decide)) (s _ (by decide)) ⟨s _ (by decide), s _ (by decide)⟩ (s _ (by decide))

/-- **A frame from normal control with `$723` and `$785`**, at any size, in any area. -/
theorem Area.LockChecks.frame (S : A.LockChecks k) (K : A.Checks k) (R : Runner k.lane N F) (hn : n < N) {c c' : Plan.Core} (he : Entry A.Between c)
    (h : Unjolted F n c.p.ram) (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top) (hl : l + 3 < 0xFF00) {m : Nat}
    (t : Tick A.spec c m c') : LockStill c.p.ram c'.p.ram ∨ LockMove c.p.ram c'.p.ram := by
  have dk := k.dry _ he.ram.mem
  have kd : A.Kinds lockCells st8 (0xAEF6, lastBack k.downs) (lockHolds waiting) (k.lockHead S.cool S.hole) (lockEnds (foes [0x70B] [])) (k.lockTail S.keeps) :=
    ⟨S.start, S.gate, S.head, S.tail, by decide, K.ext, K.low⟩
  have steer {c0 : Ram} (rd : Play.Ready c.p.ram c0) : Hale c0 ∧ c0 0x70B = 0 ∧ c0 0x0E = 8 ∧ Truck k.watch A.listEnd b s0 l c0 :=
    ⟨rd.drift.hale h.hale, (rd.keep _ (by decide)).trans h.size, (rd.keep _ (by decide)).trans h.engine, T.congr rd.load⟩
  have st : ∀ d ∈ st8, d.2.mem (c.p.ram d.1) = true := by
    simp only [st8, List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl) <;> simp [VS.mem, h.engine, h.timer, h.size]
  have needs : Needs2 (lockHolds waiting) (k.lockHead S.cool S.hole) c.p.ram := by
    refine lock_needs fun c0 L => Kit.needs_of (b := b + 3) (fun _ => trivial) (fun d y h4 h5 => ?_) hl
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
    obtain ⟨c0, d, y, z, L, h4, h5, _, h6, h7, _⟩ := lock_head t
    obtain ⟨gc, zc, c8, Tc⟩ := steer L.ready
    have h6 := h6.imp id Push.Shoved.pushed
    obtain ⟨_, _, T'⟩ := moved_numbers gc zc (by rw [c8]; decide) Tc hl h4 h5 h6
    have Ts := T'.congr (runs_end (by simp) h5 h6 h7).2.1
    refine tail_needs hb k.room (fun m' hm a ha => ?_) (fun j hj => ?_) Ts
    · simp only [Area.Kit.lockTail, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (foes_holds _ a ha)))
    · simp only [Area.Kit.lockTail, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · exact ⟨fun _ _ => struck_loads, fun _ _ => trivial⟩
      · exact ⟨fun _ _ => struck_loads, fun _ _ => trivial⟩
      · exact ⟨fun _ _ h => h.1, k.stage⟩
  obtain ⟨_, e⟩ := x m c' t
  rcases e.ram.2 with t | ⟨s, _, t1, t2⟩
  · have g := gate_end t (by simp)
    have q := waiting_quiet (locks_less g)
    exact .inl ⟨⟨q.keep _ (by decide), q.drift⟩, (locks_same g).1, (locks_same g).2⟩
  · obtain ⟨c0, d, y, z, L, h4, h5, e5, h6, h7, e7⟩ := lock_head t1
    have o {a : UInt16} (h1 : a < 0x800 := by decide) (h2 : inRanges moveRanges a = false := by decide) : d a = c0 a := h4.same a h1 h2
    obtain ⟨dr, _, es, _⟩ := runs_end (by simp) h5 (h6.imp id Push.Shoved.pushed) h7
    have z3 : z 0x723 = y 0x723 := by
      rcases h6 with rfl | p
      · rfl
      · exact p.1 _ (by decide)
    refine .inr (LockMove.tail ⟨?_, ?_, c0, d, y, z, L.ready, L.lock, .inl ⟨by rw [h.timer]; decide, L.side⟩, h4, h5, e5.2.trans o, h6, dr, e7.1⟩ t2)
    · rw [es _ (by decide), o, L.count]
    · refine e7.2.imp (fun e => ?_) id
      rw [e, z3, e5.1, o, L.lock]
end

#print axioms Area.LockChecks.frame
end Smb.Level.Play
