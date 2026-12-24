import Smb.Level.Play.SeeFrame
import Smb.Level.Play.SightEnd
import Smb.Level.Pipe.SizeFrame

/-!
# A frame of normal control at any size, with all that the scroll handler reads

`Area.SightChecks.frame`: in any area with these checks, from normal control, a frame that is not paused is `SightMove`. That is `SeeCore`, as for small Mario, and `Sighted`: behind the frame
`$755` is his distance from the screen's left edge, `$86` - `$71C`; or it is as it was, and then the frame counter `$09` is odd and `$79E` is not 0 (behind an injury he is drawn in every
other frame only). Nothing is asked of `$754`, `$756` or `$79E`. So `$755` is never older than one frame. A paused frame leaves all these cells alone (`SightStill`).
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.Opening33 (X)
open Smb.Level.Room (lower)

/-- `$755` behind a frame. -/
def Sighted (r r' : Ram) : Prop := r' 0x755 = r' 0x86 - r' 0x71C ∨ r' 0x755 = r 0x755 ∧ r' 9 &&& 1 = 1 ∧ r' 0x79E ≠ 0

/-- A frame from normal control that is not paused, at any size. -/
structure SightMove (r r' : Ram) : Prop extends SeeCore r r' where
  seen : Sighted r r'

/-- A paused frame. -/
structure SightStill (r r' : Ram) : Prop extends LockStill r r' where
  seen : r' 0x755 = r 0x755

/-- A frame of `SeeMove` is one. -/
theorem SeeMove.sight {r r' : Ram} (h : SeeMove r r') : SightMove r r' := ⟨h.toSeeCore, .inl h.seen⟩

/-- With no injury behind him he is drawn. -/
theorem SightMove.drawn {r r' : Ram} (h : SightMove r r') (z : r' 0x79E = 0) : r' 0x755 = r' 0x86 - r' 0x71C := h.seen.resolve_right fun k => k.2.2 z

theorem withMore_less {l : List UInt16} {m : Follow} {x y : Ram} (s : (withMore l m).Still x y) : m.Still x y ∧ ∀ a ∈ l, y a = x a :=
  ⟨⟨fun a ha => s.1 a (List.mem_append_right _ ha), s.2⟩, fun a ha => s.1 a (List.mem_append_left _ ha)⟩
theorem finer_all {A : Area} (l : List UInt16) : ∀ js : List (Station A), Finer (effs2 js) (effs2 (withAll l js))
  | [] => trivial
  | _ :: js => ⟨⟨rfl, fun _ _ h => h, fun _ _ h => (withMore_less h).1⟩, finer_all l js⟩
theorem easier_all {A : Area} (l : List UInt16) : ∀ js : List (Station A), Easier js (withAll l js)
  | [] => trivial
  | _ :: js => ⟨fun _ h => h, easier_all l js⟩

section
variable {A : Area} {s0 top : Nat} {k : A.Kit s0 top} {F : Nat → X → Nat → Prop} {N n b l : Nat} {r r' : Ram}
  {hc : A.casesOk coolHints 0x8100 0x8119 0xFC clockRanges (Room.lowerCases 0x785) = true} {hh : A.puts holeCells = true}
  {hr : A.puts relCells = true} {hd : A.DrawOk} {h : A.loadKeeps seeAll = true}

theorem sight_less {m : Follow} {x y : Ram} (s : (withMore [0x755] m).Still x y) : m.Still x y ∧ y 0x755 = x 0x755 := (withMore_less s).imp id fun h => h _ List.mem_cons_self

/-- The head: up to the enemies. -/
theorem sight_head (t : Trip false true sightWait (effs2 (k.sightHead hc hh)) r r') :
    (SeeCore r r' ∧ r' 0x755 = r 0x755) ∧ ∃ c d y z, Ready r c ∧ Stepped c d ∧ Near [] d y ∧ (z = y ∨ Push.Pushed y z) ∧ ∀ a ∈ loading.held, r' a = d a := by
  obtain ⟨a0, a, h1, h2, t⟩ := Trip.must t
  have h2 : a = a0 := h2
  subst h2
  obtain ⟨a1, b, h3, h4, t⟩ := t.goes
  obtain ⟨b1, c1, h5, h6, t⟩ := t.must
  obtain ⟨c, d, h7, h8, t⟩ := t.each
  obtain ⟨w1, s1⟩ := sight_less h1
  obtain ⟨w3, s3⟩ := sight_less h3
  obtain ⟨w5, s5⟩ := sight_less h5
  obtain ⟨w7, s7⟩ := sight_less h7
  have h4 : Cooled a1 b := h4
  have h6 : Counted b1 c1 := h6
  have h8 : Stepped c d := h8
  have L : LockReady r c := .of (w1.trans w3) h4 w5 h6 w7
  have s0 : c 0x755 = r 0x755 := by rw [s7, h6.2 _ (by decide), s5, h4.same _ (by decide) (by decide), s3, s1]
  have rest : r' 0x755 = d 0x755 := by
    refine Trip.inv (fun x => x 0x755 = d 0x755) (fun m hm x y s q => ?_) (fun e he x y s q => ?_) t rfl
    · simp only [withAll, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> exact (sight_less s).2.trans q
    · simp only [withAll, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact (k.aim_eff _ _ s _ (by decide)).trans q
      · exact ((k.sink_eff _ _ s).2.2 _ (by decide) (by decide)).trans q
      · have s : Push.Shoved x y := s
        exact (s.1 _ (by decide)).trans q
      · have s : Holed x y := s
        exact (s.1 _ (by decide)).trans q
  have t : Trip false true (lockHolds (moving [])) (effs2 (k.lockRest hh)) d r' := t.coarser (fun _ _ h => (sight_less h).1) (finer_all _ (k.lockRest hh))
  obtain ⟨y, z, h9, e5, hp, h10, e7⟩ := lock_rest (hh := hh) t
  have o {a : UInt16} (h1 : a < 0x800 := by decide) (h2 : inRanges moveRanges a = false := by decide) : d a = c a := h8.same a h1 h2
  obtain ⟨dr, ld, es, _⟩ := runs_end (by simp) h9 (hp.imp id Push.Shoved.pushed) h10
  have z3 : z 0x723 = y 0x723 := by
    rcases hp with rfl | p
    · rfl
    · exact p.1 _ (by decide)
  refine ⟨⟨⟨?_, ?_, c, d, y, z, L.ready, L.lock, L.side, s0, h8, h9, hp, dr, e5.2.trans o, e7.1⟩, rest.trans ((o (a := 0x755)).trans s0)⟩, c, d, y, z, L.ready, h8, h9, hp.imp id Push.Shoved.pushed, ld⟩
  · rw [es _ (by decide), o, L.count]
  · refine e7.2.imp (fun e => ?_) id
    rw [e, z3, e5.1, o, L.lock]

theorem sight_needs (W : ∀ c, LockReady r c → k.moveJ.need c ∧ ∀ d y, k.moveJ.eff c d → Near [] d y → k.aim.need y) : Needs2 sightWait (k.sightHead hc hh) r :=
  Needs2.finer (fun _ _ h => (sight_less h).1) (finer_all [0x755] (k.lockHead hc hh)) (easier_all [0x755] (k.lockHead hc hh)) (lock_needs (hc := hc) (hh := hh) W)

/-! ## The tail -/

theorem sight_end {ex : List UInt16} {x y : Ram} (s : (sightEnds ex).Still x y) (q : SeeCore r x) :
    SeeCore r y ∧ (∀ a ∈ ex, y a = x a) ∧ y 0x86 = x 0x86 ∧ y 0x71C = x 0x71C ∧ y 9 = x 9 := by
  obtain ⟨s, e⟩ := withMore_less s
  have f := foes_quiet (ends_less s)
  exact ⟨q.step f.drift (f.keep _ (by decide)) (ends_same s).1 (ends_same s).2, e, s.1 _ (by decide), s.1 _ (by decide), s.1 _ (by decide)⟩

theorem Sighted.same {x y : Ram} (q : Sighted r x) (o : ∀ a ∈ ([0x755, 0x86, 0x71C, 9, 0x79E] : List UInt16), y a = x a) : Sighted r y := by
  unfold Sighted
  rw [o 0x755 (by decide), o 0x86 (by decide), o 0x71C (by decide), o 9 (by decide), o 0x79E (by decide)]; exact q

theorem struck_five {vs : List UInt8} {x y : Ram} (s : Struck vs x y) : ∀ a ∈ ([0x755, 0x86, 0x71C, 9, 0x79E] : List UInt16), y a = x a := fun a ha =>
  s.2.2.2.2.1 a (by revert a; decide) (by revert a; decide) (by revert a; decide) (by revert a; decide)

theorem sight_tail {x : Ram} (q : SeeCore r x) (e : x 0x755 = r 0x755) (t : Trip true true (withMore [0x755] (lockEnds (foes [0x70B] []))) (effs2 (k.sightTail hr hd h)) x r') : SightMove r r' := by
  -- behind the draw
  have ends {x y : Ram} (q : SeeCore r x ∧ Sighted r x) (s : sightLast.Still x y) : SeeCore r y ∧ Sighted r y := by
    obtain ⟨c, e, e2, e3, e4⟩ := sight_end (ex := [0x755]) ⟨s.1, fun d hd => s.2 d (List.mem_cons_of_mem _ hd)⟩ q.1
    refine ⟨c, ?_⟩
    unfold Sighted
    rw [e _ List.mem_cons_self, e2, e3, e4]
    refine q.2.imp id fun k => ⟨k.1, k.2.1, ?_⟩
    rcases s.2 (0x79E, .set [8]) List.mem_cons_self with h | h
    · have h : y 0x79E = x 0x79E := h
      rw [h]; exact k.2.2
    · have h : y 0x79E = 8 := by simpa [VS.mem] using h
      rw [h]; decide
  have load {x : Ram} (q : SeeCore r x ∧ Sighted r x) (t : Trip true true sightLast (effs2 [(.must, k.sightLoad h, sightLast)]) x r') : SightMove r r' := by
    obtain ⟨a, b, h1, h2, t⟩ := t.must
    have q := ends q h1
    have h2 : ∀ i ∈ seeAll, b i = a i := h2.2
    obtain ⟨c, s⟩ := ends ⟨core_same q.1 fun i hi => h2 i (by revert i; decide), q.2.same fun i hi => h2 i (by revert i; decide)⟩ t.2
    exact ⟨c, s⟩
  have last {x : Ram} (q : SeeCore r x ∧ Sighted r x) (t : Trip true true sightLast (effs2 [(.opt, hitJoint A k.lim [0xB] k.hitB, sightLast), (.must, k.sightLoad h, sightLast)]) x r') : SightMove r r' := by
    rcases t.opt with t | ⟨a, b, h1, h2, t⟩
    · exact load q t
    · have q := ends q h1
      have h2 : Struck _ a b := h2
      exact load ⟨core_struck h2 q.1, q.2.same (struck_five h2)⟩ t
  have last2 {x : Ram} (q : SeeCore r x ∧ Sighted r x) (t : Trip true true sightLast
      (effs2 [(.opt, hitJoint A k.lim [9, 0xA, 0xB, 0xC] k.hitL, sightLast), (.opt, hitJoint A k.lim [0xB] k.hitB, sightLast), (.must, k.sightLoad h, sightLast)]) x r') : SightMove r r' := by
    rcases t.opt with t | ⟨a, b, h1, h2, t⟩
    · exact last q t
    · have q := ends q h1
      have h2 : Struck _ a b := h2
      exact last ⟨core_struck h2 q.1, q.2.same (struck_five h2)⟩ t
  -- in front of it
  have draw {m : Follow} {x : Ram} (st : ∀ {y}, m.Still x y → SeeCore r y ∧ y 0x755 = r 0x755) (t : Trip true true m (effs2 (k.sightTail hr hd h).tail.tail) x r') : SightMove r r' := by
    obtain ⟨a, b, h1, h2, t⟩ := t.each
    have h2 : b = a := h2.1
    subst h2
    obtain ⟨q, e⟩ := st h1
    obtain ⟨a, b, h1, h2, t⟩ := t.each
    obtain ⟨q, o, _⟩ := sight_end h1 q
    have e := (o 0x755 (by decide)).trans e
    have h2 : Related a b := h2
    have q := core_same q fun i hi => h2.2 i (by revert i; decide)
    have e := (h2.2 0x755 (by decide)).trans e
    have p : b 0x3AD = b 0x86 - b 0x71C := by rw [h2.1, h2.2 0x86 (by decide), h2.2 0x71C (by decide)]
    obtain ⟨u, v, h1, h2, t⟩ := t.each
    obtain ⟨q, o, e2, e3, _⟩ := sight_end h1 q
    have e := (o 0x755 (by decide)).trans e
    have p : u 0x3AD = u 0x86 - u 0x71C := by rw [o _ (by decide), e2, e3]; exact p
    have h2 : Drew u v := h2
    refine last2 ⟨core_same q fun i hi => h2.same i (by revert i; decide) (by revert i; decide), ?_⟩ t
    unfold Sighted
    rw [h2.same 0x86 (by decide) (by decide), h2.same 0x71C (by decide) (by decide), h2.same 9 (by decide) (by decide), h2.same 0x79E (by decide) (by decide)]
    exact h2.seen.imp (·.trans p) fun k => ⟨k.1.trans e, k.2⟩
  have stay {x : Ram} (q : SeeCore r x) (e : x 0x755 = r 0x755) {y : Ram} (s : (sightEnds [0x755]).Still x y) : SeeCore r y ∧ y 0x755 = r 0x755 := by
    obtain ⟨c, o, _⟩ := sight_end s q
    exact ⟨c, (o _ (by decide)).trans e⟩
  have hit {m : Follow} {x : Ram} (st : ∀ {y}, m.Still x y → SeeCore r y ∧ y 0x755 = r 0x755) (t : Trip true true m (effs2 (k.sightTail hr hd h).tail) x r') : SightMove r r' := by
    rcases t.opt with t | ⟨a, b, h1, h2, t⟩
    · exact draw st t
    · obtain ⟨q, e⟩ := st h1
      have h2 : Struck _ a b := h2
      exact draw (stay (core_struck h2 q) ((struck_five h2 _ (by decide)).trans e)) t
  have st0 {y : Ram} (s : (withMore [0x755] (lockEnds (foes [0x70B] []))).Still x y) : SeeCore r y ∧ y 0x755 = r 0x755 := by
    obtain ⟨s, o⟩ := sight_less s
    have f := foes_quiet (ends_less s)
    exact ⟨q.step f.drift (f.keep _ (by decide)) (ends_same s).1 (ends_same s).2, o.trans e⟩
  rcases t.opt with t | ⟨a, b, h1, h2, t⟩
  · exact hit st0 t
  · obtain ⟨q, e⟩ := st0 h1
    have h2 : Struck _ a b := h2
    exact hit (stay (core_struck h2 q) ((struck_five h2 _ (by decide)).trans e)) t

/-- **A frame from normal control with `$723`, `$755` and `$785`**, at any size, hurt before or not, in any area. -/
theorem Area.SightChecks.frame (S : A.SightChecks k) (K : A.Checks k) (R : Runner k.lane N F) (hn : n < N) {c c' : Plan.Core} (he : Entry A.Between c)
    (h : Unjolted F n c.p.ram) (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top) (hl : l + 3 < 0xFF00) {m : Nat}
    (t : Tick A.spec c m c') : SightStill c.p.ram c'.p.ram ∨ SightMove c.p.ram c'.p.ram := by
  have dk := k.dry _ he.ram.mem
  have kd : A.Kinds sightWatch st8 (0xAEF6, lastBack k.downs) sightWait (k.sightHead S.cool S.hole) (withMore [0x755] (lockEnds (foes [0x70B] []))) (k.sightTail S.rel S.draw S.keeps) :=
    ⟨S.start, S.gate, S.head, S.tail, by decide, K.ext, K.low⟩
  have steer {c0 : Ram} (rd : Play.Ready c.p.ram c0) : Hale c0 ∧ c0 0x70B = 0 ∧ c0 0x0E = 8 ∧ Truck k.watch A.listEnd b s0 l c0 :=
    ⟨rd.drift.hale h.hale, (rd.keep _ (by decide)).trans h.size, (rd.keep _ (by decide)).trans h.engine, T.congr rd.load⟩
  have st : ∀ d ∈ st8, d.2.mem (c.p.ram d.1) = true := by
    simp only [st8, List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl) <;> simp [VS.mem, h.engine, h.timer, h.size]
  have needs : Needs2 sightWait (k.sightHead S.cool S.hole) c.p.ram := by
    refine sight_needs fun c0 L => Kit.needs_of (b := b + 3) (fun _ => trivial) (fun d y h4 h5 => ?_) hl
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
    obtain ⟨c0, d, y, z, rd, h4, h5, h6, ld⟩ := (sight_head t).2
    obtain ⟨gc, zc, c8, Tc⟩ := steer rd
    obtain ⟨_, _, T'⟩ := moved_numbers gc zc (by rw [c8]; decide) Tc hl h4 h5 h6
    refine tail_needs hb k.room (fun m' hm a ha => ?_) (fun j hj => ?_) (T'.congr ld)
    · simp only [Area.Kit.sightTail, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (foes_holds _ a ha))))
    · simp only [Area.Kit.sightTail, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨fun _ _ => struck_loads, fun _ _ => trivial⟩
      · exact ⟨fun _ _ => struck_loads, fun _ _ => trivial⟩
      · exact ⟨fun _ _ h => .inl fun a _ => by rw [h.1], fun _ _ => trivial⟩
      · exact ⟨fun _ _ h => .inl fun a ha => h.2 a (by revert a; decide), fun _ _ => trivial⟩
      · exact ⟨fun _ _ h => .inl fun a ha => h.same a (by revert a; decide) (by revert a; decide), fun _ _ => trivial⟩
      · exact ⟨fun _ _ => struck_loads, fun _ _ => trivial⟩
      · exact ⟨fun _ _ => struck_loads, fun _ _ => trivial⟩
      · exact ⟨fun _ _ h => h.1, k.stage⟩
  obtain ⟨_, e⟩ := x m c' t
  rcases e.ram.2 with t | ⟨s, _, t1, t2⟩
  · obtain ⟨g, g1⟩ := sight_less (gate_end t (by simp [withAll]))
    have q := waiting_quiet (locks_less g)
    exact .inl ⟨⟨⟨q.keep _ (by decide), q.drift⟩, (locks_same g).1, (locks_same g).2⟩, g1⟩
  · obtain ⟨q, e⟩ := (sight_head t1).1
    exact .inr (sight_tail q e t2)
end

#print axioms Area.SightChecks.frame
end Smb.Level.Play
