import Smb.Bound.SweepDrop00
import Smb.Bound.SweepDrop01
import Smb.Bound.SweepDrop50
import Smb.Bound.SweepDrop51
import Smb.Bound.SweepDropRuns
import Smb.Bound.SweepDropFrame
import Smb.Level.Surface.Over

/-!
# A death in the bonus room

`Fallout`: the handler run in which `PlayerLoseLife` takes a life in the room. `drop_leg` is everything from there to the next normal control, at
least 155 charges later: at page 0, or at the other player's halfway page. It has the end of the game in it too. As `Fell` and `Over`, which are for the
surface.
-/
namespace Smb.Level.Surface
open Smb.Bound.Sweep Smb.Plan Smb.Hardware Smb.Abs Smb.Mach Smb.Sim Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Pipe

/-- Play in the bonus room in which the next handler run takes a life, and the time is not up. -/
structure Fallout (c : Plan.Core) : Prop where
  entry : Entry Drop.held.Between c
  engine : c.p.ram 0x0E = 6
  up : c.p.ram 0x759 = 0

/-- The last life is lost in the room: mode 3, task 0. -/
structure RoomOver (v p : UInt8) (c : Plan.Core) : Prop where
  code : Code cart c.p
  fits : Fits (entry (Drop.doneG v p)) c.p
  aligned : Aligned c
  bufs : Committed.Committed 52 33 c.p.ram

private theorem held_spec : Drop.held.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
private theorem downed_spec : Drop.downed.spec = pipeSpec := spec_pipe (by native_decide) (by native_decide) rfl
private theorem held_limits : Drop.held.limitsOk = true := by native_decide
private theorem held_ext : Drop.held.ext.size = 0 := by native_decide
private theorem shut_spec : Drop.shut.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
private theorem held_sets : ([(0x757, .set [0]), (0x71A, .set [0]), (0x1FD, .set [0xA5]), (0x760, .set [0]), (0x75F, .set [0]), (0x75C, .set [0]), (0x762, .set [0, 5]),
    (0x77A, .set [0, 1])] : Cells).all (fun d => (gAt Drop.held.G d.1).sub d.2) = true := by native_decide
private theorem down_size : ([0, 5] : List UInt8).all (fun v => ([0, 1] : List UInt8).all fun p =>
    decide ((paint Drop.downed.G (downCase v (.set [0]) p ++ Smb.Bound.Sweep.downCells)).size ≤ 0x800)) = true := by native_decide
private theorem done_task : ([0, 5] : List UInt8).all (fun v => ([0, 1] : List UInt8).all fun p => eqByte (entry (Drop.doneG v p)).g 0x772 0) = true := by
  native_decide
private theorem lost_task : ([0, 5] : List UInt8).all (fun a => ([0, 5] : List UInt8).all fun b => eqByte (entry (lostG a b)).g 0x772 0) = true := by native_decide

section
attribute [local irreducible] Drop.held Drop.downed

private theorem Fallout.set {c : Plan.Core} (h : Fallout c) {d : UInt16 × VS} (hd : d ∈ ([(0x757, .set [0]), (0x71A, .set [0]), (0x1FD, .set [0xA5]), (0x760, .set [0]),
    (0x75F, .set [0]), (0x75C, .set [0]), (0x762, .set [0, 5]), (0x77A, .set [0, 1])] : Cells)) : d.2.mem (c.p.ram d.1) = true :=
  VS.sub_sound (List.all_eq_true.1 held_sets d hd) (h.entry.ram.mem.glob d.1)

theorem Fallout.half {c : Plan.Core} (h : Fallout c) : c.p.ram 0x762 = 0 ∨ c.p.ram 0x762 = 5 := by
  simpa [VS.mem] using h.set (d := (0x762, .set [0, 5])) (by simp)
theorem Fallout.players {c : Plan.Core} (h : Fallout c) : c.p.ram 0x77A = 0 ∨ c.p.ram 0x77A = 1 := by
  simpa [VS.mem] using h.set (d := (0x77A, .set [0, 1])) (by simp)

/-- One handler run from `Fallout`, by the masks. -/
private theorem drop_marks {c : Plan.Core} (h : Fallout c) :
    let v := c.p.ram 0x762; let p := c.p.ram 0x77A
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → ∃ m, Drop.downEnd v p m = true ∧ Code cart d.p ∧ Fits (entry m.node.g) d.p ∧ Aligned d := by
  intro v p
  have e := h.entry
  have one' {a : UInt16} {v : UInt8} (hd : ((a, .set [v]) : UInt16 × VS) ∈ ([(0x757, .set [0]), (0x71A, .set [0]), (0x1FD, .set [0xA5]), (0x760, .set [0]),
    (0x75F, .set [0]), (0x75C, .set [0]), (0x762, .set [0, 5]), (0x77A, .set [0, 1])] : Cells)) : c.p.ram a = v := by simpa [VS.mem] using h.set hd
  have a5 : c.p.ram 0x1FD = 0xA5 := one' (by simp)
  have t0 : c.p.ram 0x757 = 0 := one' (by simp)
  have page : c.p.ram 0x71A = 0 := one' (by simp)
  have q : pipeSpec.out c.p.ram = false := by
    have l : Drop.held.spec.out c.p.ram = false := e.ram.mem.quiet held_limits
    rw [held_spec] at l
    show (leftRam c.p.ram || pipeRam c.p.ram) = false
    rw [Bool.or_eq_false_iff]
    exact ⟨l, by simp [pipeRam, h.engine]⟩
  have start : Enter c := ⟨e.pc, e.sp, e.bad, e.i, e.code, e.frame.ctrl, by rw [e.flags, a5]; decide, q⟩
  have hv : v ∈ ([0, 5] : List UInt8) := by simpa using h.half
  have hp : p ∈ ([0, 1] : List UInt8) := by simpa using h.players
  have chk := List.all_eq_true.1 (List.all_eq_true.1 Drop.down_ok v hv) p hp
  have size := of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 down_size v hv) p hp)
  have run := in_pieces (R := fun m => Drop.downEnd v p m = true) (U := fun u => u ∈ parts (Drop.downNode v p)) (fuel := 60000) (ord := dying)
    start (fun d b => ?_) fun u hu => sweeps_check (List.all_eq_true.1 chk u hu)
  · exact ⟨run.1, fun n d t => by obtain ⟨m, a, _, b, f, g⟩ := run.2 n d t; exact ⟨m, a, b, f, g⟩⟩
  have r := b.ram
  have mem6 : Drop.downed.Mem c.p.ram := by
    have := muted_mem (e := [6]) e.ram.mem (by rw [h.engine]; decide)
    unfold Drop.downed; exact this
  have ready := Area.start Drop.downed_start b.here b.flags (by rw [r]; exact e.ram.two) (by rw [r]; exact mem6)
  rw [downed_spec] at ready
  refine (Reach.of_thru ready).bind fun s R => ?_
  have keep (a : UInt16) (ha : a ∈ saved ++ [0x0E, 0x757, 0x77A, 0x762, 0x759]) : s.p.ram a = c.p.ram a := by rw [R.same a ha, r]
  have mem : Drop.downed.Mem s.p.ram := R.mem
  have sets : ([(0x71A, .set [0]), (0x760, .set [0]), (0x75F, .set [0]), (0x75C, .set [0])] : Cells).all (fun d => (gAt Drop.downed.G d.1).sub d.2) = true := by
    native_decide
  have one {x v : UInt8} (e : x = v) : (VS.set [v]).mem x = true := by simp [VS.mem, e]
  have of {d : UInt16 × VS} (hd : d ∈ ([(0x71A, .set [0]), (0x760, .set [0]), (0x75F, .set [0]), (0x75C, .set [0])] : Cells)) : d.2.mem (s.p.ram d.1) = true :=
    VS.sub_sound (List.all_eq_true.1 sets d hd) (mem.glob d.1)
  have known : ∀ a, (gAt (paint Drop.downed.G (downCase v (.set [0]) p ++ Smb.Bound.Sweep.downCells)) a).mem (s.p.ram a) = true := fun a => by
    refine paint_mem (fun t ht => ?_) fun _ => mem.glob a
    rcases List.mem_append.1 ht with ht | ht
    · simp only [downCase, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht
      rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact one (keep _ (by decide))
      · exact of (d := (0x71A, .set [0])) (by simp)
      · exact one (keep _ (by decide))
    · simp only [Smb.Bound.Sweep.downCells, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht
      rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact one ((keep _ (by decide)).trans a5)
      · exact one ((keep _ (by decide)).trans e.frame.saved.2.1)
      · exact one ((keep _ (by decide)).trans e.frame.saved.2.2)
      · exact one ((keep _ (by decide)).trans h.engine)
      · exact one ((keep _ (by decide)).trans t0)
      · exact one R.empty
      · exact one R.first
      · exact of (d := (0x760, .set [0])) (by simp)
      · exact of (d := (0x75F, .set [0])) (by simp)
      · exact of (d := (0x75C, .set [0])) (by simp)
      · exact one ((keep _ (by decide)).trans h.up)
  refine (hear Drop.downed_hear (by unfold Drop.downed; rfl) (by unfold Drop.downed; rfl) R.here R.flags R.empty R.first mem).mono fun x H => ⟨H.here.code, ?_⟩
  exact parts_fit (H.fits size known)

/-- The same run under the area's condition. -/
private theorem drop_frame {c : Plan.Core} (h : Fallout c) {n : Nat} {d : Plan.Core} (t : Tick oneOne c n d) :
    n = 1 ∧ (Entry Drop.shut.Off d ∨ (Entry Drop.held.Between d ∧ ∀ a ∈ ([0x0E, 0x759, 0x762, 0x77A] : List UInt16), d.p.ram a = c.p.ram a)) := by
  rw [← shut_spec] at t
  have e' : Entry Drop.shut.Between c := { h.entry with ram := ⟨⟨h.entry.ram.mem.base, h.entry.ram.mem.glob, h.entry.ram.mem.rel⟩, h.entry.ram.two, h.entry.ram.decimal⟩ }
  obtain ⟨one, e⟩ := (Area.handler (js := []) Drop.drop_begin Drop.drop_frame (fun i hi => absurd hi (by rw [show Drop.shut.ext = Drop.held.ext from rfl, held_ext]; omega)) (c := c) e'
    (fun x hx => by rw [List.mem_singleton.1 hx]; simp [VS.mem, h.engine]) (Area.no_exit rfl c) trivial).2 n d t
  refine ⟨one, ?_⟩
  rcases e.ram with ⟨b, s⟩ | o
  · exact .inr ⟨{ e with ram := ⟨⟨b.mem.base, b.mem.glob, b.mem.rel⟩, b.two, b.decimal⟩ }, fun a ha => s.1 a (by revert a; decide)⟩
  · exact .inl { e with ram := o }

/-- **The frame of the death.** -/
theorem drop_run {v p : UInt8} {c : Plan.Core} (h : Fallout c) (ev : c.p.ram 0x762 = v) (ep : c.p.ram 0x77A = p) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d →
      n = 1 ∧ ((∃ x ∈ halves v true p, Lost x.1 x.2 d) ∨ RoomOver v p d ∨ (Fallout d ∧ d.p.ram 0x762 = v ∧ d.p.ram 0x77A = p)) := by
  subst ev ep
  obtain ⟨safe, step⟩ := drop_marks h
  refine ⟨safe, fun n d t => ?_⟩
  obtain ⟨one, fr⟩ := drop_frame h t
  refine ⟨one, ?_⟩
  obtain ⟨m, hm, code, fit, al⟩ := step n d t
  have hv : c.p.ram 0x762 ∈ ([0, 5] : List UInt8) := by simpa using h.half
  have hp : c.p.ram 0x77A ∈ ([0, 1] : List UInt8) := by simpa using h.players
  have off (z : d.p.ram 0x772 = 0) : Committed.Committed 52 33 d.p.ram := by
    rcases fr with o | ⟨b, _⟩
    · exact o.ram.late.bufs
    · exact absurd (b.ram.mem.base.2.1.symm.trans z) (by decide)
  simp only [Drop.downEnd, Bool.or_eq_true] at hm
  rcases hm with (r | r) | r
  · obtain ⟨x, hx, s⟩ := List.any_eq_true.1 r
    have g := fit.mono s
    have hs := halves_mem h.half hx
    exact .inl ⟨x, hx, code, al, g, off (g.byte (List.all_eq_true.1 (List.all_eq_true.1 lost_task _ (by simpa using hs.1)) _ (by simpa using hs.2)))⟩
  · have g := fit.mono r
    exact .inr (.inl ⟨code, g, al, off (g.byte (List.all_eq_true.1 (List.all_eq_true.1 done_task _ hv) _ hp))⟩)
  · have task : d.p.ram 0x772 = 3 := fit.byte r
    rcases fr with o | ⟨b, s⟩
    · exact absurd (o.ram.late.task.symm.trans task) (by decide)
    · exact .inr (.inr ⟨⟨b, (s _ (by decide)).trans h.engine, (s _ (by decide)).trans h.up⟩, s _ (by decide), s _ (by decide)⟩)
end

/-! ## After the last life -/

/-- The screens of the game over, with what the room has left behind. -/
def GameOver (v : UInt8) (c : Plan.Core) : Prop := Code cart c.p ∧ ∃ r ∈ Drop.overs v, Fits r c.p

private theorem drop_screens {v : UInt8} (hv : v = 0 ∨ v = 5) : (Drop.screens v).all (overOk (Drop.overs v)) = true := by
  rcases hv with rfl | rfl
  · exact Over.join Drop.screens00 Drop.screens01
  · exact Over.join Drop.screens50 Drop.screens51

private theorem closing_run {v : UInt8} (hv : v = 0 ∨ v = 5) {c : Plan.Core} (h : GameOver v c) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → GameOver v d ∨ Ended v d ∨ Loads v (154 - n) d := by
  obtain ⟨code, r, hr, fit⟩ := h
  rcases List.mem_append.1 hr with hr | hr
  · rcases List.mem_append.1 hr with hr | hr
    · have ok := List.all_eq_true.1 (drop_screens hv) r hr
      simp only [overOk, Bool.and_eq_true] at ok
      obtain ⟨safe, step⟩ := sweep_run ok.2 code fit
      refine ⟨safe, fun n d t => ?_⟩
      obtain ⟨m, h, _, code', _, f⟩ := step n d t
      exact .inl ⟨code', among_sound h f⟩
    · have ok := List.all_eq_true.1 (List.all_eq_true.1 Drop.zeros_ok v (by simpa using hv)) r hr
      obtain ⟨safe, step⟩ := sweep_run ok code fit
      refine ⟨safe, fun n d t => ?_⟩
      obtain ⟨m, h, _, code', al', f⟩ := step n d t
      exact .inr (.inl (.title (Titles.begins_sound h code' al' f)))
  · rcases hv with rfl | rfl
    · obtain ⟨safe, step⟩ := sweep_run (List.all_eq_true.1 Drop.turns0 r hr) code fit
      refine ⟨safe, fun n d t => ?_⟩
      obtain ⟨m, h, cost, code', al', f⟩ := step n d t
      exact .inr (.inr (pays_load h t code' al' f cost))
    · obtain ⟨safe, step⟩ := sweep_run (List.all_eq_true.1 Drop.turns5 r hr) code fit
      refine ⟨safe, fun n d t => ?_⟩
      obtain ⟨m, h, cost, code', al', f⟩ := step n d t
      have := Title.tick_le t
      rcases pays_half h code' al' f cost t.pos with ⟨x, _⟩ | x
      · omega
      · exact .inr (.inr (.inr ⟨rfl, x⟩))

private theorem done_fronts : ([0, 5] : List UInt8).all (fun v => ([0, 1] : List UInt8).all fun p => frontFits (Drop.doneG v p)) = true := by native_decide

private theorem dropped_run {v p : UInt8} (hv : v = 0 ∨ v = 5) (hp : p = 0 ∨ p = 1) {c : Plan.Core} (h : RoomOver v p c) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → GameOver v d := by
  have hv : v ∈ ([0, 5] : List UInt8) := by simpa using hv
  have hp : p ∈ ([0, 1] : List UInt8) := by simpa using hp
  obtain ⟨safe, step⟩ := upload_run (List.all_eq_true.1 (List.all_eq_true.1 done_fronts v hv) p hp)
    (List.all_eq_true.1 (List.all_eq_true.1 Drop.first_ok v hv) p hp) h.code h.aligned h.fits h.bufs
  refine ⟨safe, fun n d t => ?_⟩
  obtain ⟨m, hm, _, code, fit, _⟩ := step n d t
  exact ⟨code, among_sound hm fit⟩

/-- From the loss of the last life in the room to the next control. -/
theorem dropped_leg {v p : UInt8} (hv : v = 0 ∨ v = 5) (hp : p = 0 ∨ p = 1) (T start : Nat) :
    Leg pipeSpec T (fun q c => start ≤ q ∧ RoomOver v p c) fun q c => start + 155 ≤ q ∧ (PageStart 0 c ∨ (v = 5 ∧ HalfRestart c)) := by
  refine Leg.comp (B := fun q c => Loads v (start + 155 - q) c) ?_ ?_
  · refine Leg.of_inv (fun q c => (start ≤ q ∧ RoomOver v p c) ∨ (start + 1 ≤ q ∧ (GameOver v c ∨ Ended v c))) (fun _ _ h => .inl h) (fun q c _ h => ?_)
      fun q c n d _ h t _ => ?_
    · rcases h with h | ⟨_, h | h⟩
      · exact (dropped_run hv hp h.2).1
      · exact (closing_run hv h).1
      · exact (ended_run hv h).1
    · have pos := t.pos
      have load (le : start + 1 ≤ q) (x : Loads v (154 - n) d) : Loads v (start + 155 - (q + n)) d := by
        refine x.imp ?_ fun x => ⟨x.1, ?_⟩
        · rintro ⟨a, b, r, hr, le', f⟩; exact ⟨a, b, r, hr, by omega, f⟩
        · obtain ⟨a, b, r, hr, le', f⟩ := x.2; exact ⟨a, b, r, hr, by omega, f⟩
      rcases h with ⟨le, h⟩ | ⟨le, h | h⟩
      · exact .inl (.inr ⟨by omega, .inl ((dropped_run hv hp h).2 n d t)⟩)
      · rcases (closing_run hv h).2 n d t with x | x | x
        · exact .inl (.inr ⟨by omega, .inl x⟩)
        · exact .inl (.inr ⟨by omega, .inr x⟩)
        · exact .inr (.inl (load le x))
      · rcases (ended_run hv h).2 n d t with x | x
        · exact .inl (.inr ⟨by omega, .inr x⟩)
        · exact .inr (.inl (load le x))
  · rintro q c (h | ⟨e, h⟩)
    · exact (page_leg T (start + 155)).mono (A' := fun q c => On Smb.Bound.Sweep.Reload.rows (start + 155 - q) c) (fun _ _ h => h)
        (fun _ _ _ h => ⟨h.1, .inl h.2⟩) q c h
    · exact (half_leg T (start + 155)).mono (A' := fun q c => On HalfLoad.rows (start + 155 - q) c) (fun _ _ h => h)
        (fun _ _ _ h => ⟨h.1, .inr ⟨e, h.2⟩⟩) q c h

/-- **From a death in the bonus room.** Control comes back after at least 155 charges, at the start of the level or at the halfway page. -/
theorem drop_leg (T start : Nat) : Leg oneOne T (fun q c => start ≤ q ∧ Fallout c)
    fun q c => start + 155 ≤ q ∧ (PageStart 0 c ∨ PageStart 5 c ∨ HalfRestart c) := by
  refine level_of_pipe ?_
  intro q₀ c₀ a
  have hv := a.2.half
  have hp := a.2.players
  generalize ev : c₀.p.ram 0x762 = v at hv
  generalize ep : c₀.p.ram 0x77A = p at hp
  refine Leg.comp (A := fun q c => start ≤ q ∧ Fallout c ∧ c.p.ram 0x762 = v ∧ c.p.ram 0x77A = p)
    (B := fun q c => start + 1 ≤ q ∧ ((∃ x ∈ halves v true p, Lost x.1 x.2 c) ∨ RoomOver v p c)) ?_ ?_ q₀ c₀ ⟨a.1, a.2, ev, ep⟩
  · refine Leg.of_inv _ (fun _ _ h => h) (fun _ _ _ h => (drop_run h.2.1 h.2.2.1 h.2.2.2).1) fun q c n d _ h t _ => ?_
    obtain ⟨one, r | r | r⟩ := (drop_run h.2.1 h.2.2.1 h.2.2.2).2 n d t
    · exact .inr (.inl ⟨by omega, .inl r⟩)
    · exact .inr (.inl ⟨by omega, .inr r⟩)
    · exact .inl ⟨by omega, r⟩
  · rintro q c ⟨le, ⟨x, hx, l⟩ | l⟩
    · have m := halves_mem hv hx
      refine (next_load m.1 m.2 T (start + 1)).mono (A' := fun q c => start + 1 ≤ q ∧ Lost x.1 x.2 c) (fun _ _ h => h) (fun q c _ h => ?_) q c ⟨le, l⟩
      refine ⟨by omega, ?_⟩
      rcases h.2 with ⟨_, h⟩ | ⟨_, h⟩
      · rcases m.2 with e | e <;> rw [e] at h
        · exact .inl h
        · exact .inr (.inl h)
      · exact .inr (.inr h)
    · exact (dropped_leg hv hp T (start + 1)).mono (A' := fun q c => start + 1 ≤ q ∧ RoomOver v p c) (fun _ _ h => h)
        (fun _ _ _ h => ⟨by omega, h.2.imp id fun x => .inr x.2⟩) q c ⟨le, l⟩

#print axioms drop_leg
end Smb.Level.Surface
