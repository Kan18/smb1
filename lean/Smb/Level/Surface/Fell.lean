import Smb.Bound.SweepFell0
import Smb.Bound.SweepFell5
import Smb.Bound.SweepFellFrame
import Smb.Bound.SweepOtherLeg
import Smb.Level.Surface.Half

/-!
# A death anywhere on 1-1's surface

`Fallen`: the handler run in which `PlayerLoseLife` takes a life, for every place of the screen. `down_run` is that run. `fell_leg` is
everything from there to the next normal control, at page 0 (`PageStart`) or at page 5 (`HalfRestart`), or to the end of the game
(`Finished`). `fell_leg_early`: before the halfway page, with 0 in `$762`, the next start is at page 0.
-/
namespace Smb.Level.Surface
open Smb.Bound.Sweep Smb.Plan Smb.Hardware Smb.Abs Smb.Mach Smb.Sim Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Pipe

/-- Play on the surface in which the next handler run takes a life, and the time is not up. He may have touched the flagpole before. -/
structure Fallen (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  engine : c.p.ram 0x0E = 6
  up : c.p.ram 0x759 = 0

/-- A life is lost: mode 1, task 0. The next start is at page `h` (`$75B`), and the other player's halfway page is `o` (`$762`). -/
structure Lost (h o : UInt8) (c : Plan.Core) : Prop where
  code : Code cart c.p
  aligned : Aligned c
  fits : Fits (entry (lostG h o)) c.p
  bufs : Committed.Committed 52 33 c.p.ram

/-- The last life is lost: mode 3, task 0. `v` is the other player's halfway page and `p` the number of players less one. -/
structure Finished (v p : UInt8) (c : Plan.Core) : Prop where
  code : Code cart c.p
  aligned : Aligned c
  fits : Fits (entry (doneG v p)) c.p
  bufs : Committed.Committed 52 33 c.p.ram

private theorem vs_two {A : Area} {a : UInt16} {x y : UInt8} {r : Ram} (m : A.Mem r) (h : (gAt A.G a).sub (.set [x, y]) = true) : r a = x ∨ r a = y := by
  simpa [VS.mem] using VS.sub_sound h (m.glob a)

/-- A death before the flagpole is touched. -/
theorem Fallen.of_near {c : Plan.Core} (h : Entry near.Between c) (al : Aligned c) (dead : c.p.ram 0x0E = 6) (up : c.p.ram 0x759 = 0) : Fallen c :=
  ⟨h.widen near_last_area, al, dead, up⟩

theorem Fallen.half {c : Plan.Core} (h : Fallen c) : c.p.ram 0x762 = 0 ∨ c.p.ram 0x762 = 5 := vs_two h.entry.ram.mem (by native_decide)
theorem Fallen.players {c : Plan.Core} (h : Fallen c) : c.p.ram 0x77A = 0 ∨ c.p.ram 0x77A = 1 := vs_two h.entry.ram.mem (by native_decide)

private theorem done_cells : ([0, 5] : List UInt8).all (fun v => ([0, 1] : List UInt8).all fun p =>
    exactly (entry (doneG v p)) [(0x770, 3), (0x772, 0), (0x75B, 0), (0x762, v), (0x77A, p), (0x759, 0)] &&
      (gAt (entry (doneG v p)).g 0x75A).sub (.set (allBytes.filter fun b => 128 ≤ b))) = true := by native_decide

private theorem done_task {v p : UInt8} (hv : v = 0 ∨ v = 5) (hp : p = 0 ∨ p = 1) {r : Plain} (h : Fits (entry (doneG v p)) r) : r.ram 0x772 = 0 :=
  (h.exactly (Bool.and_eq_true_iff.1 (List.all_eq_true.1 (List.all_eq_true.1 done_cells v (by simpa using hv)) p (by simpa using hp))).1).atByte
    0x772 0 (by simp)

/-- The exact cells of the end of the game: no life (`$75A` is negative), and the two halfway pages and the number of players as they were. -/
theorem Finished.cells {v p : UInt8} (hv : v = 0 ∨ v = 5) (hp : p = 0 ∨ p = 1) {c : Plan.Core} (h : Finished v p c) :
    c.p.ram 0x770 = 3 ∧ c.p.ram 0x772 = 0 ∧ 128 ≤ c.p.ram 0x75A ∧ c.p.ram 0x75B = 0 ∧ c.p.ram 0x762 = v ∧ c.p.ram 0x77A = p ∧ c.p.ram 0x759 = 0 := by
  have k := Bool.and_eq_true_iff.1 (List.all_eq_true.1 (List.all_eq_true.1 done_cells v (by simpa using hv)) p (by simpa using hp))
  have e := h.fits.exactly k.1
  have neg : 128 ≤ c.p.ram 0x75A := by
    have := VS.sub_sound k.2 (h.fits.glob 0x75A)
    simp only [VS.mem, List.contains_eq_mem, List.mem_filter, decide_eq_true_eq] at this
    exact this.2
  exact ⟨e.atByte _ _ (by simp), e.atByte _ _ (by simp), neg, e.atByte _ _ (by simp), e.atByte _ _ (by simp),
    e.atByte _ _ (by simp), e.atByte _ _ (by simp)⟩

/-! ## The frame of the death -/

private theorem downed_spec : downed.spec = pipeSpec := spec_pipe (by native_decide) (by native_decide) rfl
private theorem fell_area : last.world = 0 ∧ last.level = 0 := by native_decide
private theorem fell_leaves : last.leaves = [] := by native_decide
private theorem fell_kept : ((gAt last.G 0x757).sub (.set [0]) && (gAt downed.G 0x760).sub (.set [0])) = true := by native_decide
private theorem down_size : ([0, 5] : List UInt8).all (fun v => ([true, false] : List Bool).all fun low => ([0, 1] : List UInt8).all fun p =>
    (pages low).all fun g => decide ((paint downed.G (downCase v g p ++ downCells)).size ≤ 0x800)) = true := by native_decide

theorem down_checks {v p : UInt8} (hv : v = 0 ∨ v = 5) (hp : p = 0 ∨ p = 1) (low : Bool) : downOk v low p = true := by
  have hp : p ∈ ([0, 1] : List UInt8) := by simpa using hp
  rcases hv with rfl | rfl <;> cases low
  · exact List.all_eq_true.1 Fell.high0 p hp
  · exact List.all_eq_true.1 Fell.low0 p hp
  · exact List.all_eq_true.1 Fell.high5 p hp
  · exact List.all_eq_true.1 Fell.low5 p hp

private theorem page_mem (v : UInt8) : ∃ g ∈ pages (decide (v < 5)), g.mem v = true := by
  have : allBytes.all (fun v => (pages (decide (v < 5))).any fun g => g.mem v) = true := by native_decide
  refine List.any_eq_true.1 (List.all_eq_true.1 this v ?_)
  have : v = v.toNat.toUInt8 := UInt8.ofNat_toNat.symm
  rw [this]; exact List.mem_map.2 ⟨v.toNat, List.mem_range.2 v.toNat_lt, rfl⟩

/-- One handler run from `Fallen`, by the masks. -/
theorem down_marks {c : Plan.Core} (h : Fallen c) :
    let v := c.p.ram 0x762; let low := decide (c.p.ram 0x71A < 5); let p := c.p.ram 0x77A
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → ∃ m, downEnd v low p m = true ∧ Code cart d.p ∧ Fits (entry m.node.g) d.p ∧ Aligned d := by
  intro v low p
  have e := h.entry
  have a5 : c.p.ram 0x1FD = 0xA5 := by simpa [VS.mem] using VS.sub_sound (by native_decide : (gAt last.G 0x1FD).sub (.set [0xA5]) = true) (e.ram.mem.glob 0x1FD)
  have kept := Bool.and_eq_true_iff.1 fell_kept
  have t0 : c.p.ram 0x757 = 0 := by simpa [VS.mem] using VS.sub_sound kept.1 (e.ram.mem.glob 0x757)
  have q : pipeSpec.out c.p.ram = false := by
    have l : last.spec.out c.p.ram = false := e.ram.mem.quiet last_limits
    rw [last_spec] at l
    show (leftRam c.p.ram || pipeRam c.p.ram) = false
    rw [Bool.or_eq_false_iff]
    exact ⟨l, by simp [pipeRam, h.engine]⟩
  have start : Enter c := ⟨e.pc, e.sp, e.bad, e.i, e.code, e.frame.ctrl, by rw [e.flags, a5]; decide, q⟩
  have chk := down_checks h.half h.players low
  obtain ⟨g, hg, inPage⟩ := page_mem (c.p.ram 0x71A)
  have size : (paint downed.G (downCase v g p ++ downCells)).size ≤ 0x800 := by
    have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 down_size v (by simpa using h.half)) low
      (by cases low <;> simp)) p (by simpa using h.players)) g hg
    exact of_decide_eq_true this
  have run := in_pieces (R := fun m => downEnd v low p m = true) (U := fun u => u ∈ parts (downNode v g p)) (fuel := 60000) (ord := dying)
    start (fun d b => ?_) fun u hu => sweeps_check (List.all_eq_true.1 (List.all_eq_true.1 chk g hg) u hu)
  · exact ⟨run.1, fun n d t => by obtain ⟨m, a, _, b, f, g⟩ := run.2 n d t; exact ⟨m, a, b, f, g⟩⟩
  have r := b.ram
  have ready := Area.start Fell.downed_start b.here b.flags (by rw [r]; exact e.ram.two)
    (by rw [r]; exact muted_mem e.ram.mem (by rw [h.engine]; decide))
  rw [downed_spec] at ready
  refine (Reach.of_thru ready).bind fun s R => ?_
  have keep (a : UInt16) (ha : a ∈ saved ++ [0x0E, 0x71A, 0x757, 0x77A, 0x762, 0x759]) : s.p.ram a = c.p.ram a := by rw [R.same a ha, r]
  have mem : downed.Mem s.p.ram := R.mem
  have one {x v : UInt8} (e : x = v) : (VS.set [v]).mem x = true := by simp [VS.mem, e]
  have known : ∀ a, (gAt (paint downed.G (downCase v g p ++ downCells)) a).mem (s.p.ram a) = true := fun a => by
    refine paint_mem (fun t ht => ?_) fun _ => mem.glob a
    rcases List.mem_append.1 ht with ht | ht
    · simp only [downCase, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht
      rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact one (keep _ (by decide))
      · rw [keep _ (by decide)]; exact inPage
      · exact one (keep _ (by decide))
    · simp only [downCells, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht
      rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact one ((keep _ (by decide)).trans a5)
      · exact one ((keep _ (by decide)).trans e.frame.saved.2.1)
      · exact one ((keep _ (by decide)).trans e.frame.saved.2.2)
      · exact one ((keep _ (by decide)).trans h.engine)
      · exact one ((keep _ (by decide)).trans t0)
      · exact one R.empty
      · exact one R.first
      · exact VS.sub_sound kept.2 (mem.glob 0x760)
      · exact one (R.mem.base.2.2.1.trans fell_area.1)
      · exact one (R.mem.base.2.2.2.trans fell_area.2)
      · exact one ((keep _ (by decide)).trans h.up)
  refine (hear Fell.downed_hear rfl rfl R.here R.flags R.empty R.first mem).mono fun x H => ⟨H.here.code, ?_⟩
  exact parts_fit (H.fits size known)

/-- The same run under the area's condition: it costs one charge, and play goes on with these cells as before, or it has ended with
committed buffers. -/
theorem down_frame {c : Plan.Core} (h : Fallen c) {n : Nat} {d : Plan.Core} (t : Tick oneOne c n d) :
    n = 1 ∧ (Entry last.Off d ∨ (Entry last.Between d ∧ ∀ a ∈ ([0x0E, 0x71A, 0x759, 0x762, 0x77A] : List UInt16), d.p.ram a = c.p.ram a)) := by
  rw [← last_spec] at t
  obtain ⟨one, e⟩ := (Area.handler (js := []) Fell.fell_begin Fell.fell_frame (Area.routine last_loader) h.entry
    (fun x hx => by rw [List.mem_singleton.1 hx]; simp [VS.mem, h.engine]) (Area.no_exit fell_leaves c) trivial).2 n d t
  refine ⟨one, ?_⟩
  rcases e.ram with ⟨b, s⟩ | o
  · exact .inr ⟨{ e with ram := b }, fun a ha => s.1 a (by revert a; decide)⟩
  · exact .inl { e with ram := o }

/-- A death at a known place: `v` in `$762`, the screen before page 5 or not, `p` in `$77A`. -/
structure Case (v : UInt8) (low : Bool) (p : UInt8) (c : Plan.Core) : Prop where
  fallen : Fallen c
  other : c.p.ram 0x762 = v
  page : decide (c.p.ram 0x71A < 5) = low
  players : c.p.ram 0x77A = p

theorem Fallen.case {c : Plan.Core} (h : Fallen c) : Case (c.p.ram 0x762) (decide (c.p.ram 0x71A < 5)) (c.p.ram 0x77A) c := ⟨h, rfl, rfl, rfl⟩

/-- **The frame of the death.** It is safe and costs one charge. Then a life is lost, or it was the last one, or the game is paused and the
next run is of the same kind. -/
theorem down_run {v p : UInt8} {low : Bool} {c : Plan.Core} (h : Case v low p c) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → n = 1 ∧ ((∃ x ∈ halves v low p, Lost x.1 x.2 d) ∨ Finished v p d ∨ Case v low p d) := by
  obtain ⟨f, rfl, rfl, rfl⟩ := h
  obtain ⟨safe, step⟩ := down_marks f
  refine ⟨safe, fun n d t => ?_⟩
  obtain ⟨one, fr⟩ := down_frame f t
  refine ⟨one, ?_⟩
  obtain ⟨m, hm, code, fit, al⟩ := step n d t
  have off (z : d.p.ram 0x772 = 0) : Committed.Committed 52 33 d.p.ram := by
    rcases fr with o | ⟨b, _⟩
    · exact o.ram.late.bufs
    · exact absurd (b.ram.mem.base.2.1.symm.trans z) (by decide)
  simp only [downEnd, Bool.or_eq_true] at hm
  rcases hm with (r | r) | r
  · obtain ⟨x, hx, s⟩ := List.any_eq_true.1 r
    have g := fit.mono s
    refine .inl ⟨x, hx, code, al, g, off ?_⟩
    have zs : ([0, 5] : List UInt8).all (fun a => ([0, 5] : List UInt8).all fun b => eqByte (entry (lostG a b)).g 0x772 0) = true := by native_decide
    have hs : x.1 ∈ ([0, 5] : List UInt8) ∧ x.2 ∈ ([0, 5] : List UInt8) := by
      have hv := f.half
      revert hx; generalize c.p.ram 0x762 = v at hv ⊢; generalize decide (c.p.ram 0x71A < 5) = low
      intro hx
      unfold halves at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨by cases low <;> simp, by simpa using hv⟩
      · split at hx
        · cases hx
        · obtain rfl := List.mem_singleton.1 hx
          exact ⟨by simpa using hv, by cases low <;> simp⟩
    exact g.byte (List.all_eq_true.1 (List.all_eq_true.1 zs _ hs.1) _ hs.2)
  · have g := fit.mono r
    refine .inr (.inl ⟨code, al, g, off ?_⟩)
    exact done_task f.half f.players g
  · have task : d.p.ram 0x772 = 3 := fit.byte r
    rcases fr with o | ⟨b, s⟩
    · exact absurd (o.ram.late.task.symm.trans task) (by decide)
    · exact .inr (.inr ⟨⟨b, al, (s _ (by decide)).trans f.engine, (s _ (by decide)).trans f.up⟩, s _ (by decide),
        by rw [s 0x71A (by decide)], s _ (by decide)⟩)

/-! ## The first run of a load -/

/-- What the upload needs of the mask `g`. -/
def frontFits (g : Global) : Bool :=
  Smb.Bound.Sweep.quiet g && entryOk (entry g) && eqByte g 0x773 0 && (gAt g 0x779).sub masks779 &&
    (gAt g 0x778).sub (.set [0x10, 0x11, 0x14, 0x15]) && masks779.sub (gAt g 0x779) && decide (g.size ≤ 0x800)

private theorem ctrl_mem {v w : UInt8} (h : (VS.set [0x10, 0x11, 0x14, 0x15]).mem v = true) (k : w &&& 0x80 = 0 ∧ w &&& 0xFB = v &&& 0xFB) :
    (VS.set [0x10, 0x11, 0x14, 0x15]).mem w = true := by
  simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at *
  revert h k; bv_decide

private theorem sent_mem {a : UInt16} {t : VS} (h : (a, t) ∈ frontCellsSent) : (a = 0x778 ∧ t = .set [0x10, 0x11, 0x14, 0x15]) ∨ t = .top := by
  rcases List.mem_cons.1 h with e | h
  · exact .inl (Prod.mk.inj e)
  · obtain ⟨i, _, e⟩ := List.mem_map.1 h
    exact .inr (Prod.mk.inj e).2.symm

private theorem sent_all : ∀ a ∈ frontCells, a = 0x779 ∨ (a, VS.top) ∈ frontCellsSent := by
  intro a h
  simp only [frontCells, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [frontCellsSent, forget]
private theorem sent_ctrl : (0x778, .set [0x10, 0x11, 0x14, 0x15]) ∈ frontCellsSent := List.mem_cons_self

section
attribute [local irreducible] frontCellsSent
private theorem upload_fits {g : Global} (ok : frontFits g = true) {r : Plain} {x : Plan.Core} (h : Fits (entry g) r) (S : Sent r.ram x) :
    Fits (between 0x80C6 regP (paint g frontCellsSent)) x.p := by
  simp only [frontFits, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_, nmi⟩, back⟩, size⟩ := ok
  have old : ∀ a, (gAt g a).mem (r.ram a) = true := h.glob
  refine ⟨S.here.pc, S.here.sp, rfl, rfl, rfl, plain_regP S.flags, S.here.i, S.here.bad, by simp [Node.view], fun a => ?_, by simp⟩
  show (gAt (paint g frontCellsSent) a).mem (x.p.ram a) = true
  refine paint_mem (fun t ht => ?_) fun no => ?_
  · rcases sent_mem ht with ⟨rfl, rfl⟩ | rfl
    · exact ctrl_mem (VS.sub_sound nmi (old _)) S.ctrl
    · rfl
  · by_cases e9 : a = 0x779
    · rw [e9]; exact VS.sub_sound back S.mask
    by_cases lt : a < 0x800
    · rw [S.same a lt (fun hm => (sent_all a hm).elim e9 (no _)) fun e => no _ (by rw [e]; exact sent_ctrl)]
      exact old a
    · rw [gAt_out size lt]; rfl
end

/-- A handler run cut behind the upload. -/
theorem upload_run {g : Global} (ok : frontFits g = true) {post : Mark → Bool} {ord : Order}
    (chk : sweeps post ord 60000 (between 0x80C6 regP (paint g frontCellsSent)) = true) {c : Plan.Core} (code : Code cart c.p) (al : Aligned c)
    (fits : Fits (entry g) c.p) (bufs : Committed.Committed 52 33 c.p.ram) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d →
      ∃ m, post m = true ∧ (m.seen = true → n = 2) ∧ Code cart d.p ∧ Fits (entry m.node.g) d.p ∧ Aligned d := by
  have ok' := ok
  simp only [frontFits, Bool.and_eq_true, decide_eq_true_eq] at ok'
  obtain ⟨⟨⟨⟨⟨⟨still, ent⟩, first⟩, mask⟩, nmi⟩, _⟩, _⟩ := ok'
  have q : pipeSpec.out c.p.ram = false := fits.quiet still
  have g8 : (VS.set [0x10, 0x11, 0x14, 0x15]).mem (c.p.ram 0x778) = true := VS.sub_sound nmi (fits.glob 0x778)
  refine in_pieces (R := fun m => post m = true) (U := fun u => u = between 0x80C6 regP (paint g frontCellsSent)) (fuel := 60000)
    (ord := ord) (fits.enter ent code al q) (fun d b => ?_) fun u hu => by subst hu; exact sweeps_check chk
  have r := b.ram
  refine (sent b.here b.flags (by rw [r]; exact fits.byte first) (by rw [r]; exact VS.sub_sound mask (fits.glob 0x779))
    (by
      rw [r]; revert g8; generalize c.p.ram 0x778 = v
      simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
      bv_decide) (by rw [r]; exact bufs) (by rw [r]; exact q)).mono ?_
  exact fun x S => ⟨S.here.code, _, rfl, upload_fits ok fits (r ▸ S)⟩

private theorem fronts : ([0, 5] : List UInt8).all (fun o => frontFits (lostG 0 o)) = true := by native_decide
private theorem lost_half : ([0, 5] : List UInt8).all (fun o => (entry (lostG 5 o)).sub (entry halfG)) = true := by native_decide

theorem Lost.reloading {o : UInt8} (ho : o = 0 ∨ o = 5) {c : Plan.Core} (h : Lost 5 o c) : HalfReloading c :=
  ⟨h.code, h.aligned, h.fits.mono (List.all_eq_true.1 lost_half o (by simpa using ho)), h.bufs⟩

private theorem from_first {A : Plan.Core → Prop} {E : Plan.Core → Prop} {rows : List Ranked}
    (first : ∀ c, A c → Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → (154 ≤ n ∧ E d) ∨ On rows (154 - n) d)
    (rest : ∀ T b, Leg pipeSpec T (fun q c => On rows (b - q) c) fun q c => b ≤ q ∧ E c) (T start : Nat) :
    Leg pipeSpec T (fun q c => start ≤ q ∧ A c) fun q c => start + 154 ≤ q ∧ E c := by
  refine Leg.comp (B := fun q c => On rows (start + 154 - q) c) ?_ (rest T (start + 154))
  refine Leg.of_inv _ (fun _ _ h => h) (fun _ c _ h => (first c h.2).1) fun q c n d _ h t _ => .inr ?_
  rcases (first c h.2).2 n d t with ⟨a, b⟩ | ⟨a, b, r, hr, le, f⟩
  · exact .inr ⟨by omega, b⟩
  · exact .inl ⟨a, b, r, hr, by omega, f⟩

/-- **The load from page 0**, for either halfway page of the other player. -/
theorem page_reload {o : UInt8} (ho : o = 0 ∨ o = 5) (T start : Nat) :
    Leg pipeSpec T (fun q c => start ≤ q ∧ Lost 0 o c) fun q c => start + 154 ≤ q ∧ PageStart o c := by
  rcases ho with rfl | rfl
  · refine from_first (rows := Smb.Bound.Sweep.Reload.rows) (fun c h => ?_) page_leg T start
    obtain ⟨safe, step⟩ := upload_run (List.all_eq_true.1 fronts 0 (by simp)) Fell.started0 h.code h.aligned h.fits h.bufs
    refine ⟨safe, fun n d t => ?_⟩
    obtain ⟨m, hm, cost, code, fit, al⟩ := step n d t
    rcases pays_sound hm code al fit cost t.pos with ⟨x, _⟩ | x
    · obtain ⟨_, _, _, _, _, _, _, _, h | h⟩ := t <;> omega
    · exact .inr x
  · refine from_first (rows := otherRows) (fun c h => ?_) other_leg T start
    obtain ⟨safe, step⟩ := upload_run (List.all_eq_true.1 fronts 5 (by simp)) Fell.started5 h.code h.aligned h.fits h.bufs
    refine ⟨safe, fun n d t => ?_⟩
    obtain ⟨m, hm, cost, code, fit, al⟩ := step n d t
    exact pays_other hm code al fit cost t.pos

/-! ## From the death to the next start -/

/-- The next start, when `$75B` was `h` and `$762` was `o` at the start of the load. -/
def Next (h o : UInt8) (c : Plan.Core) : Prop := h = 0 ∧ PageStart o c ∨ h = 5 ∧ HalfRestart c

theorem next_load {h o : UInt8} (hh : h = 0 ∨ h = 5) (ho : o = 0 ∨ o = 5) (T start : Nat) :
    Leg pipeSpec T (fun q c => start ≤ q ∧ Lost h o c) fun q c => start + 154 ≤ q ∧ Next h o c := by
  rcases hh with rfl | rfl
  · exact (page_reload ho T start).mono (fun _ _ h => h) fun _ _ _ h => ⟨h.1, .inl ⟨rfl, h.2⟩⟩
  · exact (half_pipe T start).mono (fun _ _ h => ⟨h.1, h.2.reloading ho⟩) fun _ _ _ h => ⟨h.1, .inr ⟨rfl, h.2⟩⟩

theorem halves_mem {v p : UInt8} {low : Bool} (hv : v = 0 ∨ v = 5) {x : UInt8 × UInt8} (hx : x ∈ halves v low p) :
    (x.1 = 0 ∨ x.1 = 5) ∧ (x.2 = 0 ∨ x.2 = 5) := by
  unfold halves at hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨by cases low <;> simp, hv⟩
  · split at hx
    · cases hx
    · obtain rfl := List.mem_singleton.1 hx
      exact ⟨hv, by cases low <;> simp⟩

/-- **From a death to the next control**, with what decides where that is. `halves v low p` lists the pairs of page and `$762`. -/
theorem fell_leg_case {v p : UInt8} {low : Bool} (T start : Nat) : Leg oneOne T (fun q c => start ≤ q ∧ Case v low p c)
    fun q c => (start + 155 ≤ q ∧ ∃ x ∈ halves v low p, Next x.1 x.2 c) ∨ (start + 1 ≤ q ∧ Finished v p c) := by
  refine level_of_pipe ?_
  intro q₀ c₀ a
  have hv := a.2.fallen.half
  rw [a.2.other] at hv
  revert q₀ c₀
  intro q₀ c₀ a
  refine Leg.comp (B := fun q c => start + 1 ≤ q ∧ ∃ x ∈ halves v low p, Lost x.1 x.2 c) (A := fun q c => start ≤ q ∧ Case v low p c) ?_ ?_ q₀ c₀ a
  · refine Leg.of_inv _ (fun _ _ h => h) (fun _ _ _ h => (down_run h.2).1) fun q c n d _ h t _ => ?_
    obtain ⟨one, r | r | r⟩ := (down_run h.2).2 n d t
    · exact .inr (.inl ⟨by omega, r⟩)
    · exact .inr (.inr (.inr ⟨by omega, r⟩))
    · exact .inl ⟨by omega, r⟩
  · rintro q c ⟨le, x, hx, l⟩
    have m := halves_mem hv hx
    exact (next_load m.1 m.2 T (start + 1)).mono (A' := fun q c => start + 1 ≤ q ∧ Lost x.1 x.2 c) (fun _ _ h => h)
      (fun q c _ h => .inl ⟨by omega, x, hx, h.2⟩) q c ⟨le, l⟩

/-- **From a death anywhere on the surface.** Control comes back after at least 155 charges, at the start of the level or at the halfway
page, or the game ends. -/
theorem fell_leg (T start : Nat) : Leg oneOne T (fun q c => start ≤ q ∧ Fallen c) fun q c =>
    (start + 155 ≤ q ∧ (PageStart 0 c ∨ PageStart 5 c ∨ HalfRestart c)) ∨
      (start + 1 ≤ q ∧ ∃ v p, (v = 0 ∨ v = 5) ∧ (p = 0 ∨ p = 1) ∧ Finished v p c) := by
  intro q₀ c₀ a
  refine (fell_leg_case T start).mono (A' := fun q c => start ≤ q ∧ Case (c₀.p.ram 0x762) (decide (c₀.p.ram 0x71A < 5)) (c₀.p.ram 0x77A) c)
    (fun _ _ h => h) (fun q c _ h => ?_) q₀ c₀ ⟨a.1, a.2.case⟩
  rcases h with ⟨le, x, hx, h | h⟩ | h
  · rcases (halves_mem a.2.half hx).2 with e | e <;> rw [e] at h
    · exact .inl ⟨le, .inl h.2⟩
    · exact .inl ⟨le, .inr (.inl h.2)⟩
  · exact .inl ⟨le, .inr (.inr h.2)⟩
  · exact .inr ⟨h.1, _, _, a.2.half, a.2.players, h.2⟩

/-- **Before the halfway page.** If `$762` is 0 and the screen is before page 5, the next start is at page 0 and `$762` is 0 again. If the
game ends, both halfway pages are 0 (`Finished.cells`). -/
theorem fell_leg_early (T start : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Fallen c ∧ c.p.ram 0x762 = 0 ∧ c.p.ram 0x71A < 5) fun q c =>
      (start + 155 ≤ q ∧ PageStart 0 c) ∨ (start + 1 ≤ q ∧ ∃ p, (p = 0 ∨ p = 1) ∧ Finished 0 p c) := by
  intro q₀ c₀ a
  refine (fell_leg_case T start).mono (A' := fun q c => start ≤ q ∧ Case 0 true (c₀.p.ram 0x77A) c)
    (fun _ _ h => h) (fun q c _ h => ?_) q₀ c₀ ⟨a.1, a.2.1, a.2.2.1, by simpa using a.2.2.2, rfl⟩
  rcases h with ⟨le, x, hx, h⟩ | h
  · have e : x = (0, 0) := by
      unfold halves at hx
      rcases List.mem_cons.1 hx with e | hx
      · exact e
      · split at hx
        · cases hx
        · exact List.mem_singleton.1 hx
    subst e
    rcases h with h | h
    · exact .inl ⟨le, h.2⟩
    · exact absurd h.1 (by decide)
  · exact .inr ⟨h.1, _, a.2.1.players, h.2⟩

/-- `$762` at the next start is 0 or 5 in every case. -/
theorem _root_.Smb.Bound.Sweep.HalfRestart.other {c : Plan.Core} (h : HalfRestart c) : c.p.ram 0x762 = 0 ∨ c.p.ram 0x762 = 5 :=
  vs_two h.entry_near.ram.mem (by native_decide)

#print axioms fell_leg_case
#print axioms fell_leg
#print axioms fell_leg_early
#print axioms Finished.cells
end Smb.Level.Surface
