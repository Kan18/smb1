import Smb.Bound.SweepDeath
import Smb.Bound.SweepUpload

/-!
# After a death in World 1-1 the level loads again

`Dying`: the handler run in which `PlayerLoseLife` takes a life. `death` is that run, `reload` everything from there to the
next normal control. No pipe is entered on the way, 1-1 is not left, and control does not come back for 154 charges.
-/
namespace Smb.Level.Pipe
open Smb.Bound.Sweep Smb.Plan Smb.Hardware Smb.Abs Smb.Mach Smb.Sim Smb.Sum Smb.Level Smb.Level.Play

/-- Ordinary play in 1-1's main area in which `PlayerLoseLife` is the next routine, before the halfway page. -/
structure Dying (c : Plan.Core) : Prop where
  entry : Entry cap.Between c
  engine : c.p.ram 0x0E = 6
  screen : c.p.ram 0x71A ≤ 4

/-- Two facts of the area's condition which a `Landing` does not state: the flags of the idle loop, and that the game timer
has been set (`$757`). They are here for the start of play: they hold when control comes back (`Restart.kept`). -/
structure Kept (c : Plan.Core) : Prop where
  flags : c.p.ram 0x1FD = 0xA5
  timer : c.p.ram 0x757 = 0

theorem Dying.kept {c : Plan.Core} (h : Dying c) : Kept c := by
  have one {a : UInt16} {v : UInt8} (e : eqByte cap.G a v = true) : c.p.ram a = v := by
    have := VS.sub_sound e (h.entry.ram.mem.glob a)
    simpa [VS.mem] using this
  exact ⟨one (by native_decide), one (by native_decide)⟩

/-- A life is lost: mode 1, task 0. The next handler run clears the level. -/
structure Reloading (c : Plan.Core) : Prop where
  code : Code cart c.p
  aligned : Aligned c
  fits : Fits (entry reloadG) c.p
  bufs : Committed.Committed 52 33 c.p.ram

/-- The last life is lost: mode 3, task 0. -/
structure Ending (c : Plan.Core) : Prop where
  code : Code cart c.p
  aligned : Aligned c
  fits : Fits (entry overG) c.p
  bufs : Committed.Committed 52 33 c.p.ram

/-- When control comes back these facts hold again. -/
theorem _root_.Smb.Bound.Sweep.Restart.kept {c : Plan.Core} (h : Restart c) : Kept c := by
  obtain ⟨s, f, ok⟩ := h.fits
  simp only [handed, enters, AreaDoor.check, areaMask, Bool.and_eq_true] at ok
  have fr := ok.1.1.2.1.1.1.1
  have p := (f.purse (r := (withCoins 0 c).p.ram) (by simp [withCoins]) fun a ne => by simp [withCoins, ne]).frameMask fr
  exact ⟨by simpa [withCoins] using p.saved, h.timer⟩

theorem Reloading.mode {c : Plan.Core} (h : Reloading c) : c.p.ram 0x770 = 1 ∧ c.p.ram 0x772 = 0 :=
  ⟨h.fits.byte (by native_decide), h.fits.byte (by native_decide)⟩

theorem Ending.mode {c : Plan.Core} (h : Ending c) : c.p.ram 0x770 = 3 ∧ c.p.ram 0x772 = 0 :=
  ⟨h.fits.byte (by native_decide), h.fits.byte (by native_decide)⟩

/-! ## The frame of the death -/

private theorem fatal_spec : fatal.spec = pipeSpec := spec_pipe (by native_decide) (by native_decide) rfl
private theorem cap_pipe : cap.spec = pipeSpec := spec_pipe (by native_decide) (by native_decide) (by native_decide)

private theorem below_mem {n : Nat} {v : UInt8} (h : v.toNat < n) : (below n).mem v = true := by
  simp only [below, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
  exact ⟨v.toNat, h, UInt8.ofNat_toNat⟩

/-- One handler run from `Dying`, for the marks `post` of a check. -/
theorem death_run {c : Plan.Core} (h : Dying c) {extra : Cells} {post : Mark → Bool} (chk : deathOk extra post = true)
    (size : (paint fatal.G (extra ++ deathCells)).size ≤ 0x800)
    (hx : ∀ a t, (a, t) ∈ extra → (a = 0x77A ∨ a = 0x75A) ∧ t.mem (c.p.ram a) = true) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → ∃ m, post m = true ∧ Code cart d.p ∧ Fits (entry m.node.g) d.p ∧ Aligned d := by
  have e := h.entry
  have k := h.kept
  have q : pipeSpec.out c.p.ram = false := by rw [← cap_pipe]; exact e.ram.mem.quiet cap_limits
  have start : Enter c := ⟨e.pc, e.sp, e.bad, e.i, e.code, e.frame.ctrl, by rw [e.flags, k.flags]; decide, q⟩
  have run := in_pieces (R := fun m => post m = true) (U := fun u => u ∈ parts (deathNode extra)) (fuel := 60000) (ord := dying)
    start (fun d b => ?_) fun u hu => sweeps_check (List.all_eq_true.1 chk u hu)
  · exact ⟨run.1, fun n d t => by obtain ⟨m, a, _, b, f, g⟩ := run.2 n d t; exact ⟨m, a, b, f, g⟩⟩
  have r := b.ram
  have ready := Area.start fatal_start b.here b.flags (by rw [r]; exact e.ram.two) (by rw [r]; exact e.ram.mem)
  rw [cap_pipe] at ready
  refine (Reach.of_thru ready).bind fun s R => ?_
  have keep (a : UInt16) (ha : a ∈ saved ++ [0x0E, 0x71A, 0x757, 0x77A, 0x75A]) : s.p.ram a = c.p.ram a := by rw [R.same a ha, r]
  have six : s.p.ram 0x0E = 6 := (keep _ (by decide)).trans h.engine
  have mem : fatal.Mem s.p.ram := muted_mem R.mem (by rw [six]; decide)
  have area : s.p.ram 0x760 = 0 := by
    obtain ⟨n, hn, t⟩ := List.any_eq_true.1 fatal_area
    obtain ⟨row, hr, hc⟩ := (R.mem.rel n (List.mem_range.1 hn)).1
    obtain ⟨x, hx, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 t row hr)
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    have := VS.sub_sound e.2 (hc x hx)
    rw [e.1] at this
    simpa [VS.mem] using this
  have known : ∀ a, (gAt (paint fatal.G (extra ++ deathCells)) a).mem (s.p.ram a) = true := fun a => by
    refine paint_mem (fun t ht => ?_) fun _ => mem.glob a
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨w, v⟩ := hx a t ht
      rw [keep a (by rcases w with rfl | rfl <;> decide)]; exact v
    · have one {x v : UInt8} (e : x = v) : (VS.set [v]).mem x = true := by simp [VS.mem, e]
      simp only [deathCells, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht
      rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact one ((keep _ (by decide)).trans k.flags)
      · exact one ((keep _ (by decide)).trans e.frame.saved.2.1)
      · exact one ((keep _ (by decide)).trans e.frame.saved.2.2)
      · exact one six
      · rw [keep _ (by decide)]
        exact below_mem (Nat.lt_succ_of_le (UInt8.le_iff_toNat_le.1 h.screen))
      · exact one ((keep _ (by decide)).trans k.timer)
      · exact one R.empty
      · exact one R.first
      · exact one area
      · exact one (R.mem.base.2.2.1.trans (by native_decide))
      · exact one (R.mem.base.2.2.2.trans (by native_decide))
  refine (hear fatal_hear rfl rfl R.here R.flags R.empty R.first mem).mono fun x H => ⟨H.here.code, ?_⟩
  exact parts_fit (H.fits size known)

/-- The same run under the area's condition: it costs one charge, and either the state is one of play and the cells of
`fatal_frame` are as before, or play has ended with committed buffers. -/
theorem death_frame {c : Plan.Core} (h : Dying c) {n : Nat} {d : Plan.Core} (t : Tick pipeSpec c n d) :
    n = 1 ∧ (Entry cap.Off d ∨ (Entry cap.Between d ∧ ∀ a ∈ ([0x0E, 0x71A, 0x757, 0x1FD] : List UInt16), d.p.ram a = c.p.ram a)) := by
  rw [← cap_pipe] at t
  obtain ⟨one, e⟩ := (Area.handler (js := []) fatal_begin fatal_frame (Area.routine cap_loader) h.entry
    (fun x hx => by rw [List.mem_singleton.1 hx]; simp [VS.mem, h.engine]) (Area.no_exit cap_leaves c) trivial).2 n d t
  refine ⟨one, ?_⟩
  rcases e.ram with ⟨b, s⟩ | o
  · exact .inr ⟨{ e with ram := b }, s.1⟩
  · exact .inl { e with ram := o }

theorem Dying.reload_of {c d : Plan.Core} (h : Dying c) {n : Nat} (t : Tick pipeSpec c n d) (code : Code cart d.p) (al : Aligned d)
    {m : Mark} (f : Fits (Smb.Bound.Sweep.entry m.node.g) d.p) (r : reloads m = true) : Reloading d := by
  have fit := f.mono r
  have task : d.p.ram 0x772 = 0 := fit.byte (by native_decide)
  rcases (death_frame h t).2 with o | ⟨b, _⟩
  · exact ⟨code, al, fit, o.ram.late.bufs⟩
  · exact absurd (b.ram.mem.base.2.1.symm.trans task) (by decide)

theorem Dying.end_of {c d : Plan.Core} (h : Dying c) {n : Nat} (t : Tick pipeSpec c n d) (code : Code cart d.p) (al : Aligned d)
    {m : Mark} (f : Fits (Smb.Bound.Sweep.entry m.node.g) d.p) (r : overs m = true) : Ending d := by
  have fit := f.mono r
  have task : d.p.ram 0x772 = 0 := fit.byte (by native_decide)
  rcases (death_frame h t).2 with o | ⟨b, _⟩
  · exact ⟨code, al, fit, o.ram.late.bufs⟩
  · exact absurd (b.ram.mem.base.2.1.symm.trans task) (by decide)

theorem Dying.wait_of {c d : Plan.Core} (h : Dying c) {n : Nat} (t : Tick pipeSpec c n d)
    {m : Mark} (f : Fits (Smb.Bound.Sweep.entry m.node.g) d.p) (r : awaits m = true) : Dying d := by
  have task : d.p.ram 0x772 = 3 := f.byte r
  rcases (death_frame h t).2 with o | ⟨b, s⟩
  · exact absurd (o.ram.late.task.symm.trans task) (by decide)
  · exact ⟨b, (s _ (by decide)).trans h.engine, by rw [s _ (by decide)]; exact h.screen⟩

/-- **The frame of the death.** It is safe and costs one charge. The life is lost and the level loads again, or it was the
last life, or the game is paused and the next run is of the same kind. -/
theorem death {c : Plan.Core} (h : Dying c) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → n = 1 ∧ (Reloading d ∨ Ending d ∨ Dying d) := by
  obtain ⟨safe, step⟩ := death_run h death_checked (of_decide_eq_true (List.all_eq_true.1 fatal_size [] (by simp))) (by simp)
  refine ⟨safe, fun n d t => ⟨(death_frame h t).1, ?_⟩⟩
  obtain ⟨m, hm, code, f, al⟩ := step n d t
  simp only [Bool.or_eq_true] at hm
  rcases hm with (r | r) | r
  · exact .inl (h.reload_of t code al f r)
  · exact .inr (.inl (h.end_of t code al f r))
  · exact .inr (.inr (h.wait_of t f r))

private theorem lives_mem {c : Plan.Core} {v : UInt8} (one : c.p.ram 0x77A = 0) (n : c.p.ram 0x75A = v) :
    ∀ a t, (a, t) ∈ lives v → (a = 0x77A ∨ a = 0x75A) ∧ t.mem (c.p.ram a) = true := by
  intro a t ht
  simp only [lives, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht
  rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨.inl rfl, by simp [VS.mem, one]⟩
  · exact ⟨.inr rfl, by simp [VS.mem, n]⟩

/-- One player with one or two spare lives: the level loads again with one less. -/
theorem death_life {c : Plan.Core} (h : Dying c) (one : c.p.ram 0x77A = 0) (v : c.p.ram 0x75A = 1 ∨ c.p.ram 0x75A = 2)
    {n : Nat} {d : Plan.Core} (t : Tick pipeSpec c n d) :
    (Reloading d ∧ d.p.ram 0x75A = c.p.ram 0x75A - 1) ∨ Dying d := by
  have chk := List.all_eq_true.1 life_checked (c.p.ram 0x75A) (by simpa using v)
  have size := List.all_eq_true.1 fatal_size (lives (c.p.ram 0x75A)) (by rcases v with v | v <;> rw [v] <;> simp)
  obtain ⟨m, hm, code, f, al⟩ := (death_run h chk (of_decide_eq_true size) (lives_mem one rfl)).2 n d t
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hm
  rcases hm with ⟨r, l⟩ | r
  · exact .inl ⟨h.reload_of t code al f r, f.byte l⟩
  · exact .inr (h.wait_of t f r)

/-- One player without a spare life: the game ends. -/
theorem death_last {c : Plan.Core} (h : Dying c) (one : c.p.ram 0x77A = 0) (v : c.p.ram 0x75A = 0)
    {n : Nat} {d : Plan.Core} (t : Tick pipeSpec c n d) : Ending d ∨ Dying d := by
  have size := List.all_eq_true.1 fatal_size (lives 0) (by simp)
  obtain ⟨m, hm, code, f, al⟩ := (death_run h last_checked (of_decide_eq_true size) (lives_mem one v)).2 n d t
  simp only [Bool.or_eq_true] at hm
  rcases hm with r | r
  · exact .inl (h.end_of t code al f r)
  · exact .inr (h.wait_of t f r)

/-! ## The load -/

private theorem load_quiet : Smb.Bound.Sweep.quiet (entry reloadG).g = true := by native_decide
private theorem load_entry : entryOk (entry reloadG) = true := by native_decide
private theorem load_first : eqByte (entry reloadG).g 0x773 0 = true := by native_decide
private theorem load_masks : (gAt (entry reloadG).g 0x779).sub masks779 = true := by native_decide
private theorem load_nmi : (gAt (entry reloadG).g 0x778).sub (.set [0x10, 0x11, 0x14, 0x15]) = true := by native_decide
private theorem load_779 : masks779.sub (gAt reloadG 0x779) = true := by native_decide
private theorem load_size : reloadG.size ≤ 0x800 := by native_decide

/-- The cells the upload writes, with what is known of them behind it. -/
def uploadCells : Cells := (0x778, .set [0x10, 0x11, 0x14, 0x15]) :: forget [0, 1, 0x1F8, 0x1F9, 0x1FA, 0x1FB, 0x1FC]

private theorem loaded_is : loaded = between 0x80C6 regP (paint reloadG uploadCells) := rfl
private theorem entry_g (g : Global) : (entry g).g = g := rfl

private theorem ctrl_mem {v w : UInt8} (h : (VS.set [0x10, 0x11, 0x14, 0x15]).mem v = true) (k : w &&& 0x80 = 0 ∧ w &&& 0xFB = v &&& 0xFB) :
    (VS.set [0x10, 0x11, 0x14, 0x15]).mem w = true := by
  simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at *
  revert h k; bv_decide

private theorem upload_mem {a : UInt16} {t : VS} (h : (a, t) ∈ uploadCells) : (a = 0x778 ∧ t = .set [0x10, 0x11, 0x14, 0x15]) ∨ t = .top := by
  rcases List.mem_cons.1 h with e | h
  · exact .inl (Prod.mk.inj e)
  · obtain ⟨i, _, e⟩ := List.mem_map.1 h
    exact .inr (Prod.mk.inj e).2.symm

private theorem upload_all : ∀ a ∈ frontCells, a = 0x779 ∨ (a, VS.top) ∈ uploadCells := by
  intro a h
  simp only [frontCells, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [uploadCells, forget]
private theorem upload_ctrl : (0x778, .set [0x10, 0x11, 0x14, 0x15]) ∈ uploadCells := List.mem_cons_self

section
attribute [local irreducible] reloadG uploadCells

/-- What is known behind the upload. -/
private theorem load_fits {r : Plain} {x : Plan.Core} (h : Fits (entry reloadG) r) (S : Sent r.ram x) : Fits loaded x.p := by
  rw [loaded_is]
  have old : ∀ a, (gAt reloadG a).mem (r.ram a) = true := fun a => by have := h.glob a; rwa [entry_g] at this
  refine ⟨S.here.pc, S.here.sp, rfl, rfl, rfl, plain_regP S.flags, S.here.i, S.here.bad, by simp [Node.view], fun a => ?_, by simp⟩
  show (gAt (paint reloadG uploadCells) a).mem (x.p.ram a) = true
  refine paint_mem (fun t ht => ?_) fun no => ?_
  · rcases upload_mem ht with ⟨rfl, rfl⟩ | rfl
    · refine ctrl_mem (VS.sub_sound load_nmi ?_) S.ctrl
      rw [entry_g]; exact old _
    · rfl
  · by_cases e9 : a = 0x779
    · rw [e9]; exact VS.sub_sound load_779 S.mask
    by_cases lt : a < 0x800
    · rw [S.same a lt (fun hm => (upload_all a hm).elim e9 (no _)) fun e => no _ (by rw [e]; exact upload_ctrl)]
      exact old a
    · rw [gAt_out load_size lt]; rfl
end

/-- The first load, which clears the level. -/
theorem first_load {c : Plan.Core} (h : Reloading c) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → (154 ≤ n ∧ Restart d) ∨ On Smb.Bound.Sweep.Reload.rows (154 - n) d := by
  have q : pipeSpec.out c.p.ram = false := h.fits.quiet load_quiet
  have start : Enter c := h.fits.enter load_entry h.code h.aligned q
  obtain ⟨chk, post⟩ := sweeps_check load_checked
  have g8 : (VS.set [0x10, 0x11, 0x14, 0x15]).mem (c.p.ram 0x778) = true :=
    VS.sub_sound load_nmi (h.fits.glob 0x778)
  have run := in_pieces (R := fun m => pays Smb.Bound.Sweep.Reload.rows 154 m = true) (U := fun u => u = loaded) (fuel := 60000)
    (ord := firstOrd) start (fun d b => ?_) fun u hu => by subst hu; exact ⟨chk, post⟩
  · refine ⟨run.1, fun n d t => ?_⟩
    obtain ⟨m, hm, cost, code, fit, al⟩ := run.2 n d t
    exact pays_sound hm code al fit cost t.pos
  have r := b.ram
  refine (sent b.here b.flags (by rw [r]; exact h.fits.byte load_first)
    (by rw [r]; exact VS.sub_sound load_masks (h.fits.glob 0x779))
    (by
      rw [r]; revert g8; generalize c.p.ram 0x778 = v
      simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
      bv_decide) (by rw [r]; exact h.bufs) (by rw [r]; exact q)).mono ?_
  exact fun x S => ⟨S.here.code, _, rfl, load_fits h.fits (r ▸ S)⟩

/-- **The load.** From the loss of a life to normal control every handler run is safe, however long it takes and whatever is
pressed, and control is at least 154 charges away. -/
theorem reload (T start : Nat) : Leg pipeSpec T (fun q c => start ≤ q ∧ Reloading c) fun q c => start + 154 ≤ q ∧ Restart c := by
  refine Leg.comp (B := fun q c => On Smb.Bound.Sweep.Reload.rows (start + 154 - q) c) ?_ (reload_leg T (start + 154))
  refine Leg.of_inv _ (fun _ _ h => h) (fun _ _ _ h => (first_load h.2).1) fun q c n d _ h t _ => .inr ?_
  rcases (first_load h.2).2 n d t with ⟨a, b⟩ | ⟨a, b, r, hr, le, f⟩
  · exact .inr ⟨by omega, b⟩
  · exact .inl ⟨a, b, r, hr, by omega, f⟩

/-- **From the loss of the life to control.** A pause before the loss may last as long as the player likes. -/
theorem dying (T start : Nat) : Leg pipeSpec T (fun q c => start ≤ q ∧ Dying c)
    fun q c => (start + 155 ≤ q ∧ Restart c) ∨ (start + 1 ≤ q ∧ Ending c) := by
  refine Leg.comp (B := fun q c => start + 1 ≤ q ∧ Reloading c) ?_
    ((reload T (start + 1)).mono (fun _ _ h => h) fun q c _ h => .inl ⟨by omega, h.2⟩)
  refine Leg.of_inv _ (fun _ _ h => h) (fun _ _ _ h => (death h.2).1) fun q c n d _ h t _ => ?_
  obtain ⟨one, r | r | r⟩ := (death h.2).2 n d t
  · exact .inr (.inl ⟨by omega, r⟩)
  · exact .inr (.inr (.inr ⟨by omega, r⟩))
  · exact .inl ⟨by omega, r⟩

#print axioms death
#print axioms death_life
#print axioms death_last
#print axioms reload
#print axioms dying
end Smb.Level.Pipe
