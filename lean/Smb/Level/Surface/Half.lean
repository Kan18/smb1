import Smb.Bound.SweepHalfLeg
import Smb.Bound.SweepUpload
import Smb.Level.Play.Lead
import Smb.Level.Surface.Near

/-!
# After a death at the halfway page 1-1 loads again from page 5

`half_reload`: from the loss of a life with `$75B` = 5 (`HalfReloading`) to the next normal control (`HalfRestart`). Every handler run is
safe, 1-1 is not left, no pipe is entered, and control is at least 154 charges away. What the start of play is: `HalfRestart.cells`,
`HalfRestart.screen`, `HalfRestart.behind`, `HalfRestart.lead`, `HalfRestart.entry`.
-/
namespace Smb.Level.Surface
open Smb.Bound.Sweep Smb.Plan Smb.Hardware Smb.Abs Smb.Mach Smb.Sim Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Pipe

/-- A life is lost at the halfway page or behind it: mode 1, task 0, `$75B` = 5, and the time is not up (`$759` = 0). The next handler run
clears the level. All that is asked of the RAM is in `halfG`; the cells below `$74C` are free, except the sound engine's, the idle
loop's return address and a few of the screen. -/
structure HalfReloading (c : Plan.Core) : Prop where
  code : Code cart c.p
  aligned : Aligned c
  fits : Fits (entry halfG) c.p
  bufs : Committed.Committed 52 33 c.p.ram

theorem HalfReloading.mode {c : Plan.Core} (h : HalfReloading c) :
    c.p.ram 0x770 = 1 ∧ c.p.ram 0x772 = 0 ∧ c.p.ram 0x75B = 5 ∧ c.p.ram 0x759 = 0 :=
  ⟨h.fits.byte (by native_decide), h.fits.byte (by native_decide), h.fits.byte (by native_decide), h.fits.byte (by native_decide)⟩

/-- A leg without a pipe entry is a leg of the level. As in `Smb.Level.Room.Load`, which cannot be imported with the loads after a death. -/
theorem level_of_pipe {T : Nat} {A E : Cls} (h : Leg pipeSpec T A E) : Leg oneOne T A E := by
  have safe {c : Plan.Core} (h : Safe pipeSpec c) : Safe oneOne c := fun δ _ t e k i cl =>
    let ⟨a, b, o⟩ := h δ t e k i cl
    ⟨a, b, (Bool.or_eq_false_iff.1 o).1⟩
  intro q₀ c₀ a q c path lt ne
  refine safe (h q₀ c₀ a q c ?_ lt ne)
  clear lt ne
  induction path with
  | start => exact .start
  | tick _ ne t ih => exact .tick ih ne t

/-! ## The first run -/

/-- The cells the upload writes, with what is known of them behind it. -/
def frontCellsSent : Cells := (0x778, .set [0x10, 0x11, 0x14, 0x15]) :: forget [0, 1, 0x1F8, 0x1F9, 0x1FA, 0x1FB, 0x1FC]

private theorem half_quiet : Smb.Bound.Sweep.quiet (entry halfG).g = true := by native_decide
private theorem half_entry : entryOk (entry halfG) = true := by native_decide
private theorem half_first : eqByte (entry halfG).g 0x773 0 = true := by native_decide
private theorem half_masks : (gAt (entry halfG).g 0x779).sub masks779 = true := by native_decide
private theorem half_nmi : (gAt (entry halfG).g 0x778).sub (.set [0x10, 0x11, 0x14, 0x15]) = true := by native_decide
private theorem half_779 : masks779.sub (gAt halfG 0x779) = true := by native_decide
private theorem half_size : halfG.size ≤ 0x800 := by native_decide

private theorem halved_is : halved = between 0x80C6 regP (paint halfG frontCellsSent) := rfl
private theorem entry_g (g : Global) : (entry g).g = g := rfl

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
attribute [local irreducible] halfG frontCellsSent

/-- What is known behind the upload. -/
private theorem half_fits {r : Plain} {x : Plan.Core} (h : Fits (entry halfG) r) (S : Sent r.ram x) : Fits halved x.p := by
  rw [halved_is]
  have old : ∀ a, (gAt halfG a).mem (r.ram a) = true := fun a => by have := h.glob a; rwa [entry_g] at this
  refine ⟨S.here.pc, S.here.sp, rfl, rfl, rfl, plain_regP S.flags, S.here.i, S.here.bad, by simp [Node.view], fun a => ?_, by simp⟩
  show (gAt (paint halfG frontCellsSent) a).mem (x.p.ram a) = true
  refine paint_mem (fun t ht => ?_) fun no => ?_
  · rcases sent_mem ht with ⟨rfl, rfl⟩ | rfl
    · refine ctrl_mem (VS.sub_sound half_nmi ?_) S.ctrl
      rw [entry_g]; exact old _
    · rfl
  · by_cases e9 : a = 0x779
    · rw [e9]; exact VS.sub_sound half_779 S.mask
    by_cases lt : a < 0x800
    · rw [S.same a lt (fun hm => (sent_all a hm).elim e9 (no _)) fun e => no _ (by rw [e]; exact sent_ctrl)]
      exact old a
    · rw [gAt_out half_size lt]; rfl
end

/-- The run that clears the level and starts the load. -/
theorem half_first_load {c : Plan.Core} (h : HalfReloading c) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → (154 ≤ n ∧ HalfRestart d) ∨ On HalfLoad.rows (154 - n) d := by
  have q : pipeSpec.out c.p.ram = false := h.fits.quiet half_quiet
  have start : Enter c := h.fits.enter half_entry h.code h.aligned q
  obtain ⟨chk, post⟩ := sweeps_check HalfLoad.started
  have g8 : (VS.set [0x10, 0x11, 0x14, 0x15]).mem (c.p.ram 0x778) = true := VS.sub_sound half_nmi (h.fits.glob 0x778)
  have run := in_pieces (R := fun m => paysHalf HalfLoad.arrival HalfLoad.rows 154 m = true) (U := fun u => u = halved)
    (fuel := 60000) (ord := halfOrd) start (fun d b => ?_) fun u hu => by subst hu; exact ⟨chk, post⟩
  · refine ⟨run.1, fun n d t => ?_⟩
    obtain ⟨m, hm, cost, code, fit, al⟩ := run.2 n d t
    exact pays_half hm code al fit cost t.pos
  have r := b.ram
  refine (sent b.here b.flags (by rw [r]; exact h.fits.byte half_first)
    (by rw [r]; exact VS.sub_sound half_masks (h.fits.glob 0x779))
    (by
      rw [r]; revert g8; generalize c.p.ram 0x778 = v
      simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
      bv_decide) (by rw [r]; exact h.bufs) (by rw [r]; exact q)).mono ?_
  exact fun x S => ⟨S.here.code, _, rfl, half_fits h.fits (r ▸ S)⟩

/-! ## The leg -/

theorem half_pipe (T start : Nat) : Leg pipeSpec T (fun q c => start ≤ q ∧ HalfReloading c) fun q c => start + 154 ≤ q ∧ HalfRestart c := by
  refine Leg.comp (B := fun q c => On HalfLoad.rows (start + 154 - q) c) ?_ (half_leg T (start + 154))
  refine Leg.of_inv _ (fun _ _ h => h) (fun _ _ _ h => (half_first_load h.2).1) fun q c n d _ h t _ => .inr ?_
  rcases (half_first_load h.2).2 n d t with ⟨a, b⟩ | ⟨a, b, r, hr, le, f⟩
  · exact .inr ⟨by omega, b⟩
  · exact .inl ⟨a, b, r, hr, by omega, f⟩

/-- **The load at the halfway page.** From the loss of a life to normal control every handler run is safe, however long it takes and
whatever is pressed, and control is at least 154 charges away. -/
theorem half_reload (T start : Nat) : Leg oneOne T (fun q c => start ≤ q ∧ HalfReloading c) fun q c => start + 154 ≤ q ∧ HalfRestart c :=
  level_of_pipe (half_pipe T start)

/-! ## What the start of play is -/

/-- Mario: in control, small, on the ground at rest, on page 5 at x = 40 and y = 176, facing right. Beside the position these are the values
of `openingLayout` and `terrainLayout`. -/
def halfPlayer : Layout := [(0x0E,8), (0x6D,5), (0x86,0x28), (0x400,0), (0xB5,1), (0xCE,0xB0), (0x1D,0), (0x57,0), (0x9F,0), (0x433,0), (0x416,0),
  (0x700,0), (0x701,0), (0x702,0), (0x703,0), (0x704,0), (0x705,0), (0x33,1), (0x45,0), (0x709,0), (0x70A,0x28), (0x70B,0), (0x714,0), (0x716,0),
  (0x490,0xFF), (0x3A1,0), (0x754,1), (0x756,0), (0x782,0), (0x747,0), (0x0A,0), (0x0B,0), (0x0C,0), (0x0D,0), (0x6FF,0)]

/-- The screen is at the start of page 5, and the loader is 384 pixels ahead of it, in the middle of the object list. The entry of the enemy
data that waits is the one at `$0F`, on page 6; no enemy is there. -/
def halfScreen : Layout := [(0x770,1), (0x772,3), (0x75F,0), (0x75C,0), (0x71A,5), (0x71C,0), (0x71B,5), (0x71D,0xFF), (0x74E,1),
  (0x72C,0x28), (0x725,6), (0x726,8), (0x71F,0), (0x73D,0), (0x728,0), (0x72A,6), (0x6A0,8), (0x73C,0x0C), (0x71E,0xFF),
  (0x739,0x0F), (0x73A,6), (0x73B,1), (0x0F,0), (0x10,0), (0x11,0), (0x12,0), (0x13,0), (0x14,0),
  (0x752,0), (0x757,0), (0x758,0), (0x75B,0), (0x767,0), (0x340,0), (0x773,0), (0x3E8,0), (0x3E9,0), (0x1FD,0xA5)]

/-- The cells of `openers`, with the same values as at the start of the level: the timer shows 400, and `$750` is the bonus room. -/
def halfOpeners : Layout := [(0x750, 0xC2), (0x751, 0), (0x760, 0), (0x759, 0), (0x746, 0), (0x787, 0x18),
  (0x7F8, 4), (0x7F9, 0), (0x7FA, 0), (0x134, 0), (0x135, 0), (0x136, 0), (0x137, 0), (0x138, 0), (0x30, 0), (0x31, 0), (0x32, 0)]

private theorem arrival_cells : exactly HalfLoad.arrival (halfPlayer ++ halfScreen ++ halfOpeners) = true := by native_decide

theorem _root_.Smb.Bound.Sweep.HalfRestart.cells {c : Plan.Core} (h : HalfRestart c) {a : UInt16} {v : UInt8}
    (m : (a, v) ∈ halfPlayer ++ halfScreen ++ halfOpeners) : c.p.ram a = v := (h.fits.exactly arrival_cells).atByte _ _ m

theorem _root_.Smb.Bound.Sweep.HalfRestart.openers {c : Plan.Core} (h : HalfRestart c) : ∀ d ∈ halfOpeners, c.p.ram d.1 = d.2 :=
  fun _ m => h.cells (List.mem_append_right _ m)

theorem _root_.Smb.Bound.Sweep.HalfRestart.screen {c : Plan.Core} (h : HalfRestart c) : Scroll.screen c.p.ram = 1280 := by
  unfold Scroll.screen; rw [h.cells (a := 0x71A) (v := 5) (by decide), h.cells (a := 0x71C) (v := 0) (by decide)]; decide

theorem _root_.Smb.Bound.Sweep.HalfRestart.ahead {c : Plan.Core} (h : HalfRestart c) : ahead c.p.ram = 1664 := by
  unfold Play.ahead rest column
  rw [h.cells (a := 0x71F) (v := 0) (by decide), h.cells (a := 0x725) (v := 6) (by decide), h.cells (a := 0x726) (v := 8) (by decide),
    h.cells (a := 0x73D) (v := 0) (by decide)]
  decide

theorem _root_.Smb.Bound.Sweep.HalfRestart.behind {c : Plan.Core} (h : HalfRestart c) : Behind walk.listEnd 1664 c.p.ram :=
  ⟨by rw [walk_end, h.cells (a := 0x72C) (v := 0x28) (by decide)]; decide, Nat.le_of_eq h.ahead⟩

theorem _root_.Smb.Bound.Sweep.HalfRestart.lead {c : Plan.Core} (h : HalfRestart c) : Lead 384 c.p.ram := by
  unfold Lead; rw [h.ahead, h.screen]; decide

private theorem open_walk : openWalk.widensTo walk = true := by native_decide
private theorem open_near : openWalk.widensTo near = true := by native_decide

/-- The condition of play, for either halfway page of the other player (`$762` = 0 or 5). -/
theorem _root_.Smb.Bound.Sweep.HalfRestart.entry {c : Plan.Core} (h : HalfRestart c) : Entry walk.Between c := by
  obtain ⟨s, f, ok⟩ := h.ready
  have r := (Bool.and_eq_true_iff.1 ok).2
  rw [walk_door] at r
  exact (f.entry h.code h.aligned r).widen open_walk

theorem _root_.Smb.Bound.Sweep.HalfRestart.entry_near {c : Plan.Core} (h : HalfRestart c) : Entry near.Between c := by
  obtain ⟨s, f, ok⟩ := h.ready
  have r := (Bool.and_eq_true_iff.1 ok).2
  rw [walk_door] at r
  exact (f.entry h.code h.aligned r).widen open_near

#print axioms half_reload
#print axioms HalfRestart.cells
#print axioms HalfRestart.behind
#print axioms HalfRestart.lead
#print axioms HalfRestart.entry
#print axioms HalfRestart.entry_near
end Smb.Level.Surface
