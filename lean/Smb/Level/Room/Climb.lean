import Smb.Level.Room.Exiting
import Smb.Bound.SweepRiseLeg
import Smb.Level.Play.Clock
import Smb.Level.Play.Lead

/-!
# Out of the bonus room: the load of 1-1's main area and the way up the exit pipe

From the end of the side walk (`Exiting`: mode 1, task 0, area pointer `$A5`, page 10) to the first control on top of the exit pipe
(`Risen`). Every handler run on the way is safe, 1-1 is not left, no pipe is entered, and control takes at least 122 charges. The game
can be paused as soon as the entrance runs.
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Plan Smb.Hardware Smb.Abs Smb.Mach Smb.Sim Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Pipe Smb.Level.Surface

/-! ## The end -/

/-- **The first control on the surface**, on top of the exit pipe. `Rise.arrival` gives nearly every cell of the level exactly, see
`Risen.cells`. -/
structure Risen (c : Plan.Core) : Prop where
  code : Code cart c.p
  aligned : Aligned c
  fits : Fits Rise.arrival c.p

/-! ## The first run -/

private theorem exit_quiet : Smb.Bound.Sweep.quiet (entry exitG).g = true := by native_decide
private theorem exit_entry : entryOk (entry exitG) = true := by native_decide
private theorem exit_first : eqByte (entry exitG).g 0x773 0 = true := by native_decide
private theorem exit_masks : (gAt (entry exitG).g 0x779).sub masks779 = true := by native_decide
private theorem exit_nmi : (gAt (entry exitG).g 0x778).sub (.set [0x10, 0x11, 0x14, 0x15]) = true := by native_decide
private theorem exit_779 : masks779.sub (gAt exitG 0x779) = true := by native_decide

private theorem exiting_is : exiting = between 0x80C6 regP (paint exitG sentCells) := rfl
private theorem entry_g (g : Global) : (entry g).g = g := rfl

private theorem ctrl_mem {v w : UInt8} (h : (VS.set [0x10, 0x11, 0x14, 0x15]).mem v = true) (k : w &&& 0x80 = 0 ∧ w &&& 0xFB = v &&& 0xFB) :
    (VS.set [0x10, 0x11, 0x14, 0x15]).mem w = true := by
  simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at *
  revert h k; bv_decide

private theorem sent_mem {a : UInt16} {t : VS} (h : (a, t) ∈ sentCells) : (a = 0x778 ∧ t = .set [0x10, 0x11, 0x14, 0x15]) ∨ t = .top := by
  rcases List.mem_cons.1 h with e | h
  · exact .inl (Prod.mk.inj e)
  · obtain ⟨i, _, e⟩ := List.mem_map.1 h
    exact .inr (Prod.mk.inj e).2.symm

private theorem sent_all : ∀ a ∈ frontCells, a = 0x779 ∨ (a, VS.top) ∈ sentCells := by
  intro a h
  simp only [frontCells, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sentCells, forget]
private theorem sent_ctrl : (0x778, .set [0x10, 0x11, 0x14, 0x15]) ∈ sentCells := List.mem_cons_self
private theorem sent_far : (0x754 : UInt16) ∉ frontCells ∧ (0x756 : UInt16) ∉ frontCells := by decide

section
attribute [local irreducible] exitG sentCells

/-- What is known behind the upload. -/
private theorem exit_fits {r : Plain} {x : Plan.Core} (h : Fits (entry exitG) r) (S : Sent r.ram x) : Fits exiting x.p := by
  rw [exiting_is]
  have old : ∀ a, (gAt exitG a).mem (r.ram a) = true := fun a => by have := h.glob a; rwa [entry_g] at this
  refine ⟨S.here.pc, S.here.sp, rfl, rfl, rfl, plain_regP S.flags, S.here.i, S.here.bad, by simp [Node.view], fun a => ?_, by simp⟩
  show (gAt (paint exitG sentCells) a).mem (x.p.ram a) = true
  refine paint_mem (fun t ht => ?_) fun no => ?_
  · rcases sent_mem ht with ⟨rfl, rfl⟩ | rfl
    · refine ctrl_mem (VS.sub_sound exit_nmi ?_) S.ctrl
      rw [entry_g]; exact old _
    · rfl
  · by_cases e9 : a = 0x779
    · rw [e9]; exact VS.sub_sound exit_779 S.mask
    by_cases lt : a < 0x800
    · rw [S.same a lt (fun hm => (sent_all a hm).elim e9 (no _)) fun e => no _ (by rw [e]; exact sent_ctrl)]
      exact old a
    · rw [gAt_out exitG_size lt]; rfl
end

/-- That run up to the end of the upload, which leaves all but a few cells alone. -/
theorem exit_begins {c : Plan.Core} (h : Exiting c) : Enter c ∧ ∀ d, Begun c.p.ram d → Reach d fun e => Code cart e.p ∧ Fits exiting e.p ∧
    ∀ a, a < 0x800 → a ∉ frontCells → a ≠ 0x778 → e.p.ram a = c.p.ram a := by
  have q : pipeSpec.out c.p.ram = false := h.fits.quiet exit_quiet
  refine ⟨h.fits.enter exit_entry h.code h.aligned q, fun d b => ?_⟩
  have g8 : (VS.set [0x10, 0x11, 0x14, 0x15]).mem (c.p.ram 0x778) = true := VS.sub_sound exit_nmi (h.fits.glob 0x778)
  have r := b.ram
  refine (sent b.here b.flags (by rw [r]; exact h.fits.byte exit_first)
    (by rw [r]; exact VS.sub_sound exit_masks (h.fits.glob 0x779))
    (by
      rw [r]; revert g8; generalize c.p.ram 0x778 = v
      simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
      bv_decide) (by rw [r]; exact h.bufs) (by rw [r]; exact q)).mono ?_
  exact fun x S => ⟨S.here.code, exit_fits h.fits (r ▸ S), fun a h1 h2 h3 => by rw [S.same a h1 h2 h3, r]⟩

/-- The run that clears the level and starts the load. -/
theorem first_exit {v w : UInt8} {c : Plan.Core} (h : Exiting c) (z : Sized v w c) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d →
      (122 ≤ n ∧ RoomArrived (sized v w Rise.arrival) d) ∨ On (sizedRows v w Rise.base) (122 - n) d := by
  have lt := h.sizes
  rw [z.1, z.2] at lt
  obtain ⟨start, body⟩ := exit_begins h
  obtain ⟨chk, post⟩ := sweeps_check (Rise.valid lt.1 lt.2).1
  have run := in_pieces (R := fun m => paysRoom (sized v w Rise.arrival) (sizedRows v w Rise.base) 122 m = true) (U := fun u => u = sized v w exiting)
    (fuel := 60000) (ord := tuned (melody silent) exitOrd) start (fun d b => ?_) fun u hu => by subst hu; exact ⟨chk, post⟩
  · refine ⟨run.1, fun n d t => ?_⟩
    obtain ⟨m, hm, cost, code, fit, al⟩ := run.2 n d t
    exact pays_room hm code al fit cost t.pos
  refine (body d b).mono fun x ⟨code, fit, same⟩ => ⟨code, _, rfl, fit.sized ?_ ?_⟩
  · rw [same _ (by decide) sent_far.1 (by decide)]; exact z.1
  · rw [same _ (by decide) sent_far.2 (by decide)]; exact z.2

/-! ## The leg -/

private theorem arrival_sizes : ([0, 1] : List UInt8).all (fun v => ([0, 1, 2] : List UInt8).all fun w =>
    let n := sized v w Rise.arrival
    n.sub Rise.arrival && eqByte n.g 0x754 v && eqByte n.g 0x756 w) = true := by native_decide

theorem arrived_risen {v w : UInt8} (hv : v < 2) (hw : w < 3) {c : Plan.Core} (h : RoomArrived (sized v w Rise.arrival) c) :
    Risen c ∧ Sized v w c := by
  have a : v ∈ ([0, 1] : List UInt8) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; revert hv; bv_decide
  have b : w ∈ ([0, 1, 2] : List UInt8) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; revert hw; bv_decide
  have s := List.all_eq_true.1 (List.all_eq_true.1 arrival_sizes v a) w b
  simp only [Bool.and_eq_true] at s
  exact ⟨⟨h.code, h.aligned, h.fits.mono s.1.1⟩, h.fits.byte s.1.2, h.fits.byte s.2⟩

theorem climb_pipe {v w : UInt8} (hv : v < 2) (hw : w < 3) (T start : Nat) :
    Leg pipeSpec T (fun q c => start ≤ q ∧ Exiting c ∧ Sized v w c) fun q c => start + 122 ≤ q ∧ Risen c ∧ Sized v w c := by
  refine Leg.comp (B := fun q c => On (sizedRows v w Rise.base) (start + 122 - q) c) ?_
    ((climb_leg hv hw T (start + 122)).mono (fun _ _ h => h) fun _ _ _ h => ⟨h.1, arrived_risen hv hw h.2⟩)
  refine Leg.of_inv _ (fun _ _ h => h) (fun _ _ _ h => (first_exit h.2.1 h.2.2).1) fun q c n d _ h t _ => .inr ?_
  rcases (first_exit h.2.1 h.2.2).2 n d t with ⟨a, b⟩ | ⟨a, b, r, hr, le, f⟩
  · exact .inr ⟨by omega, arrived_risen hv hw b⟩
  · exact .inl ⟨a, b, r, hr, by omega, f⟩

/-- **The load and the way up, with his size and status.** Every handler run from the end of the side walk to control on the
surface is safe, however long it takes and whatever is pressed, and control is at least 122 charges away. -/
theorem climb_as {v w : UInt8} (hv : v < 2) (hw : w < 3) (T start : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Exiting c ∧ Sized v w c) fun q c => start + 122 ≤ q ∧ Risen c ∧ Sized v w c :=
  leg_level (climb_pipe hv hw T start)

/-! ## What the first control on the surface is -/

private theorem arrival_ready : risenReady Rise.arrival = true := by native_decide
private theorem arrival_walk : areaMask Rise.arrival walk.G walk.rels walk.world walk.level = true := by native_decide

/-- The state satisfies the condition of play on the surface, before the flagpole is loaded. -/
theorem Risen.entry {c : Plan.Core} (h : Risen c) : Entry walk.Between c := h.fits.entry h.code h.aligned arrival_walk

/-- He is in control, on the ground at page 10, x = 56 and y = 144, without speed; no button counts as held. -/
def risenPlayer : Layout := [(0x0E,8), (0x1D,0), (0x6D,0x0A), (0x86,0x38), (0x400,0), (0xB5,1), (0xCE,0x90), (0x416,0), (0x57,0), (0x705,0), (0x9F,0),
  (0x433,0), (0x33,1), (0x45,0), (0x700,0), (0x701,0), (0x70A,0x28), (0x0A,0), (0x0B,0), (0x0C,0), (0x0D,0), (0x490,0xFF), (0x747,0), (0x716,0), (0x6FF,0), (0x3A1,0)]

/-- The screen is at the start of page 10 and scrolls freely; the loader is at column 184 (page 11, column 8), at byte `$5E` of the object
list; the enemy list is at `$1D`, page 11; the area pointer is the bonus room's again. -/
def risenScreen : Layout := [(0x71A,0x0A), (0x71C,0), (0x71B,0x0A), (0x71D,0xFF), (0x723,0), (0x73D,0), (0x71F,0), (0x71E,0xFF), (0x725,0x0B), (0x726,8), (0x72C,0x5E),
  (0x739,0x1D), (0x73A,0x0B), (0x73B,0), (0x750,0xC2), (0x751,0), (0x752,0), (0x74E,1), (0x710,2), (0x75B,0), (0x75C,0), (0x75F,0), (0x760,0), (0x763,0),
  (0x773,0), (0x340,0), (0x722,1), (0x757,0), (0x758,0), (0x759,0), (0x746,0), (0x770,1), (0x772,3), (0x1FD,0xA5)]

/-- Two goombas, on page 10 at x = 208 and 232, y = 184, walking to the left; the other slots are empty. -/
def risenEnemies : Layout := [(0x0F,1), (0x10,1), (0x11,0), (0x12,0), (0x13,0), (0x14,0), (0x16,6), (0x17,6), (0x6E,0x0A), (0x6F,0x0A), (0x87,0xD0), (0x88,0xE8),
  (0xCF,0xB8), (0xD0,0xB8), (0xB6,1), (0xB7,1), (0x58,0xF8), (0x59,0xF8), (0x46,2), (0x47,2)]

def risenCells : Layout := risenPlayer ++ risenScreen ++ risenEnemies

private theorem arrival_cells : exactly Rise.arrival risenCells = true := by native_decide

/-- The level's cells at the first control on the surface. -/
theorem Risen.cells {c : Plan.Core} (h : Risen c) {a : UInt16} {v : UInt8} (m : (a, v) ∈ risenCells) : c.p.ram a = v :=
  (h.fits.exactly arrival_cells).atByte _ _ m

theorem Risen.screen {c : Plan.Core} (h : Risen c) : Scroll.screen c.p.ram = 2560 := by
  simp only [Scroll.screen, h.cells (a := 0x71A) (v := 0x0A) (by decide), h.cells (a := 0x71C) (v := 0) (by decide)]; decide

theorem Risen.ahead {c : Plan.Core} (h : Risen c) : ahead c.p.ram = 2944 := by
  simp only [Play.ahead, column, rest, h.cells (a := 0x71F) (v := 0) (by decide), h.cells (a := 0x725) (v := 0x0B) (by decide),
    h.cells (a := 0x726) (v := 8) (by decide), h.cells (a := 0x73D) (v := 0) (by decide)]
  decide

/-- The level loader is 2944 pixels in: the flagpole is not loaded. -/
theorem Risen.behind {c : Plan.Core} (h : Risen c) : Behind walk.listEnd 3066 c.p.ram :=
  ⟨by rw [h.cells (a := 0x72C) (v := 0x5E) (by decide), walk_end]; decide, by rw [h.ahead]; decide⟩

theorem Risen.lead {c : Plan.Core} (h : Risen c) : Lead 384 c.p.ram := by unfold Lead; rw [h.ahead, h.screen]; decide

private theorem arrival_time : ((gAt Rise.arrival.g 0x7F8).sub (.set [1,2,3,4,5,6,7,8,9]) && (gAt Rise.arrival.g 0x7F9).sub (below 10) &&
    (gAt Rise.arrival.g 0x7FA).sub (below 10) && (gAt Rise.arrival.g 0x787).sub (.set [0x18]) && (gAt Rise.arrival.g 0x762).sub (.set [0,5]) &&
    addends.all (fun a => (gAt Rise.arrival.g a).sub (.set [0])) && Play.slots.all fun a => (gAt Rise.arrival.g a).sub (.set [0])) = true := by native_decide

private theorem one_of {v u : UInt8} (h : (VS.set [v]).mem u = true) : u = v := by simpa [VS.mem] using h

/-- The game timer: the digits are digits, 100 units or more are left, and the control timer has just been set. The digits are those of
the way in less at most one unit for each 24 frames, but that is not said here. -/
theorem Risen.timer {c : Plan.Core} (h : Risen c) : Timer c.p.ram ∧ 100 ≤ Play.count c.p.ram ∧ c.p.ram 0x787 = 0x18 := by
  have t := arrival_time
  simp only [Bool.and_eq_true, List.all_eq_true] at t
  obtain ⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, _⟩, t5⟩, t6⟩ := t
  have g := h.fits.glob
  have d1 := VS.sub_sound t1 (g _)
  have d2 := below_lt (n := 10) (VS.sub_sound t2 (g _)) (by decide)
  have d3 := below_lt (n := 10) (VS.sub_sound t3 (g _)) (by decide)
  have d4 := one_of (VS.sub_sound t4 (g _))
  have e : 1 ≤ c.p.ram 0x7F8 ∧ c.p.ram 0x7F8 ≤ 9 := by
    simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at d1
    revert d1; generalize c.p.ram 0x7F8 = u; intro d1; bv_decide
  refine ⟨⟨⟨⟨e.2, ?_, ?_⟩, fun a ha => one_of (VS.sub_sound (t5 a ha) (g a)), fun a ha => ?_, ?_⟩, by rw [d4]; decide⟩, ?_, d4⟩
  · exact UInt8.le_iff_toNat_le.2 (Nat.le_of_lt_succ d2)
  · exact UInt8.le_iff_toNat_le.2 (Nat.le_of_lt_succ d3)
  · rw [one_of (VS.sub_sound (t6 a ha) (g a))]; decide
  · rw [h.cells (a := 0x0E) (v := 8) (by decide)]; decide
  · have := UInt8.le_iff_toNat_le.1 e.1
    have e1 : (1 : UInt8).toNat = 1 := rfl
    unfold Play.count; omega

/-- The other player's halfway page is 0 or 5. -/
theorem Risen.other {c : Plan.Core} (h : Risen c) : c.p.ram 0x762 = 0 ∨ c.p.ram 0x762 = 5 := by
  have t := arrival_time
  simp only [Bool.and_eq_true] at t
  simpa [VS.mem] using VS.sub_sound t.1.1.2 (h.fits.glob _)

#print axioms climb_as
#print axioms Risen.entry
#print axioms Risen.timer
end Smb.Level.Room
