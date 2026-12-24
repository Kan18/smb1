import Smb.Bound.SweepRoomLeg
import Smb.Bound.SweepUpload

/-!
# The load of 1-1's bonus room

From the end of the pipe descent (`Leaving`) to the first normal control in the room (`RoomStart`). Every handler run on the way
is safe, 1-1 is not left, no other pipe is entered, and control takes at least 43 charges. The game can be paused as soon as the
entrance runs, for as long as the player likes.
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Plan Smb.Hardware Smb.Abs Smb.Mach Smb.Sim Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Pipe

/-! ## From the pipe goal to the level's -/

theorem safe_level {c : Plan.Core} (h : Safe pipeSpec c) : Safe oneOne c := fun δ _ t e k i cl =>
  let ⟨a, b, o⟩ := h δ t e k i cl
  ⟨a, b, (Bool.or_eq_false_iff.1 o).1⟩

/-- A leg without a pipe entry is a leg of the level. -/
theorem leg_level {T : Nat} {A E : Cls} (h : Leg pipeSpec T A E) : Leg oneOne T A E := by
  intro q₀ c₀ a q c path lt ne
  refine safe_level (h q₀ c₀ a q c ?_ lt ne)
  clear lt ne
  induction path with
  | start => exact .start
  | tick _ ne t ih => exact .tick ih ne t

/-! ## The two ends -/

/-- The descent is over: mode 1, task 0, and the area pointer is the room's (`$750 = $C2`). The next handler run clears the
level. What is fixed besides the sound cells is in `leaveCells`; everything else may have any value. -/
structure Leaving (c : Plan.Core) : Prop where
  code : Code cart c.p
  aligned : Aligned c
  fits : Fits (entry leaveG) c.p
  bufs : Committed.Committed 52 33 c.p.ram

/-- The first normal control in the room. `RoomLoad.arrival` gives nearly every cell of the level exactly, see `RoomStart.cells`. -/
structure RoomStart (c : Plan.Core) : Prop where
  code : Code cart c.p
  aligned : Aligned c
  fits : Fits RoomLoad.arrival c.p

theorem Leaving.mode {c : Plan.Core} (h : Leaving c) : c.p.ram 0x770 = 1 ∧ c.p.ram 0x772 = 0 ∧ c.p.ram 0x750 = 0xC2 :=
  ⟨h.fits.byte (by native_decide), h.fits.byte (by native_decide), h.fits.byte (by native_decide)⟩

/-- He has size `v` (`$754`: 0 is big) and status `w` (`$756`). -/
def Sized (v w : UInt8) (c : Plan.Core) : Prop := c.p.ram 0x754 = v ∧ c.p.ram 0x756 = w

theorem below_lt {n : Nat} {v : UInt8} (h : (below n).mem v = true) (hn : n ≤ 256) : v.toNat < n := by
  simp only [below, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at h
  obtain ⟨k, hk, rfl⟩ := h
  simpa [Nat.toUInt8, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hk hn)] using hk

private theorem leave_sizes : ((gAt (entry leaveG).g 0x754).sub (below 2) && (gAt (entry leaveG).g 0x756).sub (below 3)) = true := by native_decide

theorem Leaving.sizes {c : Plan.Core} (h : Leaving c) : c.p.ram 0x754 < 2 ∧ c.p.ram 0x756 < 3 := by
  have s := Bool.and_eq_true_iff.1 leave_sizes
  exact ⟨UInt8.lt_iff_toNat_lt.2 (below_lt (VS.sub_sound s.1 (h.fits.glob _)) (by decide)),
    UInt8.lt_iff_toNat_lt.2 (below_lt (VS.sub_sound s.2 (h.fits.glob _)) (by decide))⟩

/-! ## The first run -/

private theorem leave_quiet : Smb.Bound.Sweep.quiet (entry leaveG).g = true := by native_decide
private theorem leave_entry : entryOk (entry leaveG) = true := by native_decide
private theorem leave_first : eqByte (entry leaveG).g 0x773 0 = true := by native_decide
private theorem leave_masks : (gAt (entry leaveG).g 0x779).sub masks779 = true := by native_decide
private theorem leave_nmi : (gAt (entry leaveG).g 0x778).sub (.set [0x10, 0x11, 0x14, 0x15]) = true := by native_decide
private theorem leave_779 : masks779.sub (gAt leaveG 0x779) = true := by native_decide
private theorem leave_size : leaveG.size ≤ 0x800 := by native_decide

/-- The cells the upload writes, with what is known of them behind it. -/
def sentCells : Cells := (0x778, .set [0x10, 0x11, 0x14, 0x15]) :: forget [0, 1, 0x1F8, 0x1F9, 0x1FA, 0x1FB, 0x1FC]

private theorem leaving_is : leaving = between 0x80C6 regP (paint leaveG sentCells) := rfl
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
attribute [local irreducible] leaveG sentCells

/-- What is known behind the upload. -/
private theorem leave_fits {r : Plain} {x : Plan.Core} (h : Fits (entry leaveG) r) (S : Sent r.ram x) : Fits leaving x.p := by
  rw [leaving_is]
  have old : ∀ a, (gAt leaveG a).mem (r.ram a) = true := fun a => by have := h.glob a; rwa [entry_g] at this
  refine ⟨S.here.pc, S.here.sp, rfl, rfl, rfl, plain_regP S.flags, S.here.i, S.here.bad, by simp [Node.view], fun a => ?_, by simp⟩
  show (gAt (paint leaveG sentCells) a).mem (x.p.ram a) = true
  refine paint_mem (fun t ht => ?_) fun no => ?_
  · rcases sent_mem ht with ⟨rfl, rfl⟩ | rfl
    · refine ctrl_mem (VS.sub_sound leave_nmi ?_) S.ctrl
      rw [entry_g]; exact old _
    · rfl
  · by_cases e9 : a = 0x779
    · rw [e9]; exact VS.sub_sound leave_779 S.mask
    by_cases lt : a < 0x800
    · rw [S.same a lt (fun hm => (sent_all a hm).elim e9 (no _)) fun e => no _ (by rw [e]; exact sent_ctrl)]
      exact old a
    · rw [gAt_out leave_size lt]; rfl
end

/-- Up to the end of the upload. -/
theorem first_sent {c d : Plan.Core} (h : Leaving c) (b : Begun c.p.ram d) :
    Reach d fun x => Code cart x.p ∧ Fits leaving x.p ∧ Sent c.p.ram x := by
  have g8 : (VS.set [0x10, 0x11, 0x14, 0x15]).mem (c.p.ram 0x778) = true := VS.sub_sound leave_nmi (h.fits.glob 0x778)
  have r := b.ram
  refine (sent b.here b.flags (by rw [r]; exact h.fits.byte leave_first)
    (by rw [r]; exact VS.sub_sound leave_masks (h.fits.glob 0x779))
    (by
      rw [r]; revert g8; generalize c.p.ram 0x778 = v
      simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
      bv_decide) (by rw [r]; exact h.bufs) (by rw [r]; exact h.fits.quiet leave_quiet)).mono ?_
  exact fun x S => ⟨S.here.code, leave_fits h.fits (r ▸ S), r ▸ S⟩

theorem Leaving.enter {c : Plan.Core} (h : Leaving c) : Enter c := h.fits.enter leave_entry h.code h.aligned (h.fits.quiet leave_quiet)

/-- The run that clears the level and starts the load. -/
theorem first_load {v w : UInt8} {c : Plan.Core} (h : Leaving c) (z : Sized v w c) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d →
      (43 ≤ n ∧ RoomArrived (sized v w RoomLoad.arrival) d) ∨ On (fallRows v w) (43 - n) d := by
  have lt := h.sizes
  rw [z.1, z.2] at lt
  obtain ⟨chk, post⟩ := sweeps_check (Bool.and_eq_true_iff.1 (RoomLoad.valid lt.1 lt.2)).1
  have run := in_pieces (R := fun m => paysRoom (sized v w RoomLoad.arrival) (fallRows v w) 43 m = true) (U := fun u => u = sized v w leaving)
    (fuel := 60000) (ord := tuned (melody silent) roomOrd) h.enter (fun d b => ?_) fun u hu => by subst hu; exact ⟨chk, post⟩
  · refine ⟨run.1, fun n d t => ?_⟩
    obtain ⟨m, hm, cost, code, fit, al⟩ := run.2 n d t
    exact pays_room hm code al fit cost t.pos
  refine (first_sent h b).mono ?_
  rintro x ⟨code, fit, S⟩
  refine ⟨code, _, rfl, fit.sized ?_ ?_⟩
  · rw [S.same _ (by decide) sent_far.1 (by decide)]; exact z.1
  · rw [S.same _ (by decide) sent_far.2 (by decide)]; exact z.2

/-! ## The leg -/

private theorem arrival_sizes : ([0, 1] : List UInt8).all (fun v => ([0, 1, 2] : List UInt8).all fun w =>
    let n := sized v w RoomLoad.arrival
    n.sub RoomLoad.arrival && eqByte n.g 0x754 v && eqByte n.g 0x756 w) = true := by native_decide

theorem arrived_start {v w : UInt8} (hv : v < 2) (hw : w < 3) {c : Plan.Core} (h : RoomArrived (sized v w RoomLoad.arrival) c) :
    RoomStart c ∧ Sized v w c := by
  have a : v ∈ ([0, 1] : List UInt8) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; revert hv; bv_decide
  have b : w ∈ ([0, 1, 2] : List UInt8) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; revert hw; bv_decide
  have s := List.all_eq_true.1 (List.all_eq_true.1 arrival_sizes v a) w b
  simp only [Bool.and_eq_true] at s
  exact ⟨⟨h.code, h.aligned, h.fits.mono s.1.1⟩, h.fits.byte s.1.2, h.fits.byte s.2⟩

theorem load_pipe {v w : UInt8} (hv : v < 2) (hw : w < 3) (T start : Nat) :
    Leg pipeSpec T (fun q c => start ≤ q ∧ Leaving c ∧ Sized v w c) fun q c => start + 43 ≤ q ∧ RoomStart c ∧ Sized v w c := by
  refine Leg.comp (B := fun q c => On (fallRows v w) (start + 43 - q) c) ?_
    ((fall_leg hv hw T (start + 43)).mono (fun _ _ h => h) fun _ _ _ h => ⟨h.1, arrived_start hv hw h.2⟩)
  refine Leg.of_inv _ (fun _ _ h => h) (fun _ _ _ h => (first_load h.2.1 h.2.2).1) fun q c n d _ h t _ => .inr ?_
  rcases (first_load h.2.1 h.2.2).2 n d t with ⟨a, b⟩ | ⟨a, b, r, hr, le, f⟩
  · exact .inr ⟨by omega, arrived_start hv hw b⟩
  · exact .inl ⟨a, b, r, hr, by omega, f⟩

/-- **The load of the room, with his size and status.** Every handler run from the end of the descent to control in the room is
safe, however long it takes and whatever is pressed, and control is at least 43 charges away. -/
theorem room_load_as {v w : UInt8} (hv : v < 2) (hw : w < 3) (T start : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Leaving c ∧ Sized v w c) fun q c => start + 43 ≤ q ∧ RoomStart c ∧ Sized v w c :=
  leg_level (load_pipe hv hw T start)

/-- **The load of the room.** -/
theorem room_load (T start : Nat) : Leg oneOne T (fun q c => start ≤ q ∧ Leaving c) fun q c => start + 43 ≤ q ∧ RoomStart c := by
  intro q₀ c₀ a
  have lt := a.2.sizes
  exact (room_load_as lt.1 lt.2 T start).mono (A' := fun q c => start ≤ q ∧ Leaving c ∧ Sized _ _ c) (fun _ _ h => h)
    (fun _ _ _ h => ⟨h.1, h.2.1⟩) q₀ c₀ ⟨a.1, a.2, rfl, rfl⟩

/-! ## What the start of play in the room is -/

private theorem arrival_ready : roomReady RoomLoad.arrival = true := by native_decide

/-- The state satisfies the condition of play in the room. -/
theorem RoomStart.entry {c : Plan.Core} (h : RoomStart c) : Entry openRoom.Between c := by
  have r := (Bool.and_eq_true_iff.1 arrival_ready).2
  exact h.fits.entry h.code h.aligned r

/-- He is in control (`$0E`), in the air and falling (`$1D`), on page 0 at x = 24 and y = 48, without speed to the side and
with 2 down; no button counts as held (`$0A` to `$0D`). -/
def startPlayer : Layout := [(0x0E,8), (0x1D,2), (0x6D,0), (0x86,0x18), (0xB5,1), (0xCE,0x30), (0x57,0), (0x9F,2), (0x416,0x68), (0x433,0x58),
  (0x400,0), (0x705,0), (0x33,1), (0x45,0), (0x700,0), (0x701,1), (0x702,0x30), (0x703,0), (0x704,0), (0x709,0x28), (0x70A,0x28), (0x714,0),
  (0x0A,0), (0x0B,0), (0x0C,0), (0x0D,0), (0x490,0xFF), (0x747,0), (0x716,0)]

/-- The screen is at the start of the room and locked, the loader is done, no enemy is there, and the area pointer is the one the
side pipe takes (`$750 = $A5`, page 10). -/
def startScreen : Layout := [(0x71A,0), (0x71C,0), (0x71D,0xFF), (0x723,1), (0x725,1), (0x726,8), (0x728,0), (0x71E,0xFF), (0x71F,0), (0x73C,0x0C),
  (0x6A0,0x18), (0x6A1,0), (0x750,0xA5), (0x751,0x0A), (0x752,0), (0x74E,2), (0x710,1), (0x0F,0), (0x10,0), (0x11,0), (0x12,0), (0x13,0), (0x14,0),
  (0x773,0), (0x340,0), (0x757,0), (0x758,0), (0x759,0), (0x760,0)]

/-- The timers: all of `$780` to `$7A1` are 0 except the game timer's (`$787`) and `$789`. -/
def startTimers : Layout := [(0x787,0x18), (0x789,0x17)] ++
  ((List.range 0x22).map fun i => (0x780 + i.toUInt16, 0)).filter fun c => c.1 != 0x787 && c.1 != 0x789

private theorem arrival_cells : exactly RoomLoad.arrival (startPlayer ++ startScreen ++ startTimers) = true := by native_decide

/-- The level's cells at the start of play in the room. -/
theorem RoomStart.cells {c : Plan.Core} (h : RoomStart c) {a : UInt16} {v : UInt8} (m : (a, v) ∈ startPlayer ++ startScreen ++ startTimers) :
    c.p.ram a = v := (h.fits.exactly arrival_cells).atByte _ _ m

#print axioms room_load_as
#print axioms room_load
end Smb.Level.Room
