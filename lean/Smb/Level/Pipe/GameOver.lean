import Smb.Level.Pipe.Reload
import Smb.Bound.SweepOverLeg

/-!
# After the last life

`Ending` is mode 3, task 0. The game over follows, then the other player's level load, or the title. From the title a new
game can start; the demo cannot, for its timer is set to 24 when the game is cleared and that lasts more than 366 handler
runs. All this is safe until charge 530, and control comes back only as `Restart`.
-/
namespace Smb.Level.Pipe
open Smb.Bound.Sweep Smb.Plan Smb.Hardware Smb.Abs Smb.Mach Smb.Sim Smb.Sum Smb.Level Smb.Level.Play

/-- `overG` with `$75B` = 0: the halfway page of the player who has lost. -/
def lastG : Global := paint overG [(0x75B, .set [0])]

private def sentCells : Cells := (0x778, .set [0x10, 0x11, 0x14, 0x15]) :: forget [0, 1, 0x1F8, 0x1F9, 0x1FA, 0x1FB, 0x1FC]

/-- Behind the upload. -/
def lastNode : Node := between 0x80C6 regP (paint lastG sentCells)

theorem last_run_checked : sweeps (fun m => among Over.overs (entry m.node.g)) (tuned (melody eventNo) overOrd) 60000 lastNode = true := by
  native_decide

private theorem last_quiet : Smb.Bound.Sweep.quiet (entry lastG).g = true := by native_decide
private theorem last_entry : entryOk (entry lastG) = true := by native_decide
private theorem last_first : eqByte (entry lastG).g 0x773 0 = true := by native_decide
private theorem last_masks : (gAt (entry lastG).g 0x779).sub masks779 = true := by native_decide
private theorem last_nmi : (gAt (entry lastG).g 0x778).sub (.set [0x10, 0x11, 0x14, 0x15]) = true := by native_decide
private theorem last_779 : masks779.sub (gAt lastG 0x779) = true := by native_decide
private theorem last_size : lastG.size ≤ 0x800 := by native_decide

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
private theorem entry_g (g : Global) : (entry g).g = g := rfl
private theorem last_is : lastNode = between 0x80C6 regP (paint lastG sentCells) := rfl

section
attribute [local irreducible] lastG sentCells

private theorem last_fits {r : Plain} {x : Plan.Core} (h : Fits (entry lastG) r) (S : Sent r.ram x) : Fits lastNode x.p := by
  rw [last_is]
  have old : ∀ a, (gAt lastG a).mem (r.ram a) = true := fun a => by have := h.glob a; rwa [entry_g] at this
  refine ⟨S.here.pc, S.here.sp, rfl, rfl, rfl, plain_regP S.flags, S.here.i, S.here.bad, by simp [Node.view], fun a => ?_, by simp⟩
  show (gAt (paint lastG sentCells) a).mem (x.p.ram a) = true
  refine paint_mem (fun t ht => ?_) fun no => ?_
  · rcases sent_mem ht with ⟨rfl, rfl⟩ | rfl
    · refine ctrl_mem (VS.sub_sound last_nmi ?_) S.ctrl
      rw [entry_g]; exact old _
    · rfl
  · by_cases e9 : a = 0x779
    · rw [e9]; exact VS.sub_sound last_779 S.mask
    by_cases lt : a < 0x800
    · rw [S.same a lt (fun hm => (sent_all a hm).elim e9 (no _)) fun e => no _ (by rw [e]; exact sent_ctrl)]
      exact old a
    · rw [gAt_out last_size lt]; rfl
end

private theorem entry_paint (g : Global) (l : Cells) : entry (paint g l) = ⟨(entry g).reg, paint (entry g).g l⟩ := rfl

private theorem half_mem {r : Ram} (half : r 0x75B = 0) : ∀ a t, (a, t) ∈ ([(0x75B, .set [0])] : Cells) → t.mem (r a) = true := by
  intro a t ht
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 ht)
  simp [VS.mem, half]

theorem Ending.last {c : Plan.Core} (h : Ending c) (half : c.p.ram 0x75B = 0) : Fits (entry lastG) c.p := by
  have f := h.fits
  unfold lastG
  generalize overG = g at f ⊢
  rw [entry_paint]
  exact f.painted _ (half_mem half)

/-- The first handler run of the game over. -/
theorem first_over {c : Plan.Core} (h : Ending c) (half : c.p.ram 0x75B = 0) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → ∀ q, Lost q d := by
  have fits := h.last half
  have q : pipeSpec.out c.p.ram = false := fits.quiet last_quiet
  have start : Enter c := fits.enter last_entry h.code h.aligned q
  obtain ⟨chk, post⟩ := sweeps_check last_run_checked
  have g8 : (VS.set [0x10, 0x11, 0x14, 0x15]).mem (c.p.ram 0x778) = true := VS.sub_sound last_nmi (fits.glob 0x778)
  have run := in_pieces (R := fun m => among Over.overs (entry m.node.g) = true) (U := fun u => u = lastNode) (fuel := 60000)
    (ord := tuned (melody eventNo) overOrd) start (fun d b => ?_) fun u hu => by subst hu; exact ⟨chk, post⟩
  · refine ⟨run.1, fun n d t q => ?_⟩
    obtain ⟨m, hm, _, code, fit, al⟩ := run.2 n d t
    exact .over code al (among_sound hm fit)
  have r := b.ram
  refine (sent b.here b.flags (by rw [r]; exact fits.byte last_first)
    (by rw [r]; exact VS.sub_sound last_masks (fits.glob 0x779))
    (by
      rw [r]; revert g8; generalize c.p.ram 0x778 = v
      simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
      bv_decide) (by rw [r]; exact h.bufs) (by rw [r]; exact q)).mono ?_
  exact fun x S => ⟨S.here.code, _, rfl, last_fits fits (r ▸ S)⟩

/-- **From the last life to charge 530.** Whatever is pressed every handler run is safe, no pipe is entered and 1-1 is not
left, and the first normal control is `Restart`: the other player's, or that of a new game. -/
theorem ending_half : Leg pipeSpec 530 (fun q c => 164 ≤ q ∧ Ending c ∧ c.p.ram 0x75B = 0) fun q c => 164 ≤ q ∧ Restart c := by
  refine Leg.of_inv (fun q c => 164 ≤ q ∧ ((Ending c ∧ c.p.ram 0x75B = 0) ∨ Lost q c)) (fun _ _ h => ⟨h.1, .inl h.2⟩) (fun q c lt h => ?_)
    fun q c n d lt h t _ => ?_
  · rcases h.2 with e | l
    · exact (first_over e.1 e.2).1
    · exact (lost_run lt (by omega) l).1
  · rcases h.2 with e | l
    · exact .inl ⟨by omega, .inr ((first_over e.1 e.2).2 n d t _)⟩
    · rcases (lost_run lt (by omega) l).2 n d t with x | x
      · exact .inl ⟨by omega, .inr x⟩
      · exact .inr ⟨by omega, x⟩

/-- The same from any `Ending`, once the area's condition says `$75B` = 0. The hypothesis is then `by native_decide`: it needs
`global 75b 0` and `pin 75b 75b` in pipecap.cfg. -/
theorem ending_of (half : eqByte (entry overG).g 0x75B 0 = true) :
    Leg pipeSpec 530 (fun q c => 164 ≤ q ∧ Ending c) fun q c => 164 ≤ q ∧ Restart c :=
  ending_half.mono (fun _ _ h => ⟨h.1, h.2, h.2.fits.byte half⟩) fun _ _ _ h => h

#print axioms ending_half
#print axioms ending_of
end Smb.Level.Pipe
