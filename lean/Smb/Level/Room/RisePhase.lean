import Smb.Bound.SweepRisePhaseLeg
import Smb.Level.Room.SidePhase
import Smb.Level.Room.RiseCount
import Smb.Level.Play.ClockPhased

/-!
# The phase `$77F` from the side pipe back to the surface

`climb_phased_as`: of the 122 charges from `Exiting` to `Risen` one does not move `$77F`, the first run's second one (the run clears the
level), and at least 121 runs move it. With the side walk's 160 that makes 281 moves and one charge without, 282 in all (`rise_phased_as`).
The frame counter `$09` says how far the load is: it is 0 behind the first run and 120 in control, a run that moves `$77F` takes it up by one at most, and a
paused run leaves both.
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Plan Smb.Hardware Smb.Abs Smb.Mach Smb.Sim Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Pipe Smb.Level.Surface

/-! ## The first run

`exit_begins` does not say that no NMI can come behind the upload, so its proof is here once more. -/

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

/-- Up to the end of the upload. -/
theorem exit_sent {c d : Plan.Core} (h : Exiting c) (b : Begun c.p.ram d) : Reach d fun x => Code cart x.p ∧ Fits exiting x.p ∧ Sent c.p.ram x := by
  have g8 : (VS.set [0x10, 0x11, 0x14, 0x15]).mem (c.p.ram 0x778) = true := VS.sub_sound exit_nmi (h.fits.glob 0x778)
  have r := b.ram
  refine (sent b.here b.flags (by rw [r]; exact h.fits.byte exit_first)
    (by rw [r]; exact VS.sub_sound exit_masks (h.fits.glob 0x779))
    (by
      rw [r]; revert g8; generalize c.p.ram 0x778 = v
      simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
      bv_decide) (by rw [r]; exact h.bufs) (by rw [r]; exact h.fits.quiet exit_quiet)).mono ?_
  exact fun x S => ⟨S.here.code, exit_fits h.fits (r ▸ S), r ▸ S⟩

/-- **The first run** moves `$77F`, if `$747` is 0. -/
theorem exit_moves {c : Plan.Core} (h : Exiting c) (free : c.p.ram 0x747 = 0) (small : c.p.ram 0x77F ≤ 0x14) {n : Nat} {d : Plan.Core}
    (t : Tick pipeSpec c n d) : d.p.ram 0x77F = phaseDown (c.p.ram 0x77F) := by
  have e := pieces_end (E := Turned (fun _ => True) (fun _ => False) (c.p.ram 0x77F)) (exit_begins h).1 (fun d b => (exit_sent h b).bind ?_) t
  · exact (e.resolve_right fun h => h.2).1
  rintro x ⟨code, fit, S⟩
  refine (Reach.halt (J := fun r => ∀ i, (i != 0x77F && i != 0x747) = false → r i = x.p.ram i) Rise.exitPhased
    (fun m h => (Bool.and_eq_true_iff.1 h).1) (holding_writes x.p.ram) code S.here.nmiOff fit fun _ _ => rfl).bind ?_
  rintro y ⟨code', off', J, m, h, f, _⟩
  have y7 : y.p.ram 0x747 = 0 := (J _ (by decide)).trans ((S.same _ (by decide) (by decide) (by decide)).trans free)
  have yF : y.p.ram 0x77F = c.p.ram 0x77F := (J _ (by decide)).trans (S.same _ (by decide) (by decide) (by decide))
  have f' : Fits (unfrozen m.node) y.p := f.painted [(0x747, .set [0])] fun a t ht => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 ht)
    rw [y7]; rfl
  have go := tocks_go (Bool.and_eq_true_iff.1 h).2 code' off' f' (by rw [yF]; exact small)
  rw [yF] at go
  exact go.mono fun e p => p.ends (fun _ h => h) (fun _ _ _ _ => trivial) fun _ _ h _ => Bool.noConfusion h

/-! ## A run from a mask -/

private def sizeless : Bool := ([0, 1] : List UInt8).all fun v => ([0, 1, 2] : List UInt8).all fun w => Rise.base.all fun r => (sized v w r.2).sub r.2
private theorem rows_sizeless : sizeless = true := by native_decide

private theorem plain_row {v w : UInt8} (hv : v < 2) (hw : w < 3) {r : Ranked} (hr : r ∈ sizedRows v w Rise.base) :
    ∃ s ∈ Rise.base, s.1 = r.1 ∧ r.2.sub s.2 = true := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
  have a : v ∈ ([0, 1] : List UInt8) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; revert hv; bv_decide
  have b : w ∈ ([0, 1, 2] : List UInt8) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; revert hw; bv_decide
  exact ⟨s, hs, rfl, List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 rows_sizeless v a) w b) s hs⟩

private theorem rows_pos : Rise.base.all (fun r => decide (1 ≤ r.1)) = true := by native_decide

/-- Rank and frame counter. -/
theorem row_nine {v w : UInt8} (hv : v < 2) (hw : w < 3) {r : Ranked} (hr : r ∈ sizedRows v w Rise.base) {c : Plan.Core} (fit : Fits r.2 c.p) :
    1 ≤ r.1 ∧ r.1 + (c.p.ram 0x09).toNat = 120 ∧ c.p.ram 0x747 = 0 := by
  obtain ⟨s, hs, rank, sub⟩ := plain_row hv hw hr
  have fit := fit.mono sub
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 Rise.counted_rows s hs)
  refine ⟨rank ▸ of_decide_eq_true (List.all_eq_true.1 rows_pos s hs), ?_, fit.byte b⟩
  have g : (gAt s.2.g 0x09).mem (c.p.ram 0x09) = true := fit.glob 0x09
  split at a
  · rename_i u e
    rw [e] at g
    have e : c.p.ram 0x09 = u := by simpa [VS.mem] using g
    rw [e, ← rank]; exact beq_iff_eq.1 a
  · cases a

/-- What `Area.clock_phase` asks, of the masks in which he rises. -/
private def upMask (n : Node) : Bool := areaMask n ride.G ride.rels ride.world ride.level && (addends.all fun a => (gAt n.g a).sub (.set [0])) &&
  (Play.slots.all fun a => (gAt n.g a).sub (.set [0])) && eqByte n.g 0x746 0 && eqByte n.g 0x0E 7 &&
  [0x7F8, 0x7F9, 0x7FA].all fun a => (gAt n.g a).sub (below 10)
private theorem up_masks : (Rise.base.filter goesUp).all (fun r => upMask r.2) = true := by native_decide
private theorem ride_fits : ride.fitsClock = true := by native_decide

private theorem just {v u : UInt8} (h : (VS.set [v]).mem u = true) : u = v := by simpa [VS.mem] using h

theorem up_phase {r : Ranked} (hr : r ∈ Rise.base.filter goesUp) {c : Plan.Core} (code : Code cart c.p) (al : Aligned c) (fit : Fits r.2 c.p)
    (small : c.p.ram 0x77F ≤ 0x14) {n : Nat} {d : Plan.Core} (t : Tick pipeSpec c n d) : n = 1 ∧ PhaseStep c.p.ram d.p.ram := by
  have ok := List.all_eq_true.1 up_masks r hr
  simp only [upMask, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨ar, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩ := ok
  have e7 : c.p.ram 0x0E = 7 := fit.byte t4
  have g {a : UInt16} (h : a ∈ ([0x7F8, 0x7F9, 0x7FA] : List UInt16)) : c.p.ram a ≤ 9 :=
    UInt8.le_iff_toNat_le.2 (Nat.le_of_lt_succ (below_lt (n := 10) (VS.sub_sound (List.all_eq_true.1 t5 a h) (fit.glob a)) (by decide)))
  have timed : Timed c.p.ram := by
    refine ⟨⟨g (by simp), g (by simp), g (by simp)⟩, fun a ha => just (VS.sub_sound (List.all_eq_true.1 t1 a ha) (fit.glob a)), fun a ha => ?_, by rw [e7]; decide⟩
    rw [just (VS.sub_sound (List.all_eq_true.1 t2 a ha) (fit.glob a))]; decide
  have t' : Tick main.spec c n d := t
  exact Area.clock_phase ride_fits (fit.entry code al ar) timed (fit.byte t3) (by rw [e7]; decide) small t' (up_tick hr code al fit t).2.2

/-- **What a handler run from a mask does to `$77F`**: it moves it, or it leaves it and `$09`. It is one charge. -/
theorem climb_phase {v w : UInt8} (hv : v < 2) (hw : w < 3) {r : Ranked} (hr : r ∈ sizedRows v w Rise.base) {c : Plan.Core} (code : Code cart c.p)
    (al : Aligned c) (fit : Fits r.2 c.p) (small : c.p.ram 0x77F ≤ 0x14) {n : Nat} {d : Plan.Core} (t : Tick pipeSpec c n d) :
    n = 1 ∧ (d.p.ram 0x77F = phaseDown (c.p.ram 0x77F) ∨ (d.p.ram 0x77F = c.p.ram 0x77F ∧ d.p.ram 0x09 = c.p.ram 0x09)) := by
  have free := (row_nine hv hw hr fit).2.2
  obtain ⟨s, hs, _, sub⟩ := plain_row hv hw hr
  have fit := fit.mono sub
  cases up : goesUp s
  · exact early_moves (List.mem_filter.2 ⟨hs, by rw [up]; rfl⟩) code al fit small t
  · obtain ⟨one, st⟩ := up_phase (List.mem_filter.2 ⟨hs, up⟩) code al fit small t
    refine ⟨one, ?_⟩
    cases st with
    | moved a => exact .inl a
    | paused a b => exact .inr ⟨a, b⟩
    | frozen _ _ two => rw [free] at two; exact absurd two (by decide)

/-! ## The leg -/

private theorem arrival_nine : eqByte Rise.arrival.g 0x09 120 = true := by native_decide

theorem climb_phased_pipe {v w : UInt8} (hv : v < 2) (hw : w < 3) (T start k N E : Nat) :
    Leg pipeSpec T (fun q c => start ≤ q ∧ Exiting c ∧ Sized v w c ∧ Play.count c.p.ram = k ∧ c.p.ram 0x747 = 0 ∧ Phased N E q c.p.ram)
      fun q c => start + 122 ≤ q ∧ Risen c ∧ Sized v w c ∧ Play.count c.p.ram + 1 = k ∧ Phased (N + 121) (E + 1) q c.p.ram := by
  let Inv (q : Nat) (c : Plan.Core) : Prop := On (sizedRows v w Rise.base) (start + 122 - q) c ∧ Play.count c.p.ram = k ∧
    ∃ M, N + 1 + (c.p.ram 0x09).toNat ≤ M ∧ Phased M (E + 1) q c.p.ram
  refine Leg.comp (B := Inv) ?_ ?_
  · refine Leg.of_inv _ (fun _ _ h => h) (fun _ _ _ h => (first_exit h.2.1 h.2.2.1).1) fun q c n d _ h t _ => .inr ?_
    obtain ⟨hq, ex, sz, u, free, ph⟩ := h
    have same := first_count ex t
    have mv := exit_moves ex free ph.small t
    have short : n ≤ 2 := by
      obtain ⟨_, _, _, _, _, _, _, _, x⟩ := t
      rcases x with x | x <;> omega
    rcases (first_exit ex sz).2 n d t with ⟨a, _⟩ | ⟨a, b, r, hr, le, f⟩
    · omega
    · have nine := (row_nine hv hw hr f).2.1
      obtain rfl : n = 2 := by omega
      exact .inl ⟨⟨a, b, r, hr, by omega, f⟩, same.trans u, N + 1, by omega, ph.moved mv 1⟩
  · refine Leg.of_inv _ (fun _ _ h => h) (fun q c _ h => ?_) fun q c n d _ h t _ => ?_
    · obtain ⟨⟨code, al, r, hr, _, fit⟩, _⟩ := h
      exact (rise_run (List.all_eq_true.1 (Rise.valid hv hw).2 r hr) code al fit).1
    · obtain ⟨⟨code, al, r, hr, le, fit⟩, u, M, hM, ph⟩ := h
      obtain ⟨c1, c2⟩ := row_count hv hw hr code al fit t
      obtain ⟨rfl, st⟩ := climb_phase hv hw hr code al fit ph.small t
      obtain ⟨pos, nine, _⟩ := row_nine hv hw hr fit
      rcases (rise_run (List.all_eq_true.1 (Rise.valid hv hw).2 r hr) code al fit).2 1 d t with ⟨x, y⟩ | ⟨x, y, r', hr', le', z⟩
      · obtain ⟨y1, y2⟩ := arrived_risen hv hw y
        have d9 : (d.p.ram 0x09).toNat = 120 := by rw [y1.fits.byte arrival_nine]; rfl
        rcases st with mv | ⟨_, e9⟩
        · exact .inr ⟨by omega, y1, y2, (c2 x y1).trans u, (ph.moved mv 0).mono (by omega) (by omega)⟩
        · rw [e9] at d9; omega
      · have on : On (sizedRows v w Rise.base) (start + 122 - (q + 1)) d := ⟨x, y, r', hr', by omega, z⟩
        have nine' := (row_nine hv hw hr' z).2.1
        refine .inl ⟨on, (c1 _ on).trans u, ?_⟩
        rcases st with mv | ⟨e, e9⟩
        · exact ⟨M + 1, by omega, ph.moved mv 0⟩
        · exact ⟨M, by rw [e9]; exact hM, (ph.stayed e 1).mono (Nat.le_refl _) (by omega)⟩

/-- **The load and the way up, with the phase.** -/
theorem climb_phased_as {v w : UInt8} (hv : v < 2) (hw : w < 3) (T start k N E : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Exiting c ∧ Sized v w c ∧ Play.count c.p.ram = k ∧ c.p.ram 0x747 = 0 ∧ Phased N E q c.p.ram)
      fun q c => start + 122 ≤ q ∧ Risen c ∧ Sized v w c ∧ Play.count c.p.ram + 1 = k ∧ Phased (N + 121) (E + 1) q c.p.ram :=
  leg_level (climb_phased_pipe hv hw T start k N E)

/-- **From the bonus room to the surface, with the game timer and the phase.** Of the 282 charges at least, 281 move `$77F` and one does not. -/
theorem rise_phased_as {v w : UInt8} (hv : v < 2) (hw : w < 3) (T start k N E : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Siding c ∧ Sized v w c ∧ Play.count c.p.ram = k ∧ c.p.ram 0x747 = 0 ∧ Phased N E q c.p.ram)
      fun q c => start + 282 ≤ q ∧ Risen c ∧ Sized v w c ∧ Play.count c.p.ram + 1 = k ∧ Phased (N + 281) (E + 1) q c.p.ram :=
  Leg.comp ((side_phased_as T start k N E).mono (fun _ _ h => h) fun _ _ _ h => .inl h) (climb_phased_as hv hw T (start + 160) k (N + 160) E)

#print axioms rise_phased_as
end Smb.Level.Room
