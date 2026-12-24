import Smb.Bound.SweepTape
import Smb.Bound.SweepOverLeg

/-!
# From the check of the demo to its handler runs

`InTape c`: a state of the demo from which the checks reach the end of it. `Home c`: the title begins again, or the console has
just been switched on. `tape_run` is one handler run of the demo.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Mach Smb.Hardware Smb.Slice Smb.Level Smb.Sim
open Smb.Level.Pipe

/-- Masks from which the demo is followed to its end. -/
inductive Tape : List Node → Prop
  | done : Tape []
  | frame {o : Order} {rows : List Node} : (tapeFrame o rows).1 = true → Tape (tapeFrame o rows).2 → Tape rows
  | sub {rows dst : List Node} : (rows.all fun r => dst.any (r.sub ·)) = true → Tape dst → Tape rows

theorem Tape.cover {rows dst : List Node} (h : (rows.all fun r => dst.any (r.sub ·)) = true) {p : Plain} (c : Covered rows p) : Covered dst p := by
  obtain ⟨r, hr, f⟩ := c
  obtain ⟨d, hd, s⟩ := List.any_eq_true.1 (List.all_eq_true.1 h r hr)
  exact ⟨d, hd, f.mono s⟩

/-- The demo goes on from here. -/
def InTape (c : Plan.Core) : Prop := Code cart c.p ∧ Aligned c ∧ ∃ rows, Tape rows ∧ Covered rows c.p

/-- The next handler run clears the game for the title. -/
def Home (c : Plan.Core) : Prop := Code cart c.p ∧ Aligned c ∧ ∃ o e, resets o e = true ∧ Fits e c.p

theorem frame_ok {o : Order} {rows : List Node} (h : (tapeFrame o rows).1 = true) {r : Node} (hr : r ∈ rows) :
    sweeps (fun m => (tapeFrame o rows).2.any ((entry m.node.g).sub ·) || resets o (entry m.node.g)) o 60000 r = true := by
  have h := List.all_eq_true.1 (show (rows.map (run (ordered o) 60000)).all _ = true from h) _ (List.mem_map.2 ⟨r, hr, rfl⟩)
  exact h

/-- Behind `sub` steps there is a frame. -/
theorem Tape.next {rows : List Node} (h : Tape rows) {p : Plain} (c : Covered rows p) :
    ∃ o rows', (tapeFrame o rows').1 = true ∧ Tape (tapeFrame o rows').2 ∧ Covered rows' p := by
  induction h with
  | done => obtain ⟨_, h, _⟩ := c; cases h
  | frame ok next _ => exact ⟨_, _, ok, next, c⟩
  | sub h _ ih => exact ih (Tape.cover h c)

/-- **A handler run of the demo.** -/
theorem tape_run {c : Plan.Core} (h : InTape c) : Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → InTape d ∨ Home d := by
  obtain ⟨code, _, _, tape, cov⟩ := h
  obtain ⟨o, rows, ok, next, r, hr, fit⟩ := tape.next cov
  obtain ⟨safe, step⟩ := sweep_run (frame_ok ok hr) code fit
  refine ⟨safe, fun n d t => ?_⟩
  obtain ⟨m, h, _, code', al', f⟩ := step n d t
  rcases Bool.or_eq_true_iff.1 h with h | h
  · obtain ⟨x, hx, s⟩ := List.any_eq_true.1 h
    exact .inl ⟨code', al', _, next, x, hx, f.mono s⟩
  · exact .inr ⟨code', al', o, _, h, f⟩

/-- The checks of one stretch, in front of the masks `dst` that the next stretch starts from. -/
theorem runTape_sound {dst : List Node} (last : Tape dst) : ∀ {n : Nat} {db : Index cart} {rows : List Node}, runTape dst n db rows = true → Tape rows
  | 0, _, _, h => .sub h last
  | n+1, db, rows, h => by
    rw [runTape, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h, h'⟩
    · rw [List.isEmpty_iff.1 h]; exact .done
    · exact .frame h (runTape_sound last h')

/-- What is known of the state at the start of the title, behind the upload. -/
theorem home_reach {c : Plan.Core} (h : Home c) :
    Enter c ∧ ∀ d, Begun c.p.ram d → Reach d fun e => Code cart e.p ∧ ∃ u, u = homeNode ∧ Fits u e.p := by
  obtain ⟨code, al, o, e, ok, fit⟩ := h
  simp only [resets, Bool.and_eq_true] at ok
  obtain ⟨⟨ent, still⟩, chk⟩ := ok
  refine ⟨fit.enter ent code al (fit.quiet still), fun d b => ?_⟩
  refine (Reach.sweep chk (fun m h => ?_) b.here.code b.here.nmiOff (b.fits fit.glob)).mono ?_
  · simp only [Bool.and_eq_true] at h; exact h.1
  · rintro x ⟨code', _, m, _, h, f⟩
    simp only [Bool.and_eq_true] at h
    exact ⟨code', _, rfl, f.mono h.2⟩

/-- **The handler run that clears the game**, from one sweep that starts behind the upload. -/
theorem home_run {post : Mark → Bool} {ord : Order} {fuel : Nat} (ok : sweeps post ord fuel homeNode = true) {c : Plan.Core} (h : Home c) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → ∃ m, post m = true ∧ Code cart d.p ∧ Aligned d ∧ Fits (entry m.node.g) d.p := by
  obtain ⟨ent, body⟩ := home_reach h
  obtain ⟨chk, good⟩ := sweeps_check ok
  have run := in_pieces (R := fun m => post m = true) (U := fun u => u = homeNode) (fuel := fuel) (ord := ord) ent body
    fun u hu => by subst hu; exact ⟨chk, good⟩
  refine ⟨run.1, fun n d t => ?_⟩
  obtain ⟨m, hm, _, code, fit, al⟩ := run.2 n d t
  exact ⟨m, hm, code, al, fit⟩

end Smb.Bound.Sweep
