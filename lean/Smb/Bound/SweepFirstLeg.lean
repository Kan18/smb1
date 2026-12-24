import Smb.Bound.SweepFirstOrder
import Smb.Bound.SweepOverLeg

/-!
# From the masks of a new game to its first control

`Loading c`: a mask of `First.rows` fits. `load_run`: a handler run from there is safe, and either the load goes on or control
is there, in the state of `Landing` and `Fresh`.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe Smb.Level.Play

/-- The start of a new game: the values of `freshLayout`. -/
def Fresh (c : Plan.Core) : Prop := Has c.p.ram freshLayout

/-- The first control of a new game. -/
structure FreshStart (c : Plan.Core) : Prop where
  landing : Landing c
  restart : Restart c
  fresh : Fresh c

def Loading (c : Plan.Core) : Prop := Code cart c.p ∧ Aligned c ∧ ∃ r ∈ First.rows, Fits r c.p

theorem settles_sound {m : Mark} (h : settles First.rows m = true) {c : Plan.Core} (code : Code cart c.p) (al : Aligned c)
    (fit : Fits (entry m.node.g) c.p) : Loading c ∨ FreshStart c := by
  simp only [settles, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨hand, again⟩, new⟩ | h
  · have f : Fresh c := fit.exactly new
    have l := delivers_landing _ _ code al fit hand
    exact .inr ⟨l, ⟨code, al, ⟨_, fit, again⟩, l.plain.atByte _ _ (by decide)⟩, f⟩
  · obtain ⟨x, hx, f⟩ := parts_fit fit
    exact .inl ⟨code, al, among_sound (l := First.rows) (List.all_eq_true.1 h x hx) f⟩

/-- **One handler run of a load**, for any end that the check shows. -/
theorem load_with {post : Mark → Bool} {r : Node} (ok : loadOk post r = true) {c : Plan.Core} (code : Code cart c.p) (al : Aligned c)
    (fit : Fits r c.p) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → ∃ m, post m = true ∧ Code cart d.p ∧ Aligned d ∧ Fits (entry m.node.g) d.p := by
  unfold loadOk at ok
  split at ok
  · simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨ent, still⟩, chk⟩ := ok
    have run := in_pieces (R := fun m => post m = true) (U := fun u => sweeps post playing 60000 u = true)
      (fuel := 60000) (ord := playing) (fit.enter ent code al (fit.quiet still)) (fun d b => ?_) fun u hu => sweeps_check hu
    · refine ⟨run.1, fun n d t => ?_⟩
      obtain ⟨m, hm, _, code', fit', al'⟩ := run.2 n d t
      exact ⟨m, hm, code', al', fit'⟩
    · refine (Reach.sweep chk (fun m h => ?_) b.here.code b.here.nmiOff (b.fits fit.glob)).bind ?_
      · simp only [Bool.and_eq_true] at h; exact h.1.1
      · rintro e ⟨code', off, m, _, h, f⟩
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨_, door⟩, next⟩ := h
        rw [born_door] at door
        obtain ⟨size, h1, h2, h3, h4, h5⟩ := f.hears code' off door
        exact (hear born_hear rfl rfl h1 h2 h3 h4 h5).mono fun x hx => ⟨hx.here.code, _, next, hx.fits size f.glob⟩
  · obtain ⟨safe, step⟩ := sweep_run ok code fit
    refine ⟨safe, fun n d t => ?_⟩
    obtain ⟨m, h, _, code', al', f⟩ := step n d t
    exact ⟨m, h, code', al', f⟩

theorem load_run (valid : First.rows.all (loadOk (settles First.rows)) = true) {c : Plan.Core} (h : Loading c) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → Loading d ∨ FreshStart d := by
  obtain ⟨code, al, r, hr, fit⟩ := h
  obtain ⟨safe, step⟩ := load_with (List.all_eq_true.1 valid r hr) code al fit
  refine ⟨safe, fun n d t => ?_⟩
  obtain ⟨m, h, code', al', f⟩ := step n d t
  exact settles_sound h code' al' f

end Smb.Bound.Sweep
