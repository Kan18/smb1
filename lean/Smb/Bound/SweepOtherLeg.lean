import Smb.Bound.SweepOther0
import Smb.Bound.SweepOther1
import Smb.Bound.SweepOther2
import Smb.Bound.SweepOther3
import Smb.Bound.SweepOther4
import Smb.Bound.SweepOther5
import Smb.Bound.SweepAgain
import Smb.Bound.SweepFirstLeg

/-!
# The load from page 0, for either halfway page of the other player

`PageStart o`: control at the start of 1-1 with `$762` = `o`. With 0 there it is `Restart` and `startLayout`. For `$762` = 0 the checks of
the load are those of `SweepReload` and `SweepAgain`; for 5 they are those of `SweepOther0` to `5`.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe Smb.Level.Play

/-- The same state with another value in `$762`. -/
def withOther (v : UInt8) (c : Plan.Core) : Plan.Core := { c with p := { c.p with ram := fun a => if a = 0x762 then v else c.p.ram a } }

/-- Control at the start of 1-1. The first two facts are those of `Title.Start`. -/
structure PageStart (o : UInt8) (c : Plan.Core) : Prop where
  restart : Restart (withOther 0 c)
  layout : Has (withOther 0 c).p.ram startLayout
  half : c.p.ram 0x762 = o

theorem withOther_self {v : UInt8} {c : Plan.Core} (h : c.p.ram 0x762 = v) : withOther v c = c := by
  have e : (fun a => if a = 0x762 then v else c.p.ram a) = c.p.ram := by
    funext a; split
    · rename_i e; rw [e, h]
    · rfl
  unfold withOther; rw [e]

theorem PageStart.zero {c : Plan.Core} (h : PageStart 0 c) : Restart c ∧ Has c.p.ram startLayout := by
  have := h.restart; have l := h.layout
  rw [withOther_self h.half] at this l
  exact ⟨this, l⟩

theorem PageStart.of_zero {c : Plan.Core} (h : Restart c) (l : Has c.p.ram startLayout) (z : c.p.ram 0x762 = 0) : PageStart 0 c :=
  ⟨by rwa [withOther_self z], by rwa [withOther_self z], z⟩

theorem Fits.other0 {s : Node} {c : Plan.Core} (h : Fits s c.p) : Fits (Sweep.other0 s) (withOther 0 c).p := by
  refine ⟨h.pc, h.sp, h.a, h.x, h.y, h.p, h.i, h.bad, by simp [Node.view], fun a => ?_, by simp⟩
  refine paint_mem (fun t ht => ?_) fun no => ?_
  · simp only [List.mem_singleton, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    simp [withOther, VS.mem]
  · have ne : a ≠ 0x762 := fun e => no (.set [0]) (by rw [e]; exact List.mem_singleton.2 rfl)
    show (gAt s.g a).mem ((withOther 0 c).p.ram a) = true
    simp only [withOther, ne, if_false]
    exact h.glob a

/-! ## `$762` = 5 -/

namespace Fell
private theorem rest_nil : (otherRows.drop 840).isEmpty = true := by native_decide

theorem others : otherRows.all otherOk = true := by
  have cut {l : List Ranked} {n : Nat} (h : (l.take n).all otherOk = true) (h' : (l.drop n).all otherOk = true) : l.all otherOk = true := by
    rw [← List.take_append_drop n l, List.all_append, h, h']; rfl
  have go {k : Nat} (h : ((otherRows.drop k).take 140).all otherOk = true) (h' : (otherRows.drop (k + 140)).all otherOk = true) :
      (otherRows.drop k).all otherOk = true := cut h (by rw [List.drop_drop]; exact h')
  have last : (otherRows.drop 840).all otherOk = true := by rw [List.isEmpty_iff.1 rest_nil]; rfl
  exact go (k := 0) other0 (go other1 (go other2 (go other3 (go other4 (go other5 last)))))
end Fell

theorem pays_other {d n : Nat} {m : Mark} (h : paysOther otherRows d m = true) {c : Plan.Core} (code : Code cart c.p) (al : Aligned c)
    (fit : Fits (entry m.node.g) c.p) (cost : m.seen = true → n = 2) (pos : 0 < n) : (d ≤ n ∧ PageStart 5 c) ∨ On otherRows (d - n) c := by
  have le : (if m.seen then 2 else 1) ≤ n := by
    cases e : m.seen
    · exact pos
    · rw [cost e]; exact Nat.le_refl 2
  simp only [paysOther, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  generalize (if m.seen then 2 else 1) = k at h le
  rcases h with ⟨⟨⟨⟨hd, hand⟩, time⟩, lay⟩, half⟩ | h
  · have t : (withOther 0 c).p.ram 0x757 = 0 := by simpa [withOther] using fit.byte time
    refine .inl ⟨Nat.le_trans hd le, ⟨code, al, ⟨_, fit.other0, hand⟩, t⟩, fun x hx => ?_, fit.byte half⟩
    have ne : ∀ x ∈ startLayout, x.1 ≠ 0x762 := by decide
    have := fit.exactly lay x hx
    simpa [withOther, ne x hx] using this
  · obtain ⟨x, hx, f⟩ := parts_fit fit
    obtain ⟨r, hr, z⟩ := List.any_eq_true.1 (List.all_eq_true.1 h x hx)
    simp only [Bool.and_eq_true, decide_eq_true_eq, inside] at z
    exact .inr ⟨code, al, r, hr, by omega, f.mono z.2.2⟩

/-- `load_with`, with the price. -/
theorem load_cost {post : Mark → Bool} {r : Node} (ok : loadOk post r = true) {c : Plan.Core} (code : Code cart c.p) (al : Aligned c)
    (fit : Fits r c.p) : Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d →
      ∃ m, post m = true ∧ (m.seen = true → n = 2) ∧ Code cart d.p ∧ Aligned d ∧ Fits (entry m.node.g) d.p := by
  unfold loadOk at ok
  split at ok
  · simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨ent, still⟩, chk⟩ := ok
    have run := in_pieces (R := fun m => post m = true) (U := fun u => sweeps post playing 60000 u = true)
      (fuel := 60000) (ord := playing) (fit.enter ent code al (fit.quiet still)) (fun d b => ?_) fun u hu => sweeps_check hu
    · refine ⟨run.1, fun n d t => ?_⟩
      obtain ⟨m, hm, cost, code', fit', al'⟩ := run.2 n d t
      exact ⟨m, hm, cost, code', al', fit'⟩
    · refine (Reach.sweep chk (fun m h => ?_) b.here.code b.here.nmiOff (b.fits fit.glob)).bind ?_
      · simp only [Bool.and_eq_true] at h; exact h.1.1
      · rintro e ⟨code', off, m, _, h, f⟩
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨_, door⟩, next⟩ := h
        rw [born_door] at door
        obtain ⟨size, h1, h2, h3, h4, h5⟩ := f.hears code' off door
        exact (hear born_hear rfl rfl h1 h2 h3 h4 h5).mono fun x hx => ⟨hx.here.code, _, next, hx.fits size f.glob⟩
  · exact sweep_run ok code fit

theorem other_leg (T b : Nat) : Leg pipeSpec T (fun q c => On otherRows (b - q) c) fun q c => b ≤ q ∧ PageStart 5 c := by
  have go {q : Nat} {c : Plan.Core} (h : On otherRows (b - q) c) : Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d →
      On otherRows (b - (q + n)) d ∨ (b ≤ q + n ∧ PageStart 5 d) := by
    obtain ⟨code, al, r, hr, le, fit⟩ := h
    obtain ⟨safe, step⟩ := load_cost (List.all_eq_true.1 Fell.others r hr) code al fit
    refine ⟨safe, fun n d t => ?_⟩
    obtain ⟨m, ok, cost, code', al', f⟩ := step n d t
    rcases pays_other ok code' al' f cost t.pos with ⟨x, y⟩ | ⟨x, y, r', hr', le', z⟩
    · exact .inr ⟨by omega, y⟩
    · exact .inl ⟨x, y, r', hr', by omega, z⟩
  exact Leg.of_inv _ (fun _ _ h => h) (fun _ _ _ h => (go h).1) fun _ _ n d _ h t _ => (go h).2 n d t

/-! ## `$762` = 0 -/

private theorem handed_plain {c : Plan.Core} (h : Restart c) : c.p.ram 0x762 = 0 := by
  have := (h.but.plain).atByte 0x762 0 (by decide)
  simpa [withCoins] using this

/-- `reload_leg` with `startLayout`: control is one handler run from one of the masks that `SweepAgain` has checked again. -/
theorem page_leg (T b : Nat) : Leg pipeSpec T (fun q c => On Reload.rows (b - q) c) fun q c => b ≤ q ∧ PageStart 0 c := by
  have short {c d : Plan.Core} {n : Nat} (t : Tick pipeSpec c n d) : n ≤ 2 := by
    obtain ⟨_, _, _, _, _, _, _, _, h | h⟩ := t <;> omega
  have go {q : Nat} {c : Plan.Core} (h : On Reload.rows (b - q) c) : Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d →
      On Reload.rows (b - (q + n)) d ∨ (b ≤ q + n ∧ PageStart 0 d) := by
    obtain ⟨code, al, r, hr, le, fit⟩ := h
    obtain ⟨safe, step⟩ := row_run (List.all_eq_true.1 Reload.valid r hr) code al fit
    refine ⟨safe, fun n d t => ?_⟩
    rcases step n d t with ⟨x, _⟩ | ⟨x, y, r', hr', le', z⟩
    · have mem : r ∈ Again.close := List.mem_filter.2 ⟨hr, decide_eq_true (Nat.le_trans x (short t))⟩
      obtain ⟨m, ok, code', al', f⟩ := (load_with (List.all_eq_true.1 Again.close_ok r mem) code al fit).2 n d t
      simp only [Again.paysStart, Bool.or_eq_true, Bool.and_eq_true] at ok
      rcases ok with ⟨⟨hand, time⟩, new⟩ | ok
      · have s : Restart d := ⟨code', al', ⟨_, f, hand⟩, f.byte time⟩
        exact .inr ⟨by omega, .of_zero s (f.exactly new) (handed_plain s)⟩
      · obtain ⟨w, hw, g⟩ := parts_fit f
        obtain ⟨r', hr', z⟩ := List.any_eq_true.1 (List.all_eq_true.1 ok w hw)
        simp only [inside, Bool.and_eq_true] at z
        exact .inl ⟨code', al', r', hr', by omega, g.mono z.2⟩
    · exact .inl ⟨x, y, r', hr', by omega, z⟩
  exact Leg.of_inv _ (fun _ _ h => h) (fun _ _ _ h => (go h).1) fun _ _ n d _ h t _ => (go h).2 n d t

#print axioms other_leg
#print axioms page_leg
end Smb.Bound.Sweep
