import Smb.Bound.SweepTitlesOrder
import Smb.Bound.SweepTapeLeg
import Smb.Bound.SweepFirstLeg

/-!
# From the masks of the title to its handler runs

`Before c`: no game has reached control yet. The state is one of the title or its menu (with the time that the demo is still
away), of the demo, of the run that begins the title again, of a new game, or of its load. `before_run`: a handler run from there
is safe and leads into `Before` again, or into the first control.

The checks are hypotheses here (`AllChecks`), so that this file does not wait for them.
-/
namespace Smb.Bound.Sweep.Titles
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe

/-- The checks that take long. -/
structure AllChecks : Prop where
  titles : rows.all titleOk = true
  demo : ∀ k, k < 4 → ((rows.filter fun x => x.1 == 0).all fun x => demoOk k x.2) = true
  tapes : ∀ k, k < 4 → Tape (starts.getD k [])
  load : First.rows.all (loadOk (settles First.rows)) = true

/-- The title and its menu. On the way through the load the demo is far away. -/
def Title (c : Plan.Core) : Prop :=
  Code cart c.p ∧ Aligned c ∧ ∃ x ∈ rows, Fits x.2 c.p ∧ (x.1 ≠ 0 → 49 ≤ clock c.p.ram + x.1)

inductive Before (c : Plan.Core) : Prop
  | title (h : Title c)
  | demo (h : InTape c)
  | home (h : Home c)
  | new (code : Code cart c.p) (al : Aligned c) (fit : ∃ r ∈ news, Fits r c.p)
  | load (h : Loading c)

theorem mem_after {k : Nat} {y : Node} (h : y ∈ after k) : ∃ x ∈ rows, x.2 = y ∧ (x.1 ≠ 0 → k ≠ 0 ∧ x.1 = k + 1) := by
  simp only [after, List.mem_map, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨x, ⟨hx, t⟩, e⟩ := h
  exact ⟨x, hx, e, fun n => t.resolve_left n⟩

theorem class4_mem (u : UInt8) : (class4 (u.toNat % 4)).mem u = true := by
  have all : ((List.range 256).all fun i => (class4 (i % 4)).mem i.toUInt8) = true := by native_decide
  have := List.all_eq_true.1 all u.toNat (List.mem_range.2 u.toNat_lt)
  rwa [show u.toNat.toUInt8 = u from UInt8.ofNat_toNat] at this

theorem spent_mem {u : UInt8} (h : slack u = 0) : spent.mem u = true := by
  have all : ((List.range 256).all fun i => slack i.toUInt8 != 0 || spent.mem i.toUInt8) = true := by native_decide
  have := List.all_eq_true.1 all u.toNat (List.mem_range.2 u.toNat_lt)
  rw [show u.toNat.toUInt8 = u from UInt8.ofNat_toNat, h] at this
  simpa using this

/-- The clock is at its end: the demo starts, or the title again. -/
theorem wait_run {r : Node} (ok : ∀ k, k < 4 → demoOk k r = true) (tapes : ∀ k, k < 4 → Tape (starts.getD k [])) {c : Plan.Core}
    (code : Code cart c.p) (fit : Fits r c.p) (pos : c.p.ram 0x7A2 ≠ 0) (time : clock c.p.ram < 22) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → InTape d ∨ Home d := by
  have lt : (c.p.ram 9).toNat % 4 < 4 := Nat.mod_lt _ (by decide)
  have nz : (c.p.ram 0x7A2).toNat ≠ 0 := fun e => pos (UInt8.toNat_inj.1 e)
  unfold clock at time
  have one : c.p.ram 0x7A2 = 1 := UInt8.toNat_inj.1 (by show _ = 1; omega)
  have fit' : Fits (lastWait ((c.p.ram 9).toNat % 4) r) c.p := fit.painted _ fun a t ht => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [one]; rfl
    · exact spent_mem (by omega)
    · exact class4_mem _
  obtain ⟨safe, step⟩ := sweep_run (ok _ lt) code fit'
  refine ⟨safe, fun n d t => ?_⟩
  obtain ⟨m, h, _, code', al', f⟩ := step n d t
  rcases Bool.or_eq_true_iff.1 h with h | h
  · obtain ⟨x, hx, s⟩ := List.any_eq_true.1 h
    exact .inl ⟨code', al', _, tapes _ lt, x, hx, f.mono s⟩
  · exact .inr ⟨code', al', _, _, h, f⟩

/-- The title has begun. -/
theorem begins_sound {m : Mark} (h : begins m = true) {c : Plan.Core} (code : Code cart c.p) (al : Aligned c)
    (fit : Fits (entry m.node.g) c.p) : Title c := by
  simp only [begins, Bool.and_eq_true] at h
  obtain ⟨x, hx, i⟩ := List.any_eq_true.1 h.1
  simp only [inside, Bool.and_eq_true] at i
  refine ⟨code, al, x, hx, fit.mono i.2.2, fun _ => ?_⟩
  rw [clock, fit.byte h.2, show (24 : UInt8).toNat = 24 from rfl]; omega

/-- **One handler run before the first control.** -/
theorem before_run (K : AllChecks) {c : Plan.Core} (h : Before c) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → Before d ∨ FreshStart d := by
  cases h with
  | title h =>
    obtain ⟨code, al, x, hx, fit, time⟩ := h
    have tag := List.all_eq_true.1 tags_ok x hx
    simp only [tagOk, Bool.and_eq_true, decide_eq_true_eq] at tag
    by_cases far : 22 ≤ clock c.p.ram
    · obtain ⟨safe, step⟩ := clock_run (List.all_eq_true.1 K.titles x hx) code al fit far
      refine ⟨safe, fun n d t => .inl ?_⟩
      obtain ⟨code', al', ⟨y, hy, f, le⟩ | ⟨y, hy, f⟩⟩ := step n d t
      · obtain ⟨z, hz, rfl, next⟩ := mem_after hy
        refine .title ⟨code', al', z, hz, f, fun nz => ?_⟩
        obtain ⟨a, b⟩ := next nz
        have := time a
        omega
      · exact .new code' al' ⟨y, hy, f⟩
    · have zero : x.1 = 0 := Classical.byContradiction fun nz => by
        have := time nz; omega
      have mem : x ∈ rows.filter fun x => x.1 == 0 := List.mem_filter.2 ⟨hx, by simp [zero]⟩
      obtain ⟨safe, step⟩ := wait_run (fun k hk => List.all_eq_true.1 (K.demo k hk) x mem) K.tapes code fit (fit.ne tag.2) (by omega)
      refine ⟨safe, fun n d t => .inl ?_⟩
      rcases step n d t with e | e
      · exact .demo e
      · exact .home e
  | demo h =>
    obtain ⟨safe, step⟩ := tape_run h
    refine ⟨safe, fun n d t => .inl ?_⟩
    rcases step n d t with e | e
    · exact .demo e
    · exact .home e
  | home h =>
    obtain ⟨safe, step⟩ := home_run home h
    refine ⟨safe, fun n d t => .inl ?_⟩
    obtain ⟨m, ok, code', al', f⟩ := step n d t
    exact .title (begins_sound ok code' al' f)
  | new code al fit =>
    obtain ⟨r, hr, fit⟩ := fit
    obtain ⟨safe, step⟩ := sweep_run (List.all_eq_true.1 news_ok r hr) code fit
    refine ⟨safe, fun n d t => ?_⟩
    obtain ⟨m, h, _, code', al', f⟩ := step n d t
    exact (settles_sound h code' al' f).imp .load id
  | load h =>
    obtain ⟨safe, step⟩ := load_run K.load h
    exact ⟨safe, fun n d t => (step n d t).imp .load id⟩

/-- The first handler run finds the menu, with the timer of the demo almost at its start. -/
theorem seed_before {c : Plan.Core} (code : Code cart c.p) (al : Aligned c) (fit : Fits cold c.p) : Before c := by
  have ok := cold_ok
  simp only [coldOk, Bool.and_eq_true] at ok
  obtain ⟨x, hx, i⟩ := List.any_eq_true.1 ok.1
  simp only [inside, Bool.and_eq_true] at i
  refine .title ⟨code, al, x, hx, fit.mono i.2.2, fun _ => ?_⟩
  rw [clock, fit.byte ok.2, show (23 : UInt8).toNat = 23 from rfl]; omega

end Smb.Bound.Sweep.Titles
