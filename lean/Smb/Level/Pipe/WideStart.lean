import Smb.Level.Pipe.WideArea
import Smb.Level.Title.FirstPhase

/-!
# Every first control fits the area of the launch

`first_control`: the leg `Title.before_start_phased` with `Entry Wide.launchA.Between` at its end. The 13 masks of the load from which control is
one run away are checked for that area.
-/
namespace Smb.Level.Pipe.Wide
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Play Smb.Level.Pipe Smb.Bound.Sweep Smb.Bound.Sweep.Titles Smb.Level.Title

/-- After a handler run control is there, in the area and with `$77F` = 1, or the load goes on. -/
def lands (m : Mark) : Bool :=
  let n := entry m.node.g
  (areaMask n launchA.G launchA.rels launchA.world launchA.level && eqByte n.g 0x77F 1) || (parts n).all fun x => First.rows.any (inside x)

theorem lands_ok : First.close.all (loadOk lands) = true := by native_decide

def Landed (c : Plan.Core) : Prop := Entry launchA.Between c ∧ c.p.ram 0x77F = 1

section
attribute [local irreducible] First.rows Smb.Bound.Sweep.Reload.rows Smb.Bound.Sweep.Reload.masks Smb.Bound.Sweep.Reload.ranks

/-- `Title.load_one` with the area. -/
theorem load_lands {c d : Plan.Core} {n : Nat} (h : Loading c) (t : Tick pipeSpec c n d) : Loading d ∨ Landed d := by
  obtain ⟨code, al, r, hr, fit⟩ := h
  obtain ⟨x, hx, rfl⟩ := ranked hr
  have low (le : x.1 ≤ 2) : Loading d ∨ Landed d := by
    have mem : First.turned x.2 ∈ First.close := List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, decide_eq_true le⟩, rfl⟩
    obtain ⟨m, ok, code', al', f⟩ := (load_with (List.all_eq_true.1 lands_ok _ mem) code al fit).2 n d t
    rcases Bool.or_eq_true_iff.1 ok with ok | ok
    · obtain ⟨ok, one⟩ := Bool.and_eq_true_iff.1 ok
      exact .inr ⟨f.entry code' al' ok, f.byte one⟩
    · exact .inl (still_loading ok code' al' f)
  have cost : n ≤ 2 := by obtain ⟨_, _, _, _, _, _, _, _, h | h⟩ := t <;> omega
  have fit' : Fits x.2 c.p := fit.mono (List.all_eq_true.1 First.turned_ok x hx)
  rcases (row_run (List.all_eq_true.1 Smb.Bound.Sweep.Reload.valid x hx) code al fit').2 n d t with ⟨le, _⟩ | ⟨_, _, y, hy, _, f⟩
  · exact low (Nat.le_trans le cost)
  · rcases (load_run load_all ⟨code, al, _, hr, fit⟩).2 n d t with l | s
    · exact .inl l
    · exact absurd s.landing.controls.2.2 (f.ne (List.all_eq_true.1 First.waits_ok y hy))
end

/-- No state of the title, the demo or the first run of a new game leads to control. -/
theorem before_lands {c d : Plan.Core} {n : Nat} (h : Before c) (t : Tick pipeSpec c n d) : Before d ∨ Landed d := by
  cases h with
  | title h =>
    obtain ⟨code, al, x, hx, fit, time⟩ := h
    have tag := List.all_eq_true.1 tags_ok x hx
    simp only [tagOk, Bool.and_eq_true, decide_eq_true_eq] at tag
    refine .inl ?_
    by_cases far : 22 ≤ clock c.p.ram
    · obtain ⟨code', al', ⟨y, hy, f, le⟩ | ⟨y, hy, f⟩⟩ := (clock_run (List.all_eq_true.1 checked.titles x hx) code al fit far).2 n d t
      · obtain ⟨z, hz, rfl, next⟩ := mem_after hy
        refine .title ⟨code', al', z, hz, f, fun nz => ?_⟩
        obtain ⟨a, b⟩ := next nz
        have := time a
        omega
      · exact .new code' al' ⟨y, hy, f⟩
    · have zero : x.1 = 0 := Classical.byContradiction fun nz => by
        have := time nz; omega
      have mem : x ∈ Titles.rows.filter fun x => x.1 == 0 := List.mem_filter.2 ⟨hx, by simp [zero]⟩
      rcases (wait_run (fun k hk => List.all_eq_true.1 (checked.demo k hk) x mem) checked.tapes code fit (fit.ne tag.2) (by omega)).2 n d t
        with e | e
      · exact .demo e
      · exact .home e
  | demo h => exact .inl (((tape_run h).2 n d t).elim .demo .home)
  | home h =>
    obtain ⟨m, ok, code', al', f⟩ := (home_run home h).2 n d t
    exact .inl (.title (begins_sound ok code' al' f))
  | new code al fit =>
    obtain ⟨r, hr, fit⟩ := fit
    obtain ⟨m, h, _, code', al', f⟩ := (sweep_run (List.all_eq_true.1 First.news_wait r hr) code fit).2 n d t
    exact .inl (.load (still_loading h code' al' f))
  | load h => exact (load_lands h t).imp .load id

/-- **The first control.** -/
theorem first_control (T : Nat) : Leg oneOne T (Seed initialLayer) (Arrived 163 fun c => FreshStart c ∧ Landed c) := by
  refine Title.leg_weaken (S := oneOne) (S' := pipeSpec) (fun r h => ?_) (fun _ h => h) ?_
  · exact (Bool.or_eq_false_iff.1 h).1
  have leg : Leg pipeSpec T (Seed initialLayer) (fun _ c => FreshStart c ∧ Landed c) :=
    Leg.of_inv (fun _ c => Before c) (fun _ _ h => seeded h) (fun _ _ _ h => (before_run checked h).1)
      fun _ _ n d _ h t _ => (before_lands h t).elim .inl fun l => ((before_run checked h).2 n d t).imp id fun s => ⟨s, l⟩
  intro q₀ c₀ h q c path lt ne
  have lift : ∀ {q c}, Until pipeSpec (Arrived 163 fun c => FreshStart c ∧ Landed c) q₀ c₀ q c →
      Until pipeSpec (fun _ c => FreshStart c ∧ Landed c) q₀ c₀ q c := by
    intro q c path
    induction path with
    | start => exact .start
    | tick p ne t ih => exact .tick ih (ne.imp id fun ne e => ne ⟨no_control h p e.1.landing.controls, e⟩) t
  exact leg q₀ c₀ h q c (lift path) lt (ne.imp id fun ne e => ne ⟨no_control h path e.1.landing.controls, e⟩)

#print axioms first_control
end Smb.Level.Pipe.Wide
