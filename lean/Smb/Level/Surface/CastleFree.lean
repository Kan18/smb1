import Smb.Level.Surface.CastlePoleFrame

/-!
# From the pole to the castle with any `$747`: the cut at the timers

He may take the pole while `$747` still runs (hurt just before). Then the frame goes around the timers' loop (`$80FE` to `$8119`) and `timersCut` at `$8100` is no gate. `masterJ`
takes the whole stretch from the test of `$747` at `$80F6` to `$8119` (`MasterStep`): with `$747` at 0 or 1 it is 0 behind it and the timers go down, else only `$747` goes down.
The boxes `stFree` and `lastFree` are `stWay` and `lastWay` without `$747`. The checks are in `CastleFreeHead` and `CastleFreeTail`.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room

def masterRanges : List (UInt16 × UInt16) := (0x747, 0x747) :: clockRanges
def masterCut : Cut where
  pc := 0x80F6
  pre b := b.s == 0xFC && b.p.sub (.set flags) && low b
  after b := [pastBox b 0x8119 masterRanges []]
def stFree : Cells := stWay.filter (·.1 != 0x747)
def lastFree : List Box := lastWay.map fun b => { b with cells := b.cells.filter (·.1 != 0x747) }
def headCutsFree (w : Follow) (c : Cut) : List (Play.Kind × Cut × Follow) := [(.must, pauseCut last.G, w), (.gate, masterCut, w), (.must, c, w)]

/-! ## The stretch -/

def masterRuns : List (Cells × Cells) := (allBytes.filter (· ≤ 1)).map fun u => ([(0x747, .set [u])], [(0x747, .set [0])])
def masterStands : List (Cells × Cells) := (allBytes.filter (2 ≤ ·)).map fun u => ([(0x747, .set [u])], [(0x747, .set [u - 1])])
theorem master_runs : last.casesOk (frameHints ++ "track 747\n") 0x80F6 0x8100 0xFC [(0x747, 0x747)] masterRuns = true := by native_decide
theorem master_stands : last.casesOk (frameHints ++ "track 747\n") 0x80F6 0x8119 0xFC [(0x747, 0x747)] masterStands = true := by native_decide

/-- `$747` and `$77F` over a frame that is not paused. -/
inductive MasterTick (r e : Ram) : Prop
  | runs : r 0x747 ≤ 1 → e 0x747 = 0 → e 0x77F = phaseTick (r 0x77F) → MasterTick r e
  | stands : 2 ≤ r 0x747 → e 0x747 = r 0x747 - 1 → e 0x77F = r 0x77F → MasterTick r e

/-- With `$747` = 0 it stays 0, and `$77F` moves. -/
theorem MasterTick.of_zero {r e : Ram} (h : MasterTick r e) (z : r 0x747 = 0) : e 0x747 = 0 ∧ e 0x77F = phaseTick (r 0x77F) := by
  cases h with
  | runs _ a b => exact ⟨a, b⟩
  | stands a _ _ => rw [z] at a; exact absurd a (by decide)

/-- The two timers of the walk: down together, or with `$747` at 2 or more as they were. -/
def SideTick (r x : Ram) : Prop :=
  r 0x747 ≤ 1 ∧ x 0x783 = lower (r 0x783) ∧ x 0x789 = lower (r 0x789) ∨ 2 ≤ r 0x747 ∧ x 0x783 = r 0x783 ∧ x 0x789 = r 0x789

structure MasterStep (r r' : Ram) : Prop where
  tick : MasterTick r r'
  side : SideTick r r'
  same : ∀ a, a < 0x800 → inRanges masterRanges a = false → r' a = r a

theorem master_clock {a : UInt16} (h : inRanges masterRanges a = false) : inRanges [(0x747, 0x747)] a = false ∧ inRanges clockRanges a = false := by
  have e : inRanges masterRanges a = (inRanges [(0x747, 0x747)] a || inRanges clockRanges a) := by simp [inRanges, masterRanges]
  rw [e, Bool.or_eq_false_iff] at h; exact h

section
attribute [local irreducible] last
def masterJ : Joint last where
  cut := masterCut
  eff := MasterStep
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [masterCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨h1, h2⟩, h3⟩ := hpre
    have at_ : At 0x80F6 0xFC c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have here : ∀ d ∈ ([(0x747, .set [c.p.ram 0x747])] : Cells), d.2.mem (c.p.ram d.1) = true := fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem]
    have saved_ {r' : Ram} (h : ∀ a, a < 0x800 → inRanges masterRanges a = false → r' a = c.p.ram a) : ∀ a ∈ saved, r' a = c.p.ram a :=
      fun a ha => h a (by revert a; decide) (by revert a; decide)
    by_cases two : 2 ≤ c.p.ram 0x747
    · refine (Area.cases master_stands (List.mem_map.2 ⟨c.p.ram 0x747, List.mem_filter.2 ⟨Play.mem_allBytes _, by simpa using two⟩, rfl⟩) at_ fl here f.mem).mono ?_
      rintro c' ⟨q, p⟩
      have p : c'.p.ram 0x747 = c.p.ram 0x747 - 1 := by simpa [VS.mem] using p _ (List.mem_singleton.2 rfl)
      have same : ∀ a, a < 0x800 → inRanges masterRanges a = false → c'.p.ram a = c.p.ram a := fun a l h => q.same a l (master_clock h).1
      exact ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 ⟨q.here, q.flags, q.mem, same⟩ fun d hd => absurd hd List.not_mem_nil⟩,
        ⟨.stands two p (q.same _ (by decide) (by decide)), .inr ⟨two, q.same _ (by decide) (by decide), q.same _ (by decide) (by decide)⟩, same⟩, saved_ same⟩
    · have one : c.p.ram 0x747 ≤ 1 := by revert two; generalize c.p.ram 0x747 = u; intro h; bv_decide
      refine (Area.cases master_runs (List.mem_map.2 ⟨c.p.ram 0x747, List.mem_filter.2 ⟨Play.mem_allBytes _, by simpa using one⟩, rfl⟩) at_ fl here f.mem).bind ?_
      rintro c1 ⟨q, p⟩
      have p : c1.p.ram 0x747 = 0 := by simpa [VS.mem] using p _ (List.mem_singleton.2 rfl)
      have ta := Area.casesAt last_phase (List.mem_map.2 ⟨c1.p.ram 0x77F, Play.mem_allBytes _, rfl⟩) q.here q.flags
        (fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem]) q.mem
      have tb := Area.casesAt pole_783 (List.mem_map.2 ⟨c1.p.ram 0x783, Play.mem_allBytes _, rfl⟩) q.here q.flags
        (fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem]) q.mem
      have tc := Area.casesAt pole_789 (List.mem_map.2 ⟨c1.p.ram 0x789, Play.mem_allBytes _, rfl⟩) q.here q.flags
        (fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem]) q.mem
      have all := ta.both (tb.both tc List.mem_cons_self (fun _ h => h.1.here.pc) fun _ h => h.1.here.pc) List.mem_cons_self (fun _ h => h.1.here.pc) fun _ h => h.1.1.here.pc
      refine (all.mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
      rintro c' ⟨⟨_, p1⟩, ⟨q', p2⟩, _, p3⟩
      have p1 : c'.p.ram 0x77F = phaseTick (c1.p.ram 0x77F) := by simpa [VS.mem] using p1 _ (List.mem_singleton.2 rfl)
      have p2 : c'.p.ram 0x783 = lower (c1.p.ram 0x783) := by simpa [VS.mem] using p2 _ (List.mem_singleton.2 rfl)
      have p3 : c'.p.ram 0x789 = lower (c1.p.ram 0x789) := by simpa [VS.mem] using p3 _ (List.mem_singleton.2 rfl)
      rw [q.same _ (by decide) (by decide)] at p1 p2 p3
      have same : ∀ a, a < 0x800 → inRanges masterRanges a = false → c'.p.ram a = c.p.ram a :=
        fun a l h => (q'.same a l (master_clock h).2).trans (q.same a l (master_clock h).1)
      exact ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 ⟨q'.here, q'.flags, q'.mem, same⟩ fun d hd => absurd hd List.not_mem_nil⟩,
        ⟨.runs one ((q'.same _ (by decide) (by decide)).trans p) p1, .inl ⟨one, p2, p3⟩, same⟩, saved_ same⟩
end

/-! ## A first half with this gate -/

/-- From the start of the frame to his routine. -/
structure FreeDown (w : Follow) (r x : Ram) : Prop where
  tick : MasterTick r x
  side : SideTick r x
  same : ∀ a ∈ w.held, a < 0x800 → inRanges masterRanges a = false → x a = r a

/-- The follows here have the four cells of `MasterStep`. -/
def Watches (w : Follow) : Prop := ∀ a ∈ ([0x747, 0x77F, 0x783, 0x789] : List UInt16), a ∈ w.held

theorem FreeDown.of {w : Follow} (hw : Watches w) {r p d x : Ram} (s1 : w.Still r p) (e : MasterStep p d) (s2 : w.Still d x) : FreeDown w r x := by
  have a1 := fun a ha => s1.1 a (hw a ha)
  have a2 := fun a ha => s2.1 a (hw a ha)
  have b1 := a1 0x747 (by simp); have b2 := a1 0x77F (by simp); have b3 := a1 0x783 (by simp); have b4 := a1 0x789 (by simp)
  have c1 := a2 0x747 (by simp); have c2 := a2 0x77F (by simp); have c3 := a2 0x783 (by simp); have c4 := a2 0x789 (by simp)
  refine ⟨?_, ?_, fun a h l c => by rw [s2.1 _ h, e.same a l c, s1.1 _ h]⟩
  · cases e.tick with
    | runs h1 h2 h3 => exact .runs (b1 ▸ h1) (c1.trans h2) (by rw [c2, h3, b2])
    | stands h1 h2 h3 => exact .stands (b1 ▸ h1) (by rw [c1, h2, b1]) (by rw [c2, h3, b2])
  · rcases e.side with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact .inl ⟨b1 ▸ h0, by rw [c3, h1, b3], by rw [c4, h2, b4]⟩
    · exact .inr ⟨b1 ▸ h0, by rw [c3, h1, b3], by rw [c4, h2, b4]⟩

def freeOf (w : Follow) (J : Joint last) : List (Station last) := [(.must, pauseJoint last last_limits, w), (.gate, masterJ, w), (.must, J, w)]

variable {w : Follow} {J : Joint last} {r s e : Ram}

theorem free_needs (hw : Watches w) (h : ∀ x, FreeDown w r x → J.need x) : Needs2 w (freeOf w J) r := by
  refine ⟨fun e => (by cases e), fun a s => ⟨trivial, fun b e => ?_⟩⟩
  have e : b = a := e
  subst e
  refine ⟨fun e => (by cases e), fun p s' => ⟨trivial, fun d down => ?_⟩⟩
  exact ⟨fun e => (by cases e), fun q s'' => ⟨h q (.of hw (s.trans s') down s''), fun _ _ => trivial⟩⟩

theorem free_halt (t : Trip true false w (effs2 (freeOf w J)) r e) : w.Still r e := by
  rcases t with t | t | ⟨a, b, s, k, t⟩
  · cases t.1
  · cases t.1
  have k : b = a := k
  subst k
  rcases t with t | t | ⟨p, d, s', down, t⟩
  · cases t.1
  · exact s.trans t.2.2
  rcases t with t | t | ⟨x, y, s'', w, t⟩
  · cases t.1
  · cases t.1
  · cases t.1

theorem free_through (hw : Watches w) (t : Trip false true w (effs2 (freeOf w J)) r s) : ∃ x y, FreeDown w r x ∧ J.eff x y ∧ w.Still y s := by
  rcases t with t | t | ⟨a, b, s1, k, t⟩
  · cases t.1
  · cases t.1
  have k : b = a := k
  subst k
  rcases t with t | t | ⟨p, d, s2, down, t⟩
  · cases t.1
  · cases t.2.1
  rcases t with t | t | ⟨x, y, s3, w, t⟩
  · cases t.1
  · cases t.1
  exact ⟨x, y, .of hw (s1.trans s2) down s3, w, t.2⟩

#print axioms masterJ
end Smb.Level.Surface.Home
