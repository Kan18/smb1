import Smb.Level.Surface.StandTail
import Smb.Level.Surface.CastleSlidingFrame
import Smb.Level.Surface.LateStep

/-!
# The second half of the frame of a low grab

`low_run`: from the enemies, on the pole at `$A2` to `$A4`, to the end of the frame. `$0E` is 5 behind it; his cells (`gripCellsAt`) stay, and `World` holds again. The checks are `low_flag` and `low_tail`.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play
open Map (Known)

variable {r e x y : Ram}

/-- What `FlagpoleRoutine` does when he is at the foot of the pole. -/
structure LowFlag (r r' : Ram) : Prop where
  same : ∀ a, a < 0x800 → inRanges flagRanges a = false → r' a = r a
  engine : r' 0x0E = 5

attribute [local irreducible] last in
def lowJ : Joint last where
  cut := lowCut
  eff := LowFlag
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [lowCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have at_ : At 0xAF32 0xF9 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have box : Known lowPre c.p.ram := fun d hd => VS.sub_sound (List.all_eq_true.1 h4 d hd) (known_mem hh d.1)
    refine (Area.cases low_flag (List.mem_singleton.2 rfl) at_ fl box f.mem).mono fun c' ⟨a, p⟩ => ?_
    exact ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 a p⟩, ⟨a.same, one_of p List.mem_cons_self⟩, fun i hi => a.same i (by revert i; decide) (by revert i; decide)⟩

def lowEnd : List (Station last) := [(.must, lowJ, lowTail), (.must, countJ, lowTail)]

section
attribute [local irreducible] last poleMap way loaderCells flagRanges loadRanges

theorem low_own {a : UInt16} (h : a ∈ gripCellsAt) : a ∈ lowTail.held := List.mem_append_left _ (List.mem_append_right _ h)
theorem low_way {a : UInt16} (h : a ∈ wayHeld) : a ∈ lowTail.held := List.mem_append_right _ h

theorem World.low (h : World r) (s : lowTail.Still r e) : World e := by
  have k : ∀ a ∈ wayHeld, e a = r a := fun a ha => s.1 a (low_way ha)
  refine ⟨fun d hd => ?_, way_same h.way k, h.count.keep (fun a ha => k a (List.mem_append_left _ (List.mem_append_right _ ha))) (k _ (by simp [wayHeld])) (s.1 _ (low_own (by decide)))⟩
  rcases List.mem_append.1 (show d ∈ ([(0x26, .set [0]), (0x27, .set [0])] : Cells) ++ [(0x3EC, .set [0]), (0x3ED, .set [0])] from hd) with hd' | hd'
  · exact loose_mem s.2 hd' (h.idle d hd)
  · have c : d.1 ∈ wayHeld := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
      rcases hd' with rfl | rfl <;> simp [wayHeld]
    rw [k _ c]; exact h.idle d hd

theorem low_flagged (s : LowFlag x y) {a : UInt16} (h : a ∈ gripCellsAt ∨ a ∈ sceneCells) (n1 : a ≠ 0xD4) (n2 : a ≠ 0x0E) : y a = x a := by
  have := List.all_eq_true.1 slid_flag a (List.mem_append.2 (h.imp_left his_slid))
  simp only [n1, n2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq, false_or] at this
  exact s.same a this.1 this.2
theorem World.lowFlagged (h : World x) (s : LowFlag x y) : World y := by
  refine h.same (fun a ha => ?_) (low_flagged s (.inl (by decide)) (by decide) (by decide))
  have := List.all_eq_true.1 scene_ne a ha
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  exact low_flagged s (.inr ha) this.1 this.2

theorem grip_ne : ∀ a ∈ gripCellsAt, a ≠ 0xD4 := by decide

theorem low_keeps (w : World r) (t : Trip true true lowTail (effs2 lowEnd) r e) : World e ∧ e 0x0E = 5 ∧ ∀ i ∈ gripCellsAt, i ≠ 0x0E → e i = r i := by
  obtain ⟨a, b, s1, f, t⟩ := Trip.must t
  obtain ⟨u, v, s2, j, t⟩ := Trip.must t
  have f : LowFlag a b := f
  have j : MapStep u v := j
  have s3 : lowTail.Still v e := t.2
  have back (i : UInt16) (hi : i ∈ gripCellsAt) : e i = b i := (s3.1 i (low_own hi)).trans ((load_same j (his_slid hi)).trans (s2.1 i (low_own hi)))
  exact ⟨((((w.low s1).lowFlagged f).low s2).loaded j).low s3, (back _ (by decide)).trans f.engine,
    fun i hi n => (back i hi).trans ((low_flagged f (.inl hi) (grip_ne i hi) n).trans (s1.1 i (low_own hi)))⟩

theorem low_needs (w : World r) : Needs2 lowTail lowEnd r := by
  refine ⟨fun e => (by cases e), fun a s1 => ⟨True.intro, fun b f => ⟨fun e => (by cases e), fun u s2 => ⟨?_, fun _ _ => trivial⟩⟩⟩⟩
  have f : LowFlag a b := f
  exact (((w.low s1).lowFlagged f).low s2).count
end

attribute [local irreducible] late last lowFoes in
/-- **From the enemies to the end of the frame.** -/
theorem low_run {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (k : Surface.Has lowFoes c.p.ram) (w : World c.p.ram) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ World c'.p.ram ∧ c'.p.ram 0x0E = 5 ∧ ∀ i ∈ gripCellsAt, i ≠ 0x0E → c'.p.ram i = c.p.ram i := by
  have f : last.Fit lowBox c := by
    have f := h.fit k
    have m := f.mem.widen late_last
    exact ⟨f.code, f.ctrl, { f.hold with glob := m.glob }, m⟩
  rw [late_spec, ← last_spec]
  refine (Area.trip last_limits (Area.routine last_loader) lowEnd _ _ _ _ low_tail (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f (low_needs w)).mono fun c' T => ?_
  cases T with
  | done a _ _ _ _ t => exact ⟨a.pc, low_keeps w t⟩
  | fit l e => cases e

#print axioms low_run
end Smb.Level.Surface.Home
