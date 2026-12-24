import Smb.Level.Play.ClockPhased

/-!
# `$77F` settles

`Area.clock_phase` asks for `$77F` ≤ `$14`, where it is once it has run through zero. `Area.clock_tick` says the same of any `$77F`: a frame of play that is neither paused nor frozen takes it one down, from 0 and
from above `$80` to `$14`. So after 108 such frames it is `$14` at most, whatever it was (`Settling`).
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- **What a frame does to `$77F`**, whatever it is. -/
inductive ClockStep (r r' : Ram) : Prop
  | paused (same : r' 0x77F = r 0x77F) (count : r' 0x09 = r 0x09)
  | frozen (same : r' 0x77F = r 0x77F) (two : 2 ≤ r 0x747)
  | moved (tick : r' 0x77F = phaseTick (r 0x77F))

theorem loop_step {r r' : Ram} (t : Trail phaseWatch (effsOf loopJoints) r r') : ClockStep r r' := by
  rcases t with t | ⟨a, c, s, ⟨x, e1, e2⟩, t⟩
  · obtain ⟨g1, g2⟩ := rest_trail (m := phaseWatch) rfl (fun _ h => h) t
    exact .paused g1 g2
  · have e1 : Phasing a x := e1
    have e2 : Counted x c := e2
    exact .moved (by rw [(rest_trail (m := phaseWatch) rfl (fun _ h => h) t).1, e2.2 _ (by decide), e1.phase, s.1 _ (by decide)])

theorem any_step {r r' : Ram} (two : 2 ≤ r 0x747) (t : Trail phaseWatch (effsOf anyJoints) r r') : ClockStep r r' := by
  have behind {a : Ram} (h1 : a 0x77F = r 0x77F ∨ a 0x77F = phaseTick (r 0x77F)) (h2 : a 0x09 = r 0x09)
      (t : Trail phaseWatch (effsOf (anyJoints.drop 1)) a r') : ClockStep r r' := by
    rcases t with t | ⟨x, y, s, e, t⟩
    · obtain ⟨g1, g2⟩ := rest_trail (m := phaseWatch) rfl (fun _ h => h) t
      exact h1.elim (fun h1 => .paused (g1.trans h1) (g2.trans h2)) fun h1 => .moved (g1.trans h1)
    · have e : Counted x y := e
      have k : r' 0x77F = a 0x77F := by rw [(rest_trail (m := phaseWatch) rfl (fun _ h => h) t).1, e.2 _ (by decide), s.1 _ (by decide)]
      exact h1.elim (fun h1 => .frozen (k.trans h1) two) fun h1 => .moved (k.trans h1)
  rcases t with t | ⟨x, y, s, e, t⟩
  · exact behind (.inl rfl) rfl t
  · have e : Phasing x y := e
    exact behind (.inr (by rw [e.phase, s.1 _ (by decide)])) ((e.same _ (by decide) (by decide)).trans (s.1 _ (by decide))) t

theorem Area.clock_tick {A : Area} (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timed c.p.ram)
    (h0 : c.p.ram 0x746 = 0) (h5 : c.p.ram 0x0E ≠ 5) {n : Nat} {c' : Plan.Core} (tick : Tick main.spec c n c')
    (play : c'.p.ram 0x772 = 3) : n = 1 ∧ ClockStep c.p.ram c'.p.ram := by
  have e := Area.clock_entry hA he t
  have e : Entry passing.Between c := { e with ram := ⟨passing_mem.2 e.ram.mem, e.ram.two, e.ram.decimal⟩ }
  have run {d : UInt16 × VS} (hd : d ∈ runStart) : d.2.mem (c.p.ram d.1) = true := by
    simp only [runStart, tasks, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, h0]
    · exact run_task (e.ram.mem.glob 0x0E) h5
  by_cases two : 2 ≤ c.p.ram 0x747
  · have r := (Area.handler (js := anyJoints) any_start any_frame (Area.routine passing_loader) e (fun _ => run) (Area.no_exit rfl c)
      (any_needs _)).2 n c' (tick_of passing_spec tick)
    refine ⟨r.1, ?_⟩
    rcases r.2.ram with ⟨_, tr⟩ | o
    · exact any_step two tr
    · exact (o.task_ne play).elim
  · have r := (Area.handler (js := loopJoints) loop_start loop_frame (Area.routine passing_loader) e (fun d hd => by
      rcases List.mem_cons.1 hd with rfl | hd
      · simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
        revert two; generalize c.p.ram 0x747 = u; intro two; bv_decide
      · exact run hd) (Area.no_exit rfl c) (loop_needs _)).2 n c' (tick_of passing_spec tick)
    refine ⟨r.1, ?_⟩
    rcases r.2.ram with ⟨_, tr⟩ | o
    · exact loop_step tr
    · exact (o.task_ne play).elim

/-! ## Settling -/

/-- What one frame does to it, by the bytes. -/
theorem tick_table (u : UInt8) : (u ≤ 0x14 ∨ 0x80 < u → phaseTick u ≤ 0x14) ∧ (u ≤ 0x80 → phaseTick u ≤ 0x80 ∧ (u ≤ 0x14 ∨ (phaseTick u).toNat + 1 = u.toNat)) := by
  have c : (allBytes.all fun u => (!(decide (u ≤ 0x14) || decide (0x80 < u)) || decide (phaseTick u ≤ 0x14)) &&
      (!decide (u ≤ 0x80) || (decide (phaseTick u ≤ 0x80) && (decide (u ≤ 0x14) || decide ((phaseTick u).toNat + 1 = u.toNat))))) = true := by native_decide
  have c := List.all_eq_true.1 c u (mem_allBytes u)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at c
  exact ⟨fun h => c.1.resolve_left fun k => h.elim k.1 k.2, fun h => c.2.resolve_left fun k => k h⟩

/-- **It is `$14` at most, or will be after `w` frames more that count.** 109 frames settle anything. -/
def Settling (w : Nat) (r : Ram) : Prop := r 0x77F ≤ 0x14 ∨ r 0x77F ≤ 0x80 ∧ (r 0x77F).toNat ≤ w + 20 ∨ 109 ≤ w

theorem Settling.start (r : Ram) : Settling 109 r := .inr (.inr (Nat.le_refl _))
theorem Settling.done {r : Ram} (h : Settling 0 r) : r 0x77F ≤ 0x14 :=
  h.elim id fun h => h.elim (fun h => UInt8.le_iff_toNat_le.2 (by simpa using h.2)) fun h => absurd h (by decide)
theorem Settling.same {w : Nat} {r r' : Ram} (h : Settling w r) (t : r' 0x77F = r 0x77F) : Settling w r' := by unfold Settling at *; rw [t]; exact h
theorem Settling.mono {w v : Nat} {r : Ram} (h : Settling w r) (l : w ≤ v) : Settling v r := h.imp id fun h => h.imp (fun h => ⟨h.1, by omega⟩) fun h => by omega

theorem Settling.tick {w : Nat} {r r' : Ram} (h : Settling w r) (t : r' 0x77F = phaseTick (r 0x77F)) : Settling (w - 1) r' := by
  obtain ⟨a, b⟩ := tick_table (r 0x77F)
  unfold Settling at *; rw [t]
  by_cases big : r 0x77F ≤ 0x80
  · obtain ⟨p, q⟩ := b big
    by_cases s : r 0x77F ≤ 0x14
    · exact .inl (a (.inl s))
    · have q := q.resolve_left s
      have l := UInt8.le_iff_toNat_le.1 p
      simp only [show (0x80 : UInt8).toNat = 128 from rfl] at l
      rcases h.resolve_left s with ⟨_, h⟩ | h <;> exact .inr (.inl ⟨p, by omega⟩)
  · exact .inl (a (.inr (UInt8.not_le.1 big)))

#print axioms Area.clock_tick
#print axioms Settling.tick
end Smb.Level.Play
