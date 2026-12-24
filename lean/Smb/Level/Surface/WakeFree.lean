import Smb.Level.Surface.WakeCalm
import Smb.Level.Play.Steps
import Smb.Level.Play.Sinks

/-!
# The frame in which an injury ends, as a tick: nobody hurts him

`spared_tick`: with `$79E` = 8 `$0E` is not `$A` behind the frame, or the frame was paused (`Dozed`); and `$706` and `$708` are as they were. `ok` is the long check (`WakeSpared.lean`).
-/
namespace Smb.Level.Surface.Wake
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Stride
open Smb.Level.Surface.Halt (lastKit Parts)

variable {r r' : Ram} {c : Plan.Core}

theorem blink_parts (ok : SparedOk) : Parts last blinkCells blinkSt (0xAEF6, [blinkEnd]) blinkM blinkHead sparedM sparedTail where
  start := blink_start
  gate := ⟨_, blink_gate⟩
  head := ⟨_, blink_head⟩
  tails := fun y hy => by obtain rfl := List.mem_singleton.1 hy; exact ⟨_, ok⟩
  within := by decide
  ext := Area.routine last_loader
  low := last_low

theorem spared_tail {s : Ram} (e8 : s 0x0E = 8) (t : Trip true true sparedM (effs2 sparedTail) s r') : r' 0x0E ∈ 8 :: sparedV := by
  have mode {x y : Ram} (k : sparedM.Still x y) (h : x 0x0E ∈ 8 :: sparedV) : y 0x0E ∈ 8 :: sparedV := by rw [k.1 0x0E (by decide)]; exact h
  refine Trip.inv (fun x => x 0x0E ∈ 8 :: sparedV) (fun m hm x y k => ?_) (fun j hj x y k h => ?_) t (by rw [e8]; exact List.mem_cons_self)
  · simp only [sparedTail, effs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, or_self] at hm
    subst hm; exact mode k
  · simp only [sparedTail, effs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · have k : Play.Struck sparedV x y := k
      exact List.mem_cons_of_mem _ k.1
    · have k : Play.Struck sparedV x y := k
      exact List.mem_cons_of_mem _ k.1
    · have k : Loaded last.listEnd last.lastCol x y ∧ ∀ a ∈ 0x0E :: leapC, y a = x a := k
      rw [k.2 0x0E (by decide)]; exact h

/-- Neither the start of the frame nor its end touches `$706` and `$708`. -/
theorem leap_head {s : Ram} (t : Trip false true blinkM (effs2 blinkHead) r s) : ∀ i ∈ leapC, s i = r i := by
  refine Trip.inv (fun x => ∀ i ∈ leapC, x i = r i) (fun m hm x y k h i hi => ?_) (fun j hj x y k h i hi => ?_) t fun _ _ => rfl
  · simp only [blinkHead, effs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact (k.1 i ((by decide : ∀ i ∈ leapC, i ∈ blinkM.held) i hi)).trans (h i hi)
    · exact (k.1 i ((by decide : ∀ i ∈ leapC, i ∈ blinkM.held) i hi)).trans (h i hi)
    · exact (k.1 i ((by decide : ∀ i ∈ leapC, i ∈ freshM.held) i hi)).trans (h i hi)
  · simp only [blinkHead, effs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · have k : y = x := k
      rw [k]; exact h i hi
    · have k : Tocked x y := k
      exact (k.2.2.2 i ((by decide : ∀ i ∈ leapC, i ≠ 0x747) i hi) ((by decide : ∀ i ∈ leapC, i ≠ 0x09) i hi)).trans (h i hi)
theorem leap_tail {s : Ram} (t : Trip true true sparedM (effs2 sparedTail) s r') : ∀ i ∈ leapC, r' i = s i := by
  refine Trip.inv (fun x => ∀ i ∈ leapC, x i = s i) (fun m hm x y k h i hi => ?_) (fun j hj x y k h i hi => ?_) t fun _ _ => rfl
  · simp only [sparedTail, effs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, or_self] at hm
    subst hm
    exact (k.1 i ((by decide : ∀ i ∈ leapC, i ∈ sparedM.held) i hi)).trans (h i hi)
  · have hit (k : Play.Struck sparedV x y) : y i = s i := (k.2.2.2.2.1 i ((by decide : ∀ i ∈ leapC, i ≠ 0x0E) i hi) ((by decide : ∀ i ∈ leapC, i ≠ 0x1D) i hi)
      ((by decide : ∀ i ∈ leapC, i ≠ 0x747) i hi) ((by decide : ∀ i ∈ leapC, i ≠ 0x775) i hi)).trans (h i hi)
    simp only [sparedTail, effs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact hit k
    · exact hit k
    · have k : Loaded last.listEnd last.lastCol x y ∧ ∀ a ∈ 0x0E :: leapC, y a = x a := k
      exact (k.2 i (List.mem_cons_of_mem _ hi)).trans (h i hi)

/-- The frame is paused. -/
structure Dozed (r r' : Ram) : Prop where
  task : r' 0x0E = 0xA
  count : r' 0x747 = 0xC9
  blink : r' 0x79E = 8
  same : ∀ i ∈ ([0x747, 0x70B, 0x70D, 0x09] : List UInt16), r' i = r i

theorem spared_tick (ok : SparedOk) (E : Entry last.Between c) (eA : c.p.ram 0x0E = 0xA) (e7 : c.p.ram 0x747 = 0xC9) (z : c.p.ram 0x70B = 0) (task : c.p.ram 0x746 = 0)
    (blink : c.p.ram 0x79E = 8) : ∀ m c', Tick oneOne c m c' → (Dozed c.p.ram c'.p.ram ∨ c'.p.ram 0x0E ∈ 8 :: sparedV) ∧ ∀ i ∈ leapC, c'.p.ram i = c.p.ram i := by
  have x := (blink_parts ok).route E (by
      simp only [blinkSt, stLast, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro d (rfl | rfl | rfl | rfl | rfl) <;> simp [VS.mem, eA, e7, z, task, blink])
    (Needs2.trivial (fun j hj r => by
      simp only [blinkHead, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> exact True.intro) _)
    fun s _ _ _ => Needs2.trivial (fun j hj r => by
      simp only [sparedTail, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl <;> exact True.intro) s
  rw [last_spec] at x
  intro m c' t
  rcases ((x.2 m c' t).2).ram.2 with t | ⟨s, kn, t1, t2⟩
  · have g := gate_end t (by simp)
    exact ⟨.inl ⟨(g.1 _ (by decide)).trans eA, (g.1 _ (by decide)).trans e7, (g.1 _ (by decide)).trans blink, fun i hi => g.1 i (by revert i; decide)⟩, fun i hi => g.1 i (by revert i; decide)⟩
  · obtain ⟨y, hy, k⟩ := kn
    obtain rfl := List.mem_singleton.1 hy
    exact ⟨.inr (spared_tail (by simpa [VS.mem] using k (0x0E, .set [8]) (by simp [blinkEnd, tailBox])) t2), fun i hi => (leap_tail t2 i hi).trans (leap_head t1 i hi)⟩

#print axioms spared_tick
end Smb.Level.Surface.Wake
