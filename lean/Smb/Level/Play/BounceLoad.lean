import Smb.Level.Play.BounceDue

/-!
# The level loader, and how long it holds the updater up

From `$AF6F` to `$AF92` the loader does one task, number `$71F`, or none. Where it fills the second picture buffer it sets `$773` to 6; the first buffer is then not emptied before the next frame.
`Area.load_step`: with the second buffer free the wait gets shorter with every task. For any area that passes the checks `StepsLoad`.
-/
namespace Smb.Level.Play.Bounce
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- `$71F` and `$773` behind task `t`; where `$773` is 0, the second buffer is still empty. With `t` = 0 there may be nothing to do yet. -/
def loadNext (t : UInt8) : List (UInt8 × UInt8) := if t = 0 then [(0, 0), (7, 0)] else [(t - 1, if ([1, 2, 3, 6, 7] : List UInt8).contains t then 6 else 0)]
def taskCase (t : UInt8) : Case := ⟨[(0x340, .set [0]), (0x71F, .set [t]), (0x773, .set [0])], (loadNext t).map fun p => (if p.2 = 6 then [] else [(0x340, .set [0])]) ++ [(0x71F, .set [p.1]), (0x773, .set [p.2])]⟩
/-- The second buffer is in use: the loader waits. -/
def fullCase : Case := ⟨[(0x773, .set [6])], [[(0x773, .set [6])]]⟩
/-- What the loader writes: scratch, the enemies' slots, the stack, the second buffer, the map and its own cells. -/
def loadW : List (UInt16 × UInt16) := [(0, 8), (0xC, 0xD), (0x0F, 0x14), (0x16, 0x1B), (0x6E, 0x73), (0x87, 0x8C), (0xB6, 0xBB), (0xCF, 0xD4), (0x10D, 0x10D), (0x1ED, 0x1F9),
  (0x340, 0x37F), (0x3F9, 0x3FF), (0x500, 0x6AD), (0x6B0, 0x6B2), (0x6BC, 0x6BC), (0x71F, 0x721), (0x725, 0x726), (0x728, 0x732), (0x734, 0x735), (0x73D, 0x73D), (0x75D, 0x75D), (0x773, 0x773)]
/-- Checked by running it. -/
def _root_.Smb.Level.Play.Area.loadOk (A : Area) (hints : String) (cs : List Case) : Bool := A.crossOk hints .top .top 0xAF6F 0xAF92 0xF9 (cs.map fun q => (loadW, q))
/-- Between frames; within one it can be 8. -/
def tasks : List UInt8 := [0, 1, 2, 3, 4, 5, 6, 7]
structure _root_.Smb.Level.Play.Area.StepsLoad (A : Area) : Prop where
  task : ∀ r, A.Mem r → r 0x71F ∈ tasks
  sel : (gAt A.G 0x773).sub (.set [0, 6]) = true
  full : ∃ h, A.loadOk h [fullCase] = true
  steps : ∀ t ∈ tasks, ∃ h cs, taskCase t ∈ cs ∧ A.loadOk h cs = true

theorem next_less : (tasks.all fun t => (loadNext t).all fun p => decide ((if p.2 = 6 then waitOf p.1 else 0) < waitOf t)) = true := by native_decide

/-- **One task of the loader.** -/
theorem _root_.Smb.Level.Play.Area.load_step {A : Area} (L : A.StepsLoad) {c : Plan.Core} (h : At 0xAF6F 0xF9 c) (hf : c.p.regs.p &&& 0x3C = 0x24) (mem : A.Mem c.p.ram)
    (h3 : c.p.ram 0x340 = 0) : Thru A.spec V c fun c' => A.Across 0xAF92 0xF9 loadW c.p.ram c' ∧ (c'.p.ram 0x340 = 0 ∨ c'.p.ram 0x773 = 6) ∧ (c.p.ram 0x773 = 0 → wait c'.p.ram < waitOf (c.p.ram 0x71F)) := by
  have ht : c.p.ram 0x71F ∈ tasks := L.task _ mem
  have hs : c.p.ram 0x773 ∈ ([0, 6] : List UInt8) := set_mem.1 (VS.sub_sound L.sel (mem.glob _))
  by_cases z : c.p.ram 0x773 = 0
  · obtain ⟨hh, cs, hcs, ok⟩ := L.steps _ ht
    refine (Area.cross ok (List.mem_map.2 ⟨_, hcs, rfl⟩) h hf rfl (fun d hd => ?_) mem).mono ?_
    · simp only [taskCase, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact one_mem.2 h3
      · exact one_mem.2 rfl
      · exact one_mem.2 z
    · rintro c' ⟨a, _, q, hq, post⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      have e1 : c'.p.ram 0x71F = p.1 := one_mem.1 (post (0x71F, .set [p.1]) (by simp))
      have e2 : c'.p.ram 0x773 = p.2 := one_mem.1 (post (0x773, .set [p.2]) (by simp))
      refine ⟨a, ?_, fun _ => ?_⟩
      · by_cases six : p.2 = 6
        · exact .inr (e2.trans six)
        · rw [ite_eq_right six] at post; exact .inl (one_mem.1 (post (0x340, .set [0]) (by simp)))
      have := List.all_eq_true.1 (List.all_eq_true.1 next_less _ ht) p hp
      unfold wait; rw [e1, e2]; simpa using this
  · obtain ⟨hh, ok⟩ := L.full
    refine (Area.cross ok (List.mem_map.2 ⟨_, List.mem_singleton.2 rfl, rfl⟩) h hf rfl (fun d hd => ?_) mem).mono fun c' ⟨a, _, q, hq, post⟩ => ⟨a, .inr ?_, fun e => absurd e z⟩
    · rw [List.mem_singleton.1 hd]
      exact one_mem.2 (by simpa [z] using hs)
    · rw [List.mem_singleton.1 hq] at post
      exact one_mem.1 (post (0x773, .set [6]) (List.mem_singleton.2 rfl))

#print axioms Area.load_step
end Smb.Level.Play.Bounce
