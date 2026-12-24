import Smb.Level.Surface.UnitTrailFrame
import Smb.Level.Surface.UnitBoxCheck
import Smb.Level.Room.CalmDown

/-!
# Behind his movement his box is made for the place he has

`boxes : Boxes`. The run from `$B0E9` to `$B15A` is followed twice, both times to the first visit of `$B15A`, and joined there (`Thru.both`): once with `moveRam` (`move_first`), and
once through `$B152`, where the area's memory gives the size of the box, and `boxed_with` makes it (`box_first`). That `$B15A` is not met before `$B152` comes from the first
part of `Thru.move` (`Thru.to_box`).
-/
namespace Smb.Level
open Smb.Model.Play Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sim.Leaf Smb.Committed

/-- A run to the first visit of `b` does not meet `e`, if some run to `b` does not. -/
theorem Thru.avoiding {S : Spec} {V W : List UInt16} {b e : UInt16} {c : Plan.Core} {Q R : Plan.Core → Prop} (h : Thru S (b :: V) c Q) (h' : Thru S W c R)
    (he : e ∈ W) (hr : ∀ c', R c' → c'.p.regs.pc = b) : Thru S (e :: V) c Q := by
  intro δ _ t e0 k hk
  have clear {m : Nat} (hm : m ≤ k) (s : Sound S (b :: V) t m) : Sound S (e :: V) t m := by
    refine ⟨s.bad, s.quiet, s.good, fun j hj => ⟨(s.before j hj).1, (s.before j hj).2.1, fun mem => ?_⟩⟩
    rcases List.mem_cons.1 mem with p | p
    · rcases h' δ t e0 m (clean_le hk hm) with ⟨s', _⟩ | ⟨m', hm', s', r⟩
      · exact (s'.before j hj).2.2 (p ▸ he)
      · rcases Nat.lt_or_ge m' m with lt | ge
        · have q : pcAt t m' = b := hr _ r
          exact (s.before m' lt).2.2 (q ▸ List.mem_cons_self)
        · exact (s'.before j (by omega)).2.2 (p ▸ he)
    · exact (s.before j hj).2.2 (List.mem_cons_of_mem _ p)
  rcases h δ t e0 k hk with ⟨s, a⟩ | ⟨m, hm, s, q⟩
  · exact .inl ⟨clear (Nat.le_refl _) s, a⟩
  · exact .inr ⟨m, hm, clear hm s, q⟩

/-- **`Thru.move`, up to the call that places him on the screen.** -/
theorem Thru.to_box {S : Spec} {r : Ram} {c : Plan.Core} {ks : List Rows} (w : Walks (msPreApply (ctrlInApply r))) (n3 : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2)
    (watch : Watch S) (still : stillRows ks = true) (out : S.out r = false) (h : Stage (Inv ks) r 0xB0E9 0xF7 c) :
    Thru S playerAvoid c (Stage (Inv ks) (scrollApply (ctrl2Apply (stepRam (msPreApply (ctrlInApply r))))) 0xB152 0xF7) := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := calm_tables
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := calm_tables2
  have none : ∀ q : Ram, Rows.Holds [] q := fun _ _ hd => absurd hd (by simp)
  have o1 := calm_ctrlIn.out watch out
  have o2 := calm_ms.out watch o1
  have e1 : ctrlInApply r 0x1D = r 0x1D := by
    simp only [ctrlInApply, show ((0x1D : UInt16) == 0x6FC) = false from rfl, show ((0x1D : UInt16) == 0x0A) = false from rfl,
      show ((0x1D : UInt16) == 0x0B) = false from rfl, show ((0x1D : UInt16) == 0x0C) = false from rfl, Bool.cond_false, Bool.cond_self]
  refine (Thru.free [] (none _) t1 (done_ctrlIn (still_ctrlIn.keeps still) r) watch out h).bind fun _ h => ?_
  refine (Thru.free [(0x1D, .set [0, 1, 2])] (by
    intro d hd
    obtain rfl := List.mem_singleton.1 hd
    show (VS.set [0, 1, 2]).mem (ctrlInApply r 0x1D) = true
    rw [e1]; rcases n3 with e | e | e <;> rw [e] <;> rfl) t2
    (done_msPre (still_ms.keeps still) _ (by rw [e1]; rcases n3 with e | e | e <;> rw [e] <;> decide)) watch o1 h).bind fun _ h => ?_
  refine (walks_step w watch still o2 h).bind fun _ h => ?_
  have o3 := calm_step.out watch o2
  refine (Thru.free [] (none _) u3 (done_ctrl2 (still_ctrl2.keeps still) _) watch o3 h).bind fun _ h => ?_
  have o4 := calm_ctrl2.out watch o3
  refine (Thru.free [] (none _) u4 (done_scroll (still_scroll.keeps still) _) watch o4 h).bind fun _ h => ?_
  have o5 := calm_scroll.out watch o4
  simp only [Bool.and_eq_true] at u6
  exact Thru.leafWith check_offs1 u6.1 (leafStill_pre u6.2) (leafStill_keeps u6.2 still) watch o5 h
end Smb.Level

namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Routine.EnemyBox (at16)

/-- What `Thru.move` needs, in the area. -/
theorem move_stage {c : Plan.Core} (h : Here 0xB0E9 0xF7 .top c) (k : Has stackC c.p.ram) :
    ∃ ks, stillRows ks = true ∧ Smb.Sim.Stage (Smb.Level.Inv ks) c.p.ram 0xB0E9 0xF7 c := by
  have fr : FrameOk 0xF7 c.p.ram := by
    have val {a : UInt16} {u : UInt8} (h' : (a, VS.set [u]) ∈ stackC) : c.p.ram a = u := by simpa [VS.mem] using k _ h'
    intro e he
    have he : e ∈ ([(0x1F8, 0xF5), (0x1F9, 0xAE), (0x1FA, 0x77), (0x1FB, 0x81)] : List (UInt16 × UInt8)) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact val (by simp [stackC, moveStack])
  have hp := steer_move
  simp only [Area.stretchAt, Bool.and_eq_true, List.any_eq_true, List.mem_range] at hp
  obtain ⟨⟨⟨⟨_, h778⟩, _⟩, _⟩, n, hn, hb⟩ := hp
  exact ⟨moveRows, moveRows_still, h.here, fun _ _ => rfl, ⟨⟨_, List.mem_singleton.2 rfl, fun d hd => by
    rw [List.mem_singleton.1 hd]; exact VS.sub_sound h778 (h.mem.glob 0x778)⟩, (h.mem.rel n hn).2 hb⟩, fr⟩

private theorem mode_mem {c : Plan.Core} (e : c.p.ram 0x0E = 8) : ∀ d ∈ [((0x0E : UInt16), VS.set [8])], d.2.mem (c.p.ram d.1) = true := fun d hd => by
  rw [List.mem_singleton.1 hd]; simp [VS.mem, e]

/-- The movement, to the first visit of `$B15A`. -/
theorem move_first {c : Plan.Core} (h : Here 0xB0E9 0xF7 .top c) (k : Has stackC c.p.ram) (e : c.p.ram 0x0E = 8) (w : Steady c.p.ram) :
    Thru late.spec (0xB15A :: V) c fun c' => late.Across 0xB15A 0xF7 moveRanges c.p.ram c' ∧ AgreeM c'.p.ram (moveRam c.p.ram) := by
  obtain ⟨ks, still, st⟩ := move_stage h k
  have hst : late.stretchOk frameHints 0xB0E9 0xB15A 0xF7 [(0x0E, .set [8])] moveRanges = true := by
    have hp := steer_move
    simp only [Area.stretchAt, Bool.and_eq_true] at hp
    exact hp.1.1.1.1
  exact ((Area.stretch hst h.here h.flags (mode_mem e) h.mem).join (fun _ q => q.here.pc)
    (Thru.move w.walks w.state (watch_spec late) still (h.mem.quiet late_limits) st) (by decide) (fun _ q => q.here.pc)
    fun δ _ t q ok => jsr_ok t q.here ok).mono fun c' ⟨q, v⟩ => ⟨q, v.agree⟩

/-- His box, at the first visit of `$B15A`. -/
theorem box_first {c : Plan.Core} (h : Here 0xB0E9 0xF7 .top c) (k : Has stackC c.p.ram) (e : c.p.ram 0x0E = 8) (w : Steady c.p.ram) :
    Thru late.spec (0xB15A :: V) c fun c' => c'.p.regs.pc = 0xB15A ∧ Boxed c'.p.ram := by
  obtain ⟨ks, still, st⟩ := move_stage h k
  have to := (Area.stretch box_stretch h.here h.flags (mode_mem e) h.mem).avoiding
    (Thru.to_box w.walks w.state (watch_spec late) still (h.mem.quiet late_limits) st) (e := 0xB15A) (by decide) (fun _ q => q.here.pc)
  refine to.bind fun c1 q => ?_
  have h1 : Here 0xB152 0xF7 .top c1 := ⟨q.here, q.flags, q.mem, rfl⟩
  have run := did_at box_ok (List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) h1.here h1.flags rfl (fun _ h => absurd h List.not_mem_nil) h1.mem
  refine (run.value (b := 0xB15A) (Z := fun f => f.ram 0x4AC = c1.p.ram 0x86 - c1.p.ram 0x71C + 2 ∧ f.ram 0x4AE = c1.p.ram 0x86 - c1.p.ram 0x71C + 14 ∨
      f.ram 0x4AC = c1.p.ram 0x86 - c1.p.ram 0x71C + 3 ∧ f.ram 0x4AE = c1.p.ram 0x86 - c1.p.ram 0x71C + 13) List.mem_cons_self
    (fun _ a => a.1.here.pc) ⟨_, rfl, his_at h1⟩).mono ?_
  rintro c' ⟨⟨a, _, _⟩, z⟩
  refine ⟨a.here.pc, ?_⟩
  unfold Boxed HisBox edge16
  rw [at16_low, a.same 0x86 (by decide) (by decide), a.same 0x71C (by decide) (by decide)]
  exact z

private theorem stack_move : ∀ d ∈ stackC, d.1 < 0x800 ∧ inRanges moveRanges d.1 = false := by decide

/-- **Behind his movement his box is the one for his place.** -/
theorem boxes : Boxes := fun c h k e w => by
  refine (((move_first h k e w).both (box_first h k e w) List.mem_cons_self (fun _ q => q.1.here.pc) (fun _ q => q.1)).mono_avoid
    fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
  rintro c' ⟨⟨q, ag⟩, _, b⟩
  exact ⟨⟨⟨q.here, q.flags, q.mem, rfl⟩, k.same fun d hd => q.same _ (stack_move d hd).1 (stack_move d hd).2, ag, q.same⟩, b⟩

#print axioms boxes
end Smb.Level.Surface.Steer
