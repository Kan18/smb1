import Smb.Level.Surface.SkyCheck
import Smb.Level.Surface.UnitBox

/-!
# Above the screen he stomps nobody: the runs

* `hid_kept`: from the enemies to the end of the frame, with `$3D0` at `$F0` or more, the stomp timer `$791` stays (the check is `hid_ok`).
* `behind`: from his routine to the collision, `moveRam`, and with `$B5` = 0 and `$CE` below `$E0` his offscreen bits `$3D0` are `$F0` or more. They are made at `$B14F`, for the
  place he has there: as in `boxes` the run is followed twice and joined at the first visit of `$B15A`.
-/
namespace Smb.Level
open Smb.Model.Play Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sim.Leaf Smb.Committed

/-- **`Thru.to_box`, up to the call that makes his offscreen bits.** -/
theorem Thru.to_offs {S : Spec} {r : Ram} {c : Plan.Core} {ks : List Rows} (w : Walks (msPreApply (ctrlInApply r))) (n3 : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2)
    (watch : Watch S) (still : stillRows ks = true) (out : S.out r = false) (h : Stage (Inv ks) r 0xB0E9 0xF7 c) :
    Thru S playerAvoid c (Stage (Inv ks) (scrollApply (ctrl2Apply (stepRam (msPreApply (ctrlInApply r))))) 0xB14F 0xF7) := by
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
  exact Thru.free [] (none _) u4 (done_scroll (still_scroll.keeps still) _) watch o4 h
end Smb.Level

namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play

/-! ## From the enemies on -/

attribute [local irreducible] late last in
/-- **Out of sight, no stomp.** -/
theorem hid_kept {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (e : c.p.ram 0x0E = 8) (hid : 0xF0 ≤ c.p.ram 0x3D0) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ c'.p.ram 0x791 = c.p.ram 0x791 := by
  have k : Has (hidC ++ nineC) c.p.ram := fun d hd => by
    rcases List.mem_append.1 hd with hd | hd
    · rw [List.mem_singleton.1 hd]; exact mem_bytes.2 (by simpa using hid)
    rcases List.mem_append.1 (show d ∈ [(0x0E, VS.set [8])] ++ bodyC from hd) with hd | hd
    · rw [List.mem_singleton.1 hd]; simp [VS.mem, e]
    · exact b d hd
  have f : last.Fit hidBox c := by
    have f := h.fit k.sort
    have m := f.mem.widen late_last
    exact ⟨f.code, f.ctrl, { f.hold with glob := m.glob }, m⟩
  rw [late_spec, ← last_spec]
  refine (Area.trip last_limits (Area.routine last_loader) hidJs _ _ _ _ hid_ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f
    (Needs2.trivial (fun j hj r => by rw [List.mem_singleton.1 hj]; exact True.intro) _)).mono fun c' T => ?_
  cases T with
  | done a _ _ _ _ t =>
    obtain ⟨x, y, h1, h2, t⟩ := Trip.must t
    exact ⟨a.pc, (t.2.1 _ (by simp [hidM])).trans ((h2.2 _ (by simp)).trans (h1.1 _ (by simp [hidM])))⟩
  | fit l e => cases e

/-! ## From his routine to the collision -/

def offW : List (UInt16 × UInt16) := [(0, 7), (0x1E0, 0x1F7), (0x3D0, 0x3D0)]
/-- He is above the screen, all of him; the pixel 0 is a case of its own because of the borrow. -/
def aloneC : List Cells := [[(0xB5, .set [0]), (0xCE, .set [0])], [(0xB5, .set [0]), (0xCE, bytes fun u => 1 ≤ u && u < 0xE0)]]
def offFam : List Family := [⟨offW, ⟨[], [[]]⟩ :: aloneC.map fun l => ⟨l, [hidC]⟩⟩]
theorem off_ok : late.familiesOk (headHints ++ "\ntrack 3d0\n") .top 0xB14F 0xB152 0xF7 offFam = true := by native_decide
theorem off_stretch : late.stretchOk frameHints 0xB0E9 0xB14F 0xF7 [(0x0E, .set [8])] moveRanges = true := by native_decide

/-- If all of him is above the screen, his offscreen bits say so. -/
def Unseen (r : Ram) : Prop := r 0xB5 = 0 → r 0xCE < 0xE0 → 0xF0 ≤ r 0x3D0

private theorem alone_case {r : Ram} (z : r 0xB5 = 0) (l : r 0xCE < 0xE0) : ∃ k ∈ aloneC, Has k r := by
  by_cases o : r 0xCE = 0
  · refine ⟨_, List.mem_cons_self, fun d hd => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, z]
    · simp [VS.mem, o]
  · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun d hd => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, z]
    · refine mem_bytes.2 ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by revert o; generalize r 0xCE = u; intro o; bv_decide, l⟩

/-- The call at `$B14F`. -/
theorem offs_run {c : Plan.Core} (h : Here 0xB14F 0xF7 .top c) : Thru late.spec (0xB152 :: V) c fun c' => Here 0xB152 0xF7 .top c' ∧ Unseen c'.p.ram := by
  have go {q : Smb.Level.Play.Case} (hq : q ∈ (⟨[], [[]]⟩ :: aloneC.map fun l => (⟨l, [hidC]⟩ : Smb.Level.Play.Case))) (k : Has q.pre c.p.ram)
      (f : ∀ r', r' 0xB5 = c.p.ram 0xB5 → r' 0xCE = c.p.ram 0xCE → (∃ l ∈ q.posts, Has l r') → Unseen r') :
      Thru late.spec (0xB152 :: V) c fun c' => Here 0xB152 0xF7 .top c' ∧ Unseen c'.p.ram :=
    (did_at off_ok (List.mem_singleton.2 rfl) hq h.here h.flags rfl k h.mem).mono fun c' ⟨a, _, p⟩ =>
      ⟨⟨a.here, a.flags, a.mem, rfl⟩, f _ (a.same _ (by decide) (by decide)) (a.same _ (by decide) (by decide)) p⟩
  by_cases k : c.p.ram 0xB5 = 0 ∧ c.p.ram 0xCE < 0xE0
  · obtain ⟨l, hl, m⟩ := alone_case k.1 k.2
    refine go (List.mem_cons_of_mem _ (List.mem_map.2 ⟨l, hl, rfl⟩)) m fun r' _ _ ⟨p, hp, q⟩ _ _ => ?_
    obtain rfl := List.mem_singleton.1 hp
    simpa using mem_bytes.1 (q _ (List.mem_singleton.2 rfl))
  · exact go List.mem_cons_self (fun _ h => absurd h List.not_mem_nil) fun r' b d _ z l => absurd ⟨b ▸ z, d ▸ l⟩ k

private theorem mode_mem {c : Plan.Core} (e : c.p.ram 0x0E = 8) : ∀ d ∈ [((0x0E : UInt16), VS.set [8])], d.2.mem (c.p.ram d.1) = true := fun d hd => by
  rw [List.mem_singleton.1 hd]; simp [VS.mem, e]

private theorem stack_move : ∀ d ∈ stackC, d.1 < 0x800 ∧ inRanges moveRanges d.1 = false := by decide

/-- `move_stage`, at `$B14F`. -/
theorem off_stage {c : Plan.Core} (h : Here 0xB14F 0xF7 .top c) (k : Has stackC c.p.ram) :
    ∃ ks, stillRows ks = true ∧ Smb.Sim.Stage (Smb.Level.Inv ks) c.p.ram 0xB14F 0xF7 c := by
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

/-- `Unseen` at the first visit of `$B15A`. -/
theorem off_first {c : Plan.Core} (h : Here 0xB0E9 0xF7 .top c) (k : Has stackC c.p.ram) (e : c.p.ram 0x0E = 8) (w : Steady c.p.ram) :
    Thru late.spec (0xB15A :: V) c fun c' => c'.p.regs.pc = 0xB15A ∧ Unseen c'.p.ram := by
  obtain ⟨ks, still, st⟩ := move_stage h k
  have to := (Area.stretch off_stretch h.here h.flags (mode_mem e) h.mem).avoiding
    (Thru.to_offs w.walks w.state (watch_spec late) still (h.mem.quiet late_limits) st) (e := 0xB15A) (by decide) (fun _ q => q.here.pc)
  refine to.bind fun c1 q => ?_
  obtain ⟨ks, still, s1⟩ := off_stage ⟨q.here, q.flags, q.mem, rfl⟩ (k.same fun d hd => q.same _ (stack_move d hd).1 (stack_move d hd).2)
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := calm_tables2
  simp only [Bool.and_eq_true] at u6
  have leaf := Thru.leafWith Leaf.check_offs1 u6.1 (leafStill_pre u6.2) (leafStill_keeps u6.2 still) (watch_spec late) (q.mem.quiet late_limits) s1
  refine ((offs_run ⟨q.here, q.flags, q.mem, rfl⟩).avoiding leaf (e := 0xB15A) (by decide) (fun _ q => q.here.pc)).bind fun c2 ⟨h2, un⟩ => ?_
  refine (did_at box_ok (List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) h2.here h2.flags rfl (fun _ h => absurd h List.not_mem_nil) h2.mem).mono ?_
  rintro c' ⟨a, _, _⟩
  refine ⟨a.here.pc, fun z l => ?_⟩
  rw [a.same 0xB5 (by decide) (by decide)] at z
  rw [a.same 0xCE (by decide) (by decide)] at l
  rw [a.same 0x3D0 (by decide) (by decide)]
  exact un z l

/-- **From his routine to the collision**, with his offscreen bits. -/
theorem behind {c : Plan.Core} (h : Here 0xB0E9 0xF7 .top c) (k : Has stackC c.p.ram) (e : c.p.ram 0x0E = 8) (w : Steady c.p.ram) :
    Thru late.spec V c fun d => (Here 0xB15A 0xF7 .top d ∧ Has stackC d.p.ram ∧ Moved c.p.ram d.p.ram) ∧ Unseen d.p.ram := by
  refine (((move_first h k e w).both (off_first h k e w) List.mem_cons_self (fun _ q => q.1.here.pc) (fun _ q => q.1)).mono_avoid
    fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
  rintro c' ⟨⟨q, ag⟩, _, b⟩
  exact ⟨⟨⟨q.here, q.flags, q.mem, rfl⟩, k.same fun d hd => q.same _ (stack_move d hd).1 (stack_move d hd).2, ag, q.same⟩, b⟩

#print axioms hid_kept
#print axioms behind
end Smb.Level.Surface.Steer
