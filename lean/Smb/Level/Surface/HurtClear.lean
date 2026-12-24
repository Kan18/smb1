import Smb.Level.Surface.HurtCuts
import Smb.Level.Play.HurtRead
import Smb.Level.Surface.ArcMeets

/-!
# Clear of the goombas nothing hurts him

`clear_unhurt`, `right_unhurt`: from the enemies on, if he is right of both goombas (`Arcs.Clear`, `Right`), no misc object is a hammer (`Coins`) and no mushroom is out (`Bare5`), `$0E` is 8 at the end of
the frame, or `$B` because the game timer has run out. `Coins` has to be asked for: `late` leaves `$30..$32` free. The five turns are `five_by`; the check `calm_ok` is from the sixth turn on.
-/
namespace Smb.Level.Surface.Hurts
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Play.Hurt Smb.Level.Surface
open Smb.Level.Surface.Hits (five_by)
open Smb.Level.Surface.Arcs (quiet_at)

/-- No mushroom or flower is out. -/
def Bare5 (r : Ram) : Prop := r 0x14 = 0 ∨ r 0x1B ≠ 0x2E
def calmC : Cells := (0x0E, .set [8]) :: (0x747, .set [0]) :: lowC
def quietJs : List (Station last) := [(.opt, lastHurts.forceJ, killM), (.must, lastHurts.loadJ, powerM)]
def flagsC : Cells := [(0x14, .set [1, 2]), (0x1B, .set [0x30, 0x31])]
def calmBox (l : Cells) : Box := { extEntry 0xAF05 0xF9 with x := .set [(5 : Foe).x], cells := sorted (l ++ calmC ++ turnC 5) }
def calmOk (l : Cells) : Bool := last.tripOk (tailH ++ "track 30 32\ntrack 14\ntrack 1b\n") none none powerM (cuts2 quietJs) [calmBox l] []
set_option maxRecDepth 100000 in
theorem calm_ok : ([offC 5, flagsC] : List Cells).all calmOk = true := by native_decide

theorem quiet_read {r r' : Ram} (e8 : r 0x0E = 8) (t : Trip true true powerM (effs2 quietJs) r r') : r' 0x0E = 8 ∨ r' 0x0E = 0xB := by
  have hm : (0x0E : UInt16) ∈ powerM.held := by decide
  have load {m : Follow} {x : Ram} (t : Trip true true m (effs2 [(.must, lastHurts.loadJ, powerM)]) x r') : ∃ y, m.Still x y ∧ r' 0x0E = y 0x0E := by
    obtain ⟨u, v, s, d, t⟩ := t.must
    have d : ∀ a ∈ restM.held, v a = u a := d.2
    exact ⟨u, s, (t.2.1 _ hm).trans (d _ (by decide))⟩
  rcases Trip.opt t with t | ⟨u, v, _, d, t⟩
  · obtain ⟨y, s, e⟩ := load t
    exact .inl ((e.trans (s.1 _ hm)).trans e8)
  · obtain ⟨y, s, e⟩ := load t
    exact .inr (e.trans (kill_stays s (force_eff (k := lastHurts) d)))

attribute [local irreducible] late last in
/-- **Where the goombas leave him alone (`Quiet`), and with no hammer, he is not hurt in this frame.** -/
theorem quiet_unhurt {G : Ram → Prop} {N n : Nat} (Q : Quiet G N) (hN : N ≤ 5000) (hn : n ≤ N) {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (H : Herd n n c.p.ram)
    (g : G c.p.ram) (e8 : c.p.ram 0x0E = 8) (z7 : c.p.ram 0x747 = 0) (co : Coins c.p.ram) (np : Bare5 c.p.ram) : Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xB) := by
  refine (five_by Q hN hn hn h b H g).bind fun c1 G => ?_
  have k {a : UInt16} (ha : (keeps.contains a) = true) : c1.p.ram a = c.p.ram a := G.own a (by simpa using ha)
  have e8 : c1.p.ram 0x0E = 8 := (k (by native_decide)).trans e8
  have coin (a : UInt16) (ha : a ∈ coinCells) : anyCoin.mem (c1.p.ram a) = true := by
    rw [G.own a (by revert a; native_decide)]
    obtain ⟨b, hb⟩ := low_coin (co a ha)
    exact VS.sub_sound (by cases b <;> decide) hb
  have base : Has calmC c1.p.ram := fun d hd => by
    simp only [calmC, lowC, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · simp [VS.mem, e8]
    · show (VS.set [0]).mem (c1.p.ram 0x747) = true
      rw [k (by native_decide), z7]; decide
    · exact coin _ (by decide)
    · exact coin _ (by decide)
    · exact coin _ (by decide)
  have run {l : Cells} (hl : l ∈ ([offC 5, flagsC] : List Cells)) (six : Has l c1.p.ram) : Thru late.spec V c1 fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xB) := by
    have f : last.Fit (calmBox l) c1 := by
      have f := G.here.fit ((six.app base).app G.tl).sort
      have m := f.mem.widen late_last
      exact ⟨f.code, f.ctrl, { f.hold with glob := m.glob }, m⟩
    rw [late_spec, ← last_spec]
    refine (Area.trip last_limits (Area.routine last_loader) quietJs _ _ _ _ (List.all_eq_true.1 calm_ok l hl) (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f
      (Needs2.trivial (fun j hj r => ?_) _)).mono fun c' t => ?_
    · simp only [quietJs, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact ⟨True.intro, True.intro⟩
      · exact True.intro
    · cases t with
      | done a _ _ _ _ t => exact ⟨a.pc, quiet_read e8 t⟩
      | fit l e => cases e
  by_cases w : Has (offC 5) c1.p.ram
  · exact run List.mem_cons_self w
  · refine run (List.mem_cons_of_mem _ List.mem_cons_self) fun d hd => ?_
    have on := six_on G.here.mem w
    have kd : (VS.set [0x2E, 0x30, 0x31]).mem (c1.p.ram 0x1B) = true := (G.herd.six.resolve_left w) (0x1B, _) (by simp [itemK])
    have n : c1.p.ram 0x1B ≠ 0x2E := by
      rw [G.five 0x1B (by decide)]
      refine np.resolve_left fun z => w fun d hd => ?_
      rw [List.mem_singleton.1 hd]
      show (VS.set [0]).mem (c1.p.ram 0x14) = true
      rw [G.five 0x14 (by decide), z]; decide
    simp only [flagsC, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact on
    · simpa [VS.mem, n] using kd

/-- Right of both by the clock (`Arcs.Clear`), and from pixel 3006 on (`Right`). -/
theorem clear_unhurt {n : Nat} (hn : n ≤ 5000) {m : UInt16} {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (H : Herd n n c.p.ram) (g : Arcs.Clear n m c.p.ram)
    (z7 : c.p.ram 0x747 = 0) (co : Coins c.p.ram) (np : Bare5 c.p.ram) : Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xB) :=
  quiet_unhurt (quiet_at hn m) hn (Nat.le_refl _) h b H g g.does z7 co np
theorem right_unhurt {n : Nat} (hn : n ≤ 401) {m : UInt16} {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (H : Herd n n c.p.ram) (g : Right m c.p.ram)
    (z7 : c.p.ram 0x747 = 0) (co : Coins c.p.ram) (np : Bare5 c.p.ram) : Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xB) :=
  quiet_unhurt (quiet_ctrl m) (by decide) hn h b H g g.does z7 co np

#print axioms clear_unhurt
end Smb.Level.Surface.Hurts
