import Smb.Level.Surface.PurseEven3
import Smb.Level.Surface.PurseEven4
import Smb.Level.Surface.PurseEven6
import Smb.Level.Surface.PurseAway3
import Smb.Level.Surface.PurseAway4
import Smb.Level.Surface.PurseAway6
import Smb.Level.Surface.PurseOdd
import Smb.Level.Surface.PurseNine
import Smb.Level.Surface.PurseSix
import Smb.Level.Surface.PurseGrow
import Smb.Level.Surface.HurtTail
import Smb.Level.Surface.PurseFrame

/-!
# From the enemies on: when he is not hurt

`c` is at the enemies; `$0E` ≠ `$A` at the end of the frame

* `stray_even`: in a pipe, on the pole or in a hole, in an even frame;
* `stray_odd`: the same in an odd frame, if no misc object is a hammer (`Coins`);
* `ctrl_odd`: in normal control in an odd frame, with `Coins`;
* `clear_calm`: in normal control, clear of both goombas (`Arcs.Clear`), with `Coins`, if the sixth slot has no power-up or one that has just come out of its block.

`stray_nine`: the frame counter stays, whatever he does.
-/
namespace Smb.Level.Surface.Purse
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Play.Hurt Smb.Level.Surface Smb.Level.Surface.Hurts
open Smb.Level.Surface.Hits (five_by)
open Smb.Level.Surface.Arcs (quiet_at)

variable {c : Plan.Core} {r r' : Ram}

attribute [local irreducible] late last in
/-- A check in `last` from the enemies to the end. -/
theorem tail_run {hints : String} {m : Follow} {js : List (Station last)} {l : Cells} (ok : last.tripOk hints none none m (cuts2 js) [{ extEntry 0xAEF6 0xF9 with cells := l }] [] = true)
    (free : ∀ j ∈ js, ∀ r, j.2.1.need r) (h : Here 0xAEF6 0xF9 .top c) (k : Has l c.p.ram) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ Trip true true m (effs2 js) c.p.ram c'.p.ram := by
  have f : last.Fit { extEntry 0xAEF6 0xF9 with cells := l } c := by
    have f := h.fit k
    have m := f.mem.widen late_last
    exact ⟨f.code, f.ctrl, { f.hold with glob := m.glob }, m⟩
  rw [late_spec, ← last_spec]
  refine (Area.trip last_limits (Area.routine last_loader) js _ _ _ _ ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f (Needs2.trivial free _)).mono fun c' T => ?_
  cases T with
  | done a _ _ _ _ t => exact ⟨a.pc, t⟩
  | fit l e => cases e

private theorem load_free {m : Follow} : ∀ j ∈ ([(.must, lastHurts.loadJ, m)] : List (Station last)), ∀ r, j.2.1.need r := fun j hj r => by rw [List.mem_singleton.1 hj]; exact True.intro
theorem parity (u : UInt8) : evens.mem u = true ∨ odds.mem u = true := by
  have := List.all_eq_true.1 (by native_decide : (allBytes.all fun u => evens.mem u || odds.mem u) = true) u (Smb.Level.Play.mem_allBytes u)
  simpa using this
theorem coins_low (co : Coins r) : Has lowC r := fun d hd => by
  have coin (a : UInt16) (ha : a ∈ coinCells) : anyCoin.mem (r a) = true := by
    obtain ⟨b, hb⟩ := low_coin (co a ha)
    exact VS.sub_sound (by cases b <;> decide) hb
  simp only [lowC, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> exact coin _ (by decide)
private theorem one_has {a : UInt16} {v : VS} (h : v.mem (r a) = true) : Has [(a, v)] r := fun d hd => by rw [List.mem_singleton.1 hd]; exact h

/-! ## In a pipe, on the pole, in a hole -/

private theorem away_read {e : UInt8} (he : e ∈ ([3, 4, 6] : List UInt8)) (z : r 0x0E = e) (t : Trip true true awayM (effs2 awayJs) r r') : r' 0x0E ≠ 0xA := by
  have go {x y : Ram} (s : awayM.Still x y) (h : x 0x0E ∈ ([3, 4, 5, 6] : List UInt8)) : y 0x0E ∈ ([3, 4, 5, 6] : List UInt8) := by
    rcases s.2 (0x0E, .set [3, 4, 5, 6]) (List.mem_singleton.2 rfl) with k | k
    · rw [show y 0x0E = x 0x0E from k]; exact h
    · simpa [VS.mem] using k
  obtain ⟨u, v, s, d, t⟩ := Trip.must t
  have d : ∀ a ∈ restM.held, v a = u a := d.2
  have h : r 0x0E ∈ ([3, 4, 5, 6] : List UInt8) := by
    rw [z]; exact (by decide : ∀ e ∈ ([3, 4, 6] : List UInt8), e ∈ ([3, 4, 5, 6] : List UInt8)) e he
  have k := go t.2 (by rw [d _ (by decide)]; exact go s h)
  intro a; rw [a] at k; exact absurd k (by decide)

private theorem away_run {l : Cells} (ok : ∀ e ∈ ([3, 4, 6] : List UInt8), awayOk l e = true) (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram)
    (e : c.p.ram 0x0E = 3 ∨ c.p.ram 0x0E = 4 ∨ c.p.ram 0x0E = 6) (k : Has l c.p.ram) : Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ c'.p.ram 0x0E ≠ 0xA := by
  have he : c.p.ram 0x0E ∈ ([3, 4, 6] : List UInt8) := by simpa using e
  exact (tail_run (ok _ he) load_free h (((one_has (by simp [VS.mem])).app k).app b).sort).mono fun _ ⟨p, t⟩ => ⟨p, away_read he rfl t⟩

theorem stray_even (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (e : c.p.ram 0x0E = 3 ∨ c.p.ram 0x0E = 4 ∨ c.p.ram 0x0E = 6) (v : evens.mem (c.p.ram 9) = true) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ c'.p.ram 0x0E ≠ 0xA := away_run (by simpa using ⟨even3, even4, even6⟩) h b e (one_has v)
theorem stray_odd (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (e : c.p.ram 0x0E = 3 ∨ c.p.ram 0x0E = 4 ∨ c.p.ram 0x0E = 6) (v : odds.mem (c.p.ram 9) = true) (co : Coins c.p.ram) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ c'.p.ram 0x0E ≠ 0xA := away_run (by simpa using ⟨away3, away4, away6⟩) h b e ((one_has v).app (coins_low co))

theorem stray_nine (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) : Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ c'.p.ram 9 = c.p.ram 9 :=
  (tail_run nine_ok load_free h b).mono fun _ ⟨p, t⟩ => ⟨p, by
    obtain ⟨u, v, s, d, t⟩ := Trip.must t
    have d : ∀ a ∈ restM.held, v a = u a := d.2
    exact ((t.2.1 _ (by decide)).trans (d _ (by decide))).trans (s.1 _ (by decide))⟩

/-! ## In normal control -/

theorem ctrl_odd (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (e8 : c.p.ram 0x0E = 8) (z7 : c.p.ram 0x747 = 0) (v : odds.mem (c.p.ram 9) = true) (co : Coins c.p.ram) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ c'.p.ram 0x0E ≠ 0xA := by
  refine (tail_run odd_ok (fun j hj r => ?_) h ((((one_has (by simp [VS.mem, e8])).app (one_has (by simp [VS.mem, z7]))).app ((one_has v).app (coins_low co))).app b).sort).mono fun _ ⟨p, t⟩ => ⟨p, fun a => ?_⟩
  · simp only [oddJs, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact ⟨True.intro, True.intro⟩
    · exact True.intro
  · have t : Trip true true powerM (effs2 quietJs) _ _ := t
    rcases quiet_read e8 t with k | k <;> rw [k] at a <;> exact absurd a (by decide)

/-! ## A fresh power-up -/

private theorem loadS_read {m : Follow} {x y : Ram} (t : Trip true true m (effs2 ([(.must, loadS, bothM)] : List (Station last))) x y) : ∃ u, m.Still x u ∧ y 0x0E = u 0x0E ∧ y 0x23 = u 0x23 := by
  obtain ⟨u, v, s, d, t⟩ := Trip.must t
  have d : ∀ a ∈ ([0x0E, 0x23] : List UInt16), v a = u a := d.2
  exact ⟨u, s, (t.2.1 _ (by decide)).trans (d _ (by decide)), (t.2.1 _ (by decide)).trans (d _ (by decide))⟩

/-- **It grows**, and that is all that happens to it. -/
theorem fresh_grows (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (e8 : c.p.ram 0x0E = 8) (f : Fresh c.p.ram) : Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ c'.p.ram 0x23 ≠ 0 := by
  have k : Has ((0x0E, .set [8]) :: freshC) c.p.ram := fun d hd => by
    simp only [freshC, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · simp [VS.mem, e8]
    · simp [VS.mem, f.1]
    · simp [VS.mem, f.2.1]
    · simp [VS.mem, f.2.2]
  refine (tail_run grow_ok (fun j hj r => by rw [List.mem_singleton.1 hj]; exact True.intro) h (k.app b).sort).mono fun c' ⟨p, t⟩ => ⟨p, ?_⟩
  have go {x y : Ram} (s : growM.Still x y) (h : x 0x23 = 1 ∨ x 0x23 = 2) : y 0x23 = 1 ∨ y 0x23 = 2 := by
    rcases s.2 (0x23, .set [1, 2]) (List.mem_singleton.2 rfl) with k | k
    · rw [show y 0x23 = x 0x23 from k]; exact h
    · simpa [VS.mem] using k
  obtain ⟨u, v, s, d, t⟩ := Trip.must t
  have d : ∀ a ∈ ([0x0E, 0x23] : List UInt16), v a = u a := d.2
  have w := go t.2 (by rw [d _ (by decide)]; exact go s (.inl f.2.2))
  rcases w with w | w <;> rw [w] <;> decide

theorem six_read (e8 : r 0x0E = 8) (t : Trip true true powerM (effs2 sixJs) r r') : r' 0x0E ≠ 0xA ∨ r' 0x23 = 0 := by
  -- `x`: in front of the rest `es`, with `$0E` not `$A`
  have load {m : Follow} {x : Ram} (P : Ram → Prop) (go : ∀ u, m.Still x u → u 0x0E ≠ 0xA ∨ u 0x23 = 0) (t : Trip true true m (effs2 ([(.must, loadS, bothM)] : List (Station last))) x r') : r' 0x0E ≠ 0xA ∨ r' 0x23 = 0 := by
    obtain ⟨u, s, a, b⟩ := loadS_read t
    rw [a, b]; exact go u s
  have keep {x : Ram} (h : x 0x0E ≠ 0xA) : ∀ u, powerM.Still x u → u 0x0E ≠ 0xA ∨ u 0x23 = 0 := fun u s => .inl (by rw [s.1 _ (by decide)]; exact h)
  have dies {x : Ram} (h : x 0x0E = 0xB) : ∀ u, killM.Still x u → u 0x0E ≠ 0xA ∨ u 0x23 = 0 := fun u s => .inl (by rw [kill_stays s h]; decide)
  have three {m : Follow} {x : Ram} (go : ∀ u, m.Still x u → u 0x0E ≠ 0xA ∨ u 0x23 = 0)
      (t : Trip true true m (effs2 ([(.opt, slotJ, zeroM), (.must, loadS, bothM)] : List (Station last))) x r') : r' 0x0E ≠ 0xA ∨ r' 0x23 = 0 := by
    rcases Trip.opt t with t | ⟨u, v, _, d, t⟩
    · exact load (fun _ => True) go t
    · have z := slot_eff d
      refine load (fun _ => True) (fun w s => .inr ?_) t
      rcases s.2 (0x23, .set [0]) (List.mem_singleton.2 rfl) with k | k
      · exact Eq.trans k z
      · simpa [VS.mem] using k
  have two {x : Ram} (h : x 0x0E ≠ 0xA)
      (t : Trip true true powerM (effs2 ([(.opt, lastHurts.forceJ, killM), (.opt, slotJ, zeroM), (.must, loadS, bothM)] : List (Station last))) x r') : r' 0x0E ≠ 0xA ∨ r' 0x23 = 0 := by
    rcases Trip.opt t with t | ⟨u, v, _, d, t⟩
    · exact three (keep h) t
    · exact three (dies (force_eff (k := lastHurts) d)) t
  rcases Trip.opt t with t | ⟨u, v, _, d, t⟩
  · exact two (by rw [e8]; decide) t
  · obtain ⟨_, _, a, _, _⟩ := struck (vs := [9, 0xC]) d
    refine two (fun k => ?_) t
    rw [k] at a; exact absurd a (by decide)

attribute [local irreducible] late last in
/-- **Clear of both goombas**, with no hammer about, and with no power-up or a fresh one. -/
theorem clear_calm {n : Nat} (hn : n ≤ 5000) {m : UInt16} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (H : Herd n n c.p.ram) (g : Arcs.Clear n m c.p.ram)
    (z7 : c.p.ram 0x747 = 0) (co : Coins c.p.ram) (np : Bare5 c.p.ram ∨ Fresh c.p.ram) : Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ c'.p.ram 0x0E ≠ 0xA := by
  rcases np with np | fr
  · exact (clear_unhurt hn h b H g z7 co np).mono fun _ ⟨p, k⟩ => ⟨p, fun a => by rcases k with k | k <;> rw [k] at a <;> exact absurd a (by decide)⟩
  have run : Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E ≠ 0xA ∨ c'.p.ram 0x23 = 0) := by
    refine (five_by (quiet_at hn m) hn (Nat.le_refl _) (Nat.le_refl _) h b H g).bind fun c1 G => ?_
    have k {a : UInt16} (ha : (keeps.contains a) = true) : c1.p.ram a = c.p.ram a := G.own a (by simpa using ha)
    have e8 : c1.p.ram 0x0E = 8 := (k (by native_decide)).trans g.does
    have base : Has calmC c1.p.ram := by
      refine ((one_has (a := 0x0E) (v := .set [8]) (by simp [VS.mem, e8])).app (one_has (a := 0x747) (v := .set [0]) ?_)).app (coins_low fun a ha => ?_)
      · rw [k (by native_decide), z7]; decide
      · rw [G.own a (by revert a; native_decide)]; exact co a ha
    have six : Has upC c1.p.ram := fun d hd => by
      simp only [upC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · show (VS.set [1, 2]).mem (c1.p.ram 0x14) = true
        rw [G.five 0x14 (by decide), fr.1]; decide
      · show (VS.set [0x2E]).mem (c1.p.ram 0x1B) = true
        rw [G.five 0x1B (by decide), fr.2.1]; decide
    have f : last.Fit (calmBox upC) c1 := by
      have f := G.here.fit ((six.app base).app G.tl).sort
      have m := f.mem.widen late_last
      exact ⟨f.code, f.ctrl, { f.hold with glob := m.glob }, m⟩
    rw [late_spec, ← last_spec]
    refine (Area.trip last_limits (Area.routine last_loader) sixJs _ _ _ _ six_ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f (Needs2.trivial (fun j hj r => ?_) _)).mono fun c' t => ?_
    · simp only [sixJs, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · exact True.intro
      · exact ⟨True.intro, True.intro⟩
      · exact True.intro
      · exact True.intro
    · cases t with
      | done a _ _ _ _ t => exact ⟨a.pc, six_read e8 t⟩
      | fit l e => cases e
  exact (run.both (fresh_grows h b g.does fr) (List.mem_singleton.2 rfl) (fun _ x => x.1) (fun _ x => x.1)).mono fun _ ⟨⟨p, k⟩, _, w⟩ => ⟨p, k.resolve_right w⟩

#print axioms stray_odd
#print axioms ctrl_odd
#print axioms clear_calm
end Smb.Level.Surface.Purse
