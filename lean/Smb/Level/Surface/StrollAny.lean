import Smb.Level.Surface.StrollChecks
import Smb.Level.Surface.StrollHead
import Smb.Level.Surface.StrollTail
import Smb.Level.Surface.StrollSteps

/-!
# A frame of the walk to the castle at any height

`stroll_any`: he walks to the castle between pixel `$C6B` and pixel 3266 (`Ambling`). Nothing is asked of his height, his size, `$747`, the screen, the map or what stands there.
Then the frame is safe and one of `Ambled`: it is paused, or a step of `Stroll true 0` behind which he is `Ambling` again, or a step with a wall on his right (bit 0 of `$490` is
clear: that is the castle), or he left the screen at the bottom (`$0E` is 6).
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Map (Known)
open Smb.Bound.SpeedLink (HC hc)
open Smb.Bound.Opening33 (X readX)

variable {r e s x y z : Ram}

/-! ## The frame's stations -/

def strideAny : Joint last := altJoint (autoJoint last last_auto) strollBands
def strollHeadJs : List (Station last) :=
  [(.must, pauseJoint last last_limits, strollHead), (.gate, masterJ, strollHead), (.each, strideAny, strollPast), (.opt, sideJoint last last_limits Halt.last_push last_side, strollPushed)]
def strollTailJs : List (Station last) :=
  [(.opt, seenJoint last last_limits 0xD2F2 [(0x746, .set [1])], wallTail), (.must, loadJointIn last last_limits (fun _ => True)
    (fun r _ => ⟨_, last_loads, pageCells_mem (UInt8.le_iff_toNat_le.2 (Nat.le_of_lt_succ (r 0x725).toNat_lt))⟩) (Area.loads last_loader) strollTail.held last_strollKeeps, strollTail)]

theorem stroll_watches : Watches strollHead := by unfold Watches; decide

/-! ## The first half -/

/-- From the start of the frame to the enemies. -/
structure Went (r e : Ram) : Prop where
  step : ∃ x y z d, FreeDown strollHead r x ∧ Autoed x y ∧ strollPast.Still y z ∧ (d = z ∨ Push.Pushed z d) ∧
    (e 0x490 &&& 1 = 1 → Push.px d = Push.px z ∨ Push.px d = (Push.px z + 1) % 65536) ∧
    (∀ a ∈ strollSpare, a ≠ 0x0E → e a = d a) ∧ Loose strollPast.loose d e

theorem stroll_went (t : Trip false true strollHead (effs2 strollHeadJs) r e) : Went r e := by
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
  have down' := FreeDown.of stroll_watches (s1.trans s2) down s3
  rcases t with t | t | ⟨z, q, s4, ⟨m, pd, o, odd⟩, t⟩
  · refine ⟨x, y, e, e, down', w, t.2.2, .inl rfl, fun _ => .inl rfl, fun _ _ _ => rfl, fun _ _ => .inl rfl⟩
  · cases t.1
  have s5 : strollPushed.Still q e := t.2
  have h490 : e 0x490 = q 0x490 := s5.1 _ (by decide)
  refine ⟨x, y, z, m, down', w, s4, .inr pd, fun h => odd (h490 ▸ h), fun a ha n => ?_, fun c hc => ?_⟩
  · have ha := (List.mem_filter.1 ha).1
    have n2 : a ≠ 0x490 := by rintro rfl; revert ha; decide
    rw [s5.1 a (List.mem_cons_of_mem _ (List.mem_filter.2 ⟨ha, by simpa using n⟩)), o a n2]
  · have n2 : c.1 ≠ 0x490 := by revert hc; revert c; decide
    rw [← o c.1 n2]; exact s5.2 c hc

theorem stroll_halt (t : Trip true false strollHead (effs2 strollHeadJs) r e) : strollHead.Still r e := by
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
  rcases t with t | t | ⟨z, q, s4, w, t⟩
  · cases t.2.1
  · cases t.1
  · cases t.1

/-! ## The second half -/

theorem stroll_tail (t : Trip true true strollTail (effs2 strollTailJs) s e) :
    (∀ a ∈ wallTail.held, e a = s a) ∧ (e 0x746 = s 0x746 ∨ s 0x746 = 1) := by
  have sub : ∀ a ∈ wallTail.held, a ∈ strollTail.held := by decide
  have load {m : Follow} {s : Ram} (t : Trip true true m (effs2 (strollTailJs.drop 1)) s e) :
      ∃ a, m.Still s a ∧ ∀ i ∈ strollTail.held, e i = a i := by
    rcases t with t | t | ⟨a, b, s1, k, t⟩
    · cases t.1
    · cases t.1
    exact ⟨a, s1, fun i hi => (t.2.1 i hi).trans (k.2 i hi)⟩
  rcases t with t | t | ⟨a, b, s1, ⟨k, one⟩, t⟩
  · obtain ⟨a, s1, k⟩ := load t.2
    exact ⟨fun i hi => (k i (sub i hi)).trans (s1.1 i (sub i hi)), .inl ((k _ (by decide)).trans (s1.1 _ (by decide)))⟩
  · cases t.1
  subst k
  obtain ⟨a', s2, k⟩ := load t
  have one : b 0x746 = 1 := by simpa [VS.mem] using one _ (List.mem_singleton.2 rfl)
  exact ⟨fun i hi => (k i (sub i hi)).trans ((s2.1 i hi).trans (s1.1 i (sub i hi))), .inr ((s1.1 _ (by decide)).symm.trans one)⟩

set_option maxRecDepth 20000 in
theorem stroll_knows (k : Knows lastStroll s) :
    (s 0x0E = 5 ∨ s 0x0E = 6) ∧ (s 0x490 &&& 1 = 1 ∧ s 0x746 = 0 ∨ s 0x490 &&& 1 = 0 ∧ s 0x746 = 1) := by
  have odd : ∀ u ∈ (List.range 128).map (fun i => (2 * i + 1).toUInt8), u &&& 1 = 1 := by decide
  have even : ∀ u ∈ ([0xFE] : List UInt8), u &&& 1 = 0 := by decide
  obtain ⟨b, hb, k⟩ := k
  simp only [lastStroll, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have k1 := k (0x0E, .set [5, 6]) (by simp [midBox])
    have k2 := k (0x490, odds) (by simp [midBox])
    have k3 := k (0x746, .set [0]) (by simp [midBox])
    exact ⟨by simpa [VS.mem] using k1, .inl ⟨odd _ (by simpa [odds, VS.mem] using k2), by simpa [VS.mem] using k3⟩⟩
  · have k1 := k (0x0E, .set [5, 6]) (by simp [midBox])
    have k2 := k (0x490, evens) (by simp [midBox])
    have k3 := k (0x746, .set [1]) (by simp [midBox])
    exact ⟨by simpa [VS.mem] using k1, .inr ⟨even _ (by simpa [evens, VS.mem] using k2), by simpa [VS.mem] using k3⟩⟩

theorem Went.tail (w : Went r s) (k : ∀ a ∈ wallTail.held, e a = s a) : Went r e := by
  obtain ⟨x, y, z, d, h1, h2, h3, h4, h5, h6, h7⟩ := w
  refine ⟨x, y, z, d, h1, h2, h3, h4, fun h => h5 (by rw [← k _ (by decide)]; exact h), fun a ha n => ?_, fun c hc => ?_⟩
  · exact (k a (List.mem_append_left _ (List.mem_append_left _ ha))).trans (h6 a ha n)
  · rw [k c.1 (by revert hc; revert c; decide)]; exact h7 c hc

/-! ## What the frame does to him -/

theorem same_place (h : ∀ a ∈ ([0x6D, 0x86, 0x71A, 0x71C] : List UInt16), e a = r a) : (hc e).P = (hc r).P ∧ (hc e).L = (hc r).L ∧ (hc e).D = (hc r).D := by
  have h1 := h 0x6D (by decide); have h2 := h 0x86 (by decide); have h3 := h 0x71A (by decide); have h4 := h 0x71C (by decide)
  simp only [hc, HC.P, HC.L, HC.D, h1, h2, h3, h4, and_self]
theorem same_pace (h : ∀ a ∈ ([0x6D, 0x86, 0x71A, 0x71C, 0x400] : List UInt16), e a = r a) : pace e = pace r := by
  have h1 := h 0x6D (by decide); have h2 := h 0x86 (by decide); have h3 := h 0x71A (by decide); have h4 := h 0x71C (by decide); have h5 := h 0x400 (by decide)
  have e1 : q32 (hc e) = q32 { hc r with pg := e 0x6D, px := e 0x86, sub := e 0x400, lp := e 0x71A, lx := e 0x71C } := rfl
  unfold pace
  rw [e1, h1, h2, h3, h4, h5]; rfl
theorem same_x (h : ∀ a ∈ ([0x705, 0x33, 0x45, 0x700, 0x703] : List UInt16), e a = r a) : readX e = { readX r with v := e 0x57 } := by
  have h1 := h 0x705 (by decide); have h2 := h 0x33 (by decide); have h3 := h 0x45 (by decide); have h4 := h 0x700 (by decide); have h5 := h 0x703 (by decide)
  simp only [readX, h1, h2, h3, h4, h5]

/-- In front of his routine nothing has happened but the timers. -/
theorem start (down : FreeDown strollHead r x) (auto : Autoed x y) (h : Ambling r) (near : pace r < 3267 * 256) (dry : r 0x74E ≠ 0) :
    ∃ q : Ram, (∀ i, i ≠ 0x1ED → i ≠ 0x1EE → q i = x i) ∧ Stepped q y ∧ (∀ {a : UInt16}, a ∈ strollHead.held → a ∉ ([0x747, 0x77F, 0x783, 0x789] : List UInt16) → q a = r a) ∧
      q 0x783 = 0 ∧ readX q = readX r ∧ pace q = pace r ∧ Steer q ∧ Ambling q ∧ q 0x6FC = 1 ∧ q 0x74E ≠ 0 ∧ pace q < 3267 * 256 := by
  obtain ⟨q, qx, stp⟩ := auto.stepped
  have old {a : UInt16} (ha : a ∈ strollHead.held) (n : a ∉ ([0x747, 0x77F, 0x783, 0x789] : List UInt16)) : q a = r a := by
    have c : ∀ a ∈ strollHead.held, a ∉ ([0x747, 0x77F, 0x783, 0x789] : List UInt16) → a < 0x800 ∧ inRanges masterRanges a = false ∧ a ≠ 0x1ED ∧ a ≠ 0x1EE := by decide
    obtain ⟨c1, c2, c3, c4⟩ := c a ha n
    rw [qx a c3 c4]; exact down.same a ha c1 c2
  have clock : q 0x783 = 0 := by
    rw [qx _ (by decide) (by decide)]
    rcases down.side with k | k
    · rw [k.2.1, h.run]; decide
    · rw [k.2.1, h.run]
  have pq : (hc q).P = (hc r).P ∧ (hc q).L = (hc r).L ∧ (hc q).D = (hc r).D :=
    same_place fun a ha => old (by revert ha; revert a; decide) (by revert ha; revert a; decide)
  have paceq : pace q = pace r := same_pace fun a ha => old (by revert ha; revert a; decide) (by revert ha; revert a; decide)
  have xq : readX q = readX r := by
    rw [same_x (e := q) (r := r) fun a ha => old (by revert ha; revert a; decide) (by revert ha; revert a; decide), old (by decide) (by decide)]; rfl
  have sq : Steer q := Coast.steer ⟨fun a ha => old (by revert ha; revert a; decide) (by revert ha; revert a; decide), .inl (old (by decide) (by decide)),
    fun c hc => .inl (old (by revert hc; revert c; decide) (by revert hc; revert c; decide))⟩ h.steer
  have hq : Ambling q := ⟨(qx _ (by decide) (by decide)).trans auto.engine, sq, (old (by decide) (by decide)).trans h.task, by rw [old (by decide) (by decide)]; exact h.free,
    clock, by rw [old (by decide) (by decide)]; exact h.onward, by rw [pq.1]; exact h.far, by rw [pq.2.2, pq.1]; exact h.spill, by rw [pq.1]; exact h.world⟩
  have pad : q 0x6FC = 1 := (qx _ (by decide) (by decide)).trans auto.right
  have dq : q 0x74E ≠ 0 := by rw [old (by decide) (by decide)]; exact dry
  have nq : pace q < 3267 * 256 := by rw [paceq]; exact near
  exact ⟨q, qx, stp, old, clock, xq, paceq, sq, hq, pad, dq, nq⟩

/-- What is left of `Ambling` behind the frame when a wall may have pushed him back. -/
structure Went.Done (r e : Ram) : Prop where
  tick : MasterTick r e
  time : e 0x759 = r 0x759
  joy : e 0x70B = r 0x70B
  stroll : Stroll true 0 (stroller 0 r) (stroller 0 e)
  steer : Steer e
  run : e 0x783 = 0
  onward : e 0x57 ≤ 0x28
  place : e 0x490 &&& 1 = 1 → 0xC6B ≤ (hc e).P ∧ ((hc e).D = 0xF0 → 0xC6C ≤ (hc e).P) ∧ (hc e).P < 0xFF00

theorem Went.done (w : Went r e) (h : Ambling r) (near : pace r < 3267 * 256) (dry : r 0x74E ≠ 0) : Went.Done r e := by
  obtain ⟨x, y, z, d, down, auto, st, push, odd, keep, loose⟩ := w
  obtain ⟨q, qx, stp, old, clock, xq, paceq, sq, hq, pad, dq, nq⟩ := start down auto h near dry
  obtain ⟨p1, p2, p3, p4, p5⟩ := auto_place hq pad dq nq stp
  have world := (hq.near nq).2
  have bc : colliding.Still y z := by
    refine ⟨fun a ha => st.1 a (by revert ha; revert a; decide), fun c hc => ?_⟩
    have in4 : ∀ c ∈ colliding.loose, ∃ c' ∈ strollPast.loose, c'.1 = c.1 ∧ c'.2.sub c.2 = true := by decide
    obtain ⟨c', h', e1, e2⟩ := in4 c hc
    rw [← e1]
    exact (st.2 c' h').imp id fun m => VS.sub_sound e2 m
  have b6 : z 0x6FF = y 0x6FF := st.1 _ (by decide)
  have cd : d = z ∨ Push.Pushed z d := push
  obtain ⟨hale, _, _, v⟩ := body_moved (by rw [hq.engine]; decide) sq world stp bc b6 cd
  have dz {a : UInt16} (n : a ∉ Push.pushed) : d a = z a := by
    rcases push with rfl | p
    · rfl
    · exact p.1 a n
  -- the cells that only his routine writes, and not at all
  have still {a : UInt16} (ha : a ∈ ([0x747, 0x77F, 0x759, 0x783, 0x70B] : List UInt16)) : e a = y a := by
    have c : ∀ a ∈ ([0x747, 0x77F, 0x759, 0x783, 0x70B] : List UInt16), a ∈ strollSpare ∧ a ≠ 0x0E ∧ a ∉ Push.pushed ∧ a ∈ strollPast.held := by decide
    obtain ⟨c1, c2, c3, c4⟩ := c a ha
    exact (keep a c1 c2).trans ((dz c3).trans (st.1 a c4))
  have run : e 0x783 = q 0x783 := by
    rw [still (by decide), show y 0x783 = moveRam q 0x783 from stp.agree (steady stp.dry sq) 0x783 (by decide)]
    exact auto_timer hq.engine dq pad
  have sd : Steer d := ⟨by rw [dz (by decide), st.1 _ (by decide), stp.same _ (by decide) (by decide)]; exact sq.size, hale.firm.edge, hale.firm.shown, hale.firm.speed, hale.firm.falls⟩
  have se : Steer e := Coast.steer ⟨fun a ha => keep a (by revert ha; revert a; decide) (by revert ha; revert a; decide), .inl (keep _ (by decide) (by decide)), fun c hc => by
    have in4 : ∀ c ∈ colliding.loose, ∃ c' ∈ strollPast.loose, c'.1 = c.1 ∧ c'.2.sub c.2 = true := by decide
    obtain ⟨c', h', e1, e2⟩ := in4 c hc
    rw [← e1]
    exact (loose c' h').imp id fun m => VS.sub_sound e2 m⟩ sd
  have e57 : e 0x57 = d 0x57 := keep _ (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, se, run.trans clock, ?_, fun o => ?_⟩
  · have k7 : e 0x747 = x 0x747 := (still (by decide)).trans (auto.same _ (by decide) (by decide))
    have k9 : e 0x77F = x 0x77F := (still (by decide)).trans (auto.same _ (by decide) (by decide))
    cases down.tick with
    | runs h1 h2 h3 => exact .runs h1 (k7.trans h2) (k9.trans h3)
    | stands h1 h2 h3 => exact .stands h1 (k7.trans h2) (k9.trans h3)
  · exact (still (by decide)).trans ((stp.same _ (by decide) (by decide)).trans (old (by decide) (by decide)))
  · exact (still (by decide)).trans ((stp.same _ (by decide) (by decide)).trans (old (by decide) (by decide)))
  · refine stroll_walks (sure := 0) hq.engine dq pad clock ⟨old (by decide) (by decide), xq, paceq, old (by decide) (by decide)⟩ ?_ h.free sq world stp bc b6 cd
      ⟨same_x fun a ha => keep a (by revert ha; revert a; decide) (by revert ha; revert a; decide), .inl e57,
        same_pace fun a ha => keep a (by revert ha; revert a; decide) (by revert ha; revert a; decide), run⟩ ?_ (fun n => absurd rfl n)
    · rw [qx _ (by decide) (by decide), qx _ (by decide) (by decide)]
      rcases down.side with ⟨_, s1, s2⟩ | ⟨_, s1, s2⟩
      · rw [s1, s2]; exact ticked_lower
      · rw [s1, s2]; exact .inl ⟨rfl, rfl⟩
    · rcases se.falls.state with k | k | k <;> rw [k] <;> decide
  · rw [e57]
    rcases v with k | k <;> rw [k]
    · exact p5
    · decide
  · have pe := same_place (e := e) (r := d) fun a ha => keep a (by revert ha; revert a; decide) (by revert ha; revert a; decide)
    have pz := same_place (e := z) (r := y) fun a ha => st.1 a (by revert ha; revert a; decide)
    have ld : (hc d).L = (hc z).L := by simp only [hc, HC.L, dz (a := 0x71A) (by decide), dz (a := 0x71C) (by decide)]
    have step : (hc d).P = (hc y).P ∨ (hc d).P = (hc y).P + 1 := by
      have o := odd o
      rw [px_P, px_P, pz.1] at o
      refine o.imp (fun o => UInt16.toNat_inj.1 o) fun o => UInt16.toNat_inj.1 ?_
      rw [o, UInt16.toNat_add]; rfl
    have q := push_c (hc y) (hc d).P p1 p2 p3 step
    rw [pe.1, pe.2.2, show (hc d).D = (hc d).P - (hc y).L by rw [HC.D, ld, pz.2.1]]
    exact q

/-! ## The frame -/

/-- What a frame of the walk does. `off`: he fell out of the screen. `wall`: something stands on his right, as at the castle's door. -/
inductive Ambled (r e : Ram) : Prop
  | paused : (∀ a ∈ strollTail.held, e a = r a) → Ambling e → Ambled r e
  | moved : MasterTick r e → Stroll true 0 (stroller 0 r) (stroller 0 e) → Ambling e → Ambled r e
  | wall : MasterTick r e → Stroll true 0 (stroller 0 r) (stroller 0 e) → e 0x0E = 5 → e 0x490 &&& 1 = 0 → Ambled r e
  | off : MasterTick r e → e 0x0E = 6 → Ambled r e

set_option maxRecDepth 20000 in
/-- Behind his movement he is in one of the two bands. -/
theorem in_band (down : FreeDown strollHead r x) (auto : Autoed x y) (h : Ambling r) (near : pace r < 3267 * 256) (dry : r 0x74E ≠ 0) :
    ∃ l ∈ strollBands, ∀ d ∈ l, d.2.mem (y d.1) = true := by
  obtain ⟨q, qx, stp, old, clock, xq, paceq, sq, hq, pad, dq, nq⟩ := start down auto h near dry
  obtain ⟨p1, p2, -, p4, -⟩ := auto_place hq pad dq nq stp
  obtain ⟨a1, a2, a3⟩ := auto_pads hq.engine dq pad
  have ag := stp.agree (steady stp.dry sq)
  have b1 : y 0x0A = 0 := (ag _ (by decide)).trans a1
  have b2 : y 0x0B = 0 := (ag _ (by decide)).trans a2
  have b3 : y 0x0C = 1 := (ag _ (by decide)).trans a3
  have b4 : odds.mem (y 0x490) = true := by
    have o : y 0x490 &&& 1 = 1 := by rw [stp.same _ (by decide) (by decide), old (by decide) (by decide)]; exact h.free
    have all : ∀ i : Fin 256, UInt8.ofNat i.val &&& 1 = 1 → odds.mem (UInt8.ofNat i.val) = true := by native_decide
    have a := all ⟨(y 0x490).toNat, (y 0x490).toNat_lt⟩
    simp only [UInt8.ofNat_toNat] at a
    exact a o
  have b5 : (VS.set [0, 1, 2]).mem (y 0x1D) = true := by rcases p4 with k | k | k <;> rw [k] <;> decide
  have pg : y 0x6D = 0x0C ∧ ((0x6B ≤ (y 0x86).toNat ∧ (y 0x86).toNat ≤ 0x6D) ∨ (0x6E ≤ (y 0x86).toNat ∧ (y 0x86).toNat ≤ 0xC7)) := by
    have e := px_P (r := y)
    have q1 := UInt16.le_iff_toNat_le.1 p1
    have q2 := UInt16.le_iff_toNat_le.1 p2
    have c1 : (0xC6B : UInt16).toNat = 0xC6B := rfl
    have c2 : (0xCC7 : UInt16).toNat = 0xCC7 := rfl
    rw [← e] at q1 q2
    unfold Push.px at q1 q2
    have k1 := (y 0x86).toNat_lt
    have k2 := (y 0x6D).toNat_lt
    refine ⟨UInt8.toNat_inj.1 ?_, ?_⟩
    · show _ = 12
      omega
    · omega
  have px (a b : Nat) (hb : b < 256) (h1 : a ≤ (y 0x86).toNat) (h2 : (y 0x86).toNat ≤ b) :
      ∀ d ∈ (0x490, odds) :: reachAt a b, d.2.mem (y d.1) = true := by
    intro d hd
    simp only [reachAt, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact b4
    · exact one_mem b1
    · exact one_mem b2
    · exact one_mem b3
    · exact b5
    · exact one_mem pg.1
    · simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
      refine ⟨(y 0x86).toNat - a, by omega, ?_⟩
      rw [Nat.add_sub_cancel' h1]; exact UInt8.ofNat_toNat
  rcases pg.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨_, List.mem_cons_self .., px 0x6B 0x6D (by decide) h1 h2⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), px 0x6E 0xC7 (by decide) h1 h2⟩

theorem stroll_kinds : last.Kinds strollWatch stStroll (0xAEF6, lastStroll) strollHead strollHeadJs strollTail strollTailJs where
  start := last_strollStart
  gate := ⟨_, last_strollGate⟩
  head := ⟨_, stroll_head⟩
  tail := ⟨_, stroll_tail_ok⟩
  within := stroll_within
  ext := Area.routine last_loader
  low := last_low

theorem stroll_needs (h : Ambling r) (near : pace r < 3267 * 256) (dry : r 0x74E ≠ 0) : Needs2 strollHead strollHeadJs r := by
  refine ⟨fun e => (by cases e), fun a s => ⟨trivial, fun b e => ?_⟩⟩
  have e : b = a := e
  subst e
  refine ⟨fun e => (by cases e), fun p s' => ⟨trivial, fun d down => ?_⟩⟩
  refine ⟨fun e => (by cases e), fun x s3 => ⟨⟨trivial, fun y _ w => in_band (.of stroll_watches (s.trans s') down s3) w h near dry⟩, fun _ _ => ?_⟩⟩
  exact Needs2.trivial (fun j hj _ => by rw [List.mem_singleton.1 hj]; trivial) _

theorem _root_.Smb.Level.Play.Ambling.same (h : Ambling r) (k : ∀ a ∈ strollHead.held, e a = r a) : Ambling e := by
  have p := same_place (e := e) (r := r) fun a ha => k a (by revert ha; revert a; decide)
  exact ⟨(k _ (by decide)).trans h.engine, Coast.steer ⟨fun a ha => k a (by revert ha; revert a; decide), .inl (k _ (by decide)),
      fun c hc => .inl (k _ (by revert hc; revert c; decide))⟩ h.steer, (k _ (by decide)).trans h.task, by rw [k _ (by decide)]; exact h.free,
    (k _ (by decide)).trans h.run, by rw [k _ (by decide)]; exact h.onward, by rw [p.1]; exact h.far, by rw [p.2.2, p.1]; exact h.spill, by rw [p.1]; exact h.world⟩

/-- What the second half says, put behind the first. -/
theorem Went.ambled (w : Went r s) (k : Knows lastStroll s) (t : Trip true true strollTail (effs2 strollTailJs) s e)
    (h : Ambling r) (near : pace r < 3267 * 256) (dry : r 0x74E ≠ 0) : e 0x759 = r 0x759 ∧ e 0x70B = r 0x70B ∧ Ambled r e := by
  obtain ⟨held, task⟩ := stroll_tail t
  have d := (w.tail held).done h near dry
  have e0 : e 0x0E = s 0x0E := held _ (by decide)
  have e4 : e 0x490 = s 0x490 := held _ (by decide)
  obtain ⟨eng, col⟩ := stroll_knows k
  refine ⟨d.time, d.joy, ?_⟩
  rcases eng with eng | eng
  · rcases col with ⟨c1, c2⟩ | ⟨c1, -⟩
    · have c1 : e 0x490 &&& 1 = 1 := by rw [e4]; exact c1
      have c2 : e 0x746 = 0 := by
        rcases task with t | t
        · exact t.trans c2
        · exact absurd (c2.symm.trans t) (by decide)
      obtain ⟨p1, p2, p3⟩ := d.place c1
      exact .moved d.tick d.stroll ⟨e0.trans eng, d.steer, c2, c1, d.run, d.onward, p1, p2, p3⟩
    · exact .wall d.tick d.stroll (e0.trans eng) (by rw [e4]; exact c1)
  · exact .off d.tick (e0.trans eng)

section
attribute [local irreducible] last

/-- **One frame of the walk to the castle, at any height.** -/
theorem stroll_any {c : Plan.Core} (he : Entry last.Between c) (coins : Known slotCells c.p.ram) (auto : c.p.ram 0x70B = 0) (h : Ambling c.p.ram)
    (near : pace c.p.ram < 3267 * 256) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry (fun r => last.Between r ∧ r 0x759 = c.p.ram 0x759 ∧ r 0x70B = 0 ∧ Ambled c.p.ram r) c' := by
  have dry := Halt.last_dry _ he.ram.mem
  have x := stroll_kinds.route he (fun d hd => ?_) (stroll_needs h near dry) fun s _ _ _ => Needs2.trivial (fun j hj _ => ?_) _
  rotate_left
  · simp only [stStroll, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | hd | rfl | rfl
    · exact one_mem h.engine
    · exact coins d hd
    · exact one_mem auto
    · exact one_mem h.task
  · simp only [strollTailJs, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> trivial
  rw [last_spec] at x
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  refine ⟨n1, { e with ram := ⟨e.ram.1, ?_⟩ }⟩
  rcases e.ram.2 with t | ⟨s1, k, t, t'⟩
  · have st := (stroll_halt t).1
    exact ⟨st _ (by decide), (st _ (by decide)).trans auto, .paused (fun a ha => st a (by revert ha; revert a; decide)) (h.same st)⟩
  · obtain ⟨a, j, b⟩ := (stroll_went t).ambled k t' h near dry
    exact ⟨a, j.trans auto, b⟩
end

#print axioms stroll_any
end Smb.Level.Surface.Home
