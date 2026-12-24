import Smb.Level.Play.ShrinkCount
import Smb.Level.Play.LockKit
import Smb.Level.Play.AcheMove

/-!
# A frame in which he is hurt and his own routine runs, with `$755` and `$785`

`$0E` = `$A`, `$747` at `$CA` to `$F0`, `$70B` = 0 or 1, in any area that fits `clock`. The pieces are those of `Shrink.lean` and `ShrinkCount.lean`, and no check is new: the push at a wall is `shoveJoint`,
which has the cut of `pushJoint` and tells that `$785` is set to 16.

`Area.aches`: a frame is paused, or it is as `Ached.runs` says. `Ached.move`: if he is hurt still behind it, it is a `HurtMove`: his routine once, or without the movement if `$70B` = 1; perhaps a push;
nothing else moves him. The timers stand still meanwhile, so `$785` does not count. `$755` is his distance from the screen's left edge, or as it was in an odd frame, where he is not drawn.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Model.Play
namespace Ache
open Smb.Level.Play.Idle Shrink

/-! ## The push, with its timer -/

def shoveJ : Joint passing := shoveJoint passing passing_limits push_ok
/-- `hitJs` with it. -/
def shoveJs : List (Station passing) :=
  [(.opt, signJ, flyM), (.opt, ceilingJ, flyM), (.opt, (mark 0xBE33).atLevel 0xF5, flyM), (.opt, blockJ, flyM), (.opt, coinJ, flyM), (.opt, powerJ, flyM), (.opt, brickJ, flyM),
    (.opt, mark 0xDCF8, feetM), (.opt, landJ, feetM), (.opt, (mark 0xDE05).atLevel 0xF5, feetM), (.opt, (mark 0xDD60).atLevel 0xF5, feetM), (.opt, shoveJ, feetM), (.opt, poleJ, gripM)]
theorem shove_cuts : cuts2 shoveJs = cuts2 hitJs := rfl

/-- What only a push changes. -/
def four : List UInt16 := [0x57, 0x6D, 0x86, 0x785]
/-- **Pushed by a pixel**, and stopped. -/
def Pushes (s x : Ram) : Prop :=
  x 0x57 = 0 ∧ x 0x785 = 0x10 ∧ (s 0x57 &&& 0x80 = 0 ∧ Push.px x = (Push.px s + 65535) % 65536 ∨ (s 0x57 - 1) &&& 0x80 ≠ 0 ∧ Push.px x = (Push.px s + 1) % 65536)
def Moves (s x : Ram) : Prop := (∀ i ∈ four, x i = s i) ∨ Pushes s x

theorem Pushes.of {s s' x x' : Ram} (h : Pushes s x) (e : ∀ i ∈ four, s' i = s i) (e' : ∀ i ∈ four, x' i = x i) : Pushes s' x' := by
  have p {a b : Ram} (k : ∀ i ∈ four, b i = a i) : Push.px b = Push.px a := by unfold Push.px; rw [k 0x6D (by decide), k 0x86 (by decide)]
  unfold Pushes at *
  rw [p e, p e', e 0x57 (by decide), e' 0x57 (by decide), e' 0x785 (by decide)]; exact h
theorem Moves.of {s s' x x' : Ram} (h : Moves s x) (e : ∀ i ∈ four, s' i = s i) (e' : ∀ i ∈ four, x' i = x i) : Moves s' x' :=
  h.imp (fun h i hi => (e' i hi).trans ((h i hi).trans (e i hi).symm)) (·.of e e')

theorem did_four {w : List (UInt16 × UInt16)} {cs : List Case} {x y : Ram} (d : Did [⟨w, cs⟩] x y) (hw : (four.all fun a => decide (a < 0x800) && !inRanges w a) = true) : ∀ i ∈ four, y i = x i := by
  obtain ⟨F, hF, _, _, _, _, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  intro i hi
  have k := List.all_eq_true.1 hw i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at k
  exact same i k.1 k.2

/-- A trip through stations that say more is one through stations that say less. -/
def Says : List (Kind × (Ram → Ram → Prop) × Follow) → List (Kind × (Ram → Ram → Prop) × Follow) → Prop
  | [], [] => True
  | s :: es, s' :: es' => (s'.1 = s.1 ∧ (∀ x y, s.2.1 x y → s'.2.1 x y) ∧ s'.2.2 = s.2.2) ∧ Says es es'
  | _, _ => False
theorem Says.trip {g e : Bool} : ∀ {es es' : List (Kind × (Ram → Ram → Prop) × Follow)} {m : Follow} {r r' : Ram}, Says es es' → Trip g e m es r r' → Trip g e m es' r r'
  | [], [], _, _, _, _, t => t
  | [], _ :: _, _, _, _, f, _ => f.elim
  | _ :: _, [], _, _, _, f, _ => f.elim
  | _ :: _, _ :: _, _, _, _, ⟨⟨h1, h2, h3⟩, f⟩, t => by
    rcases t with ⟨k, t⟩ | ⟨k, g, t⟩ | ⟨a, b, t1, t2, t⟩
    · exact .inl ⟨h1.trans k, f.trip t⟩
    · exact .inr (.inl ⟨h1.trans k, g, t⟩)
    · exact .inr (.inr ⟨a, b, t1, h2 _ _ t2, h3 ▸ f.trip t⟩)
theorem shove_hit {s x : Ram} (t : Trip false true flyM (effs2 shoveJs) s x) : Trip false true flyM (effs2 hitJs) s x := by
  refine Says.trip ?_ t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨rfl, fun _ _ h => Push.Shoved.pushed h, rfl⟩, ?_, trivial⟩ <;> exact ⟨rfl, fun _ _ h => h, rfl⟩

theorem push_read {s x : Ram} (t : Trip false true flyM (effs2 shoveJs) s x) : x 0x0E = 4 ∨ Moves s x := by
  have t : Trip false true flyM (effs2 (shoveJs.take 11) ++ effs2 (shoveJs.drop 11)) s x := t
  have fly : ∀ i ∈ four, i ∈ flyM.held := by decide
  have feet : ∀ i ∈ four, i ∈ feetM.held := by decide
  obtain ⟨m, b, h, t⟩ := Trip.split (Q := fun y => ∀ i ∈ four, y i = s i) (by decide) (fun y k i hi => k.1 i (fly i hi)) (fun j hj x y z q ef k => by
    simp only [effs2, shoveJs, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
    have done {m : Follow} (hm : ∀ i ∈ four, i ∈ m.held) (e : ∀ i ∈ four, y i = x i) (k : m.Still y z) : ∀ i ∈ four, z i = s i := fun i hi => (k.1 i (hm i hi)).trans ((e i hi).trans (q i hi))
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact done fly (fun i _ => congrFun (show y = x from ef) i) k
    · exact done fly (did_four (by exact ef) (by decide)) k
    · exact done fly (fun i _ => congrFun (show y = x from ef) i) k
    · exact done fly (did_four (by exact ef) (by decide)) k
    · exact done fly (fun i _ => congrFun (show y = x from ef) i) k
    · exact done fly (did_four (by exact ef) (by decide)) k
    · exact done fly (did_four (by exact ef) (by decide)) k
    · exact done feet (fun i _ => congrFun (show y = x from ef) i) k
    · exact done feet (did_four (by exact ef) (by decide)) k
    · exact done feet (fun i _ => congrFun (show y = x from ef) i) k
    · exact done feet (fun i _ => congrFun (show y = x from ef) i) k) t
  have tail {m : Follow} {u : Ram} (h : ∀ y, m.Still u y → Moves s y) (t : Trip false true m (effs2 (shoveJs.drop 12)) u x) : x 0x0E = 4 ∨ Moves s x := by
    rcases Trip.opt (R := (Shrink.poleJ : Joint passing).eff) (m' := gripM) t with t | ⟨a, b, _, ef, t⟩
    · exact .inr (h _ t.2)
    · have ef : Did Shrink.poleFam a b := ef
      obtain ⟨F, hF, q, hq, _, ⟨l, hl, post⟩, _⟩ := ef
      obtain rfl := List.mem_singleton.1 hF
      obtain rfl := List.mem_singleton.1 hq
      obtain rfl := List.mem_singleton.1 hl
      exact .inl ((t.2.1 0x0E (by decide)).trans (by simpa [VS.mem] using post _ (List.mem_singleton.2 rfl)))
  rcases Trip.opt (R := (shoveJ : Joint passing).eff) (m' := feetM) t with t | ⟨u, v, k, ef, t⟩
  · exact tail (fun y k => .inl (h y k)) t
  · have ef : Push.Shoved u v := ef
    refine tail (fun y k' => ?_) t
    have hu := h u k
    have hy : ∀ i ∈ four, y i = v i := fun i hi => k'.1 i (feet i hi)
    rcases ef.2 with e | e
    · exact .inl fun i hi => (hy i hi).trans ((congrFun e i).trans (hu i hi))
    · have e : Pushes u v := e
      exact .inr (e.of (fun i hi => (hu i hi).symm) hy)

/-! ## His routine -/

theorem runs_piece {c : Plan.Core} (h : Shrink.Mid 0xB0E9 0xF7 (hurtC [0, 1] ++ homeC) c) (hB : c.p.ram 0x70B = 0 ∨ c.p.ram 0x70B = 1) (fl : Falls c.p.ram) :
    Thru passing.spec [] c fun c' => Shrink.Mid 0xB15A 0xF7 (hurtC [0, 1] ++ homeC) c' ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧ (c'.p.ram 0x1D = 0 ∨ c'.p.ram 0x1D = 1 ∨ c'.p.ram 0x1D = 2) ∧
      ∃ p d, (∀ i ∈ still, p i = c.p.ram i) ∧ Runs p d ∧ ∀ i ∈ still, c'.p.ram i = d i := by
  have k : ∀ d ∈ hurtC [0, 1] ++ homeC, d.2.mem (c.p.ram d.1) = true := fun d hd => h.cells d (List.mem_append_left _ hd)
  have wide {u : UInt8} (hu : u = 0 ∨ u = 1) {c' : Plan.Core} (m : Shrink.Mid 0xB15A 0xF7 (hurtC [u] ++ homeC) c') : Shrink.Mid 0xB15A 0xF7 (hurtC [0, 1] ++ homeC) c' := m.with fun d hd => by
    have k : ∀ d ∈ hurtC [u] ++ homeC, d.2.mem (c'.p.ram d.1) = true := fun d hd => m.cells d (List.mem_append_left _ hd)
    simp only [hurtC, homeC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact k _ (by simp [hurtC])
    · exact k _ (by simp [hurtC])
    · have e : c'.p.ram 0x70B = u := by simpa [VS.mem] using k (0x70B, .set [u]) (by simp [hurtC])
      rcases hu with rfl | rfl <;> simp [VS.mem, e]
    · exact k _ (by simp [homeC])
    · exact k _ (by simp [homeC])
  have eA : c.p.ram 0x0E = 0xA := by simpa [VS.mem] using k (0x0E, .set [0xA]) (by simp [hurtC])
  rcases hB with z | z
  · have h' : Shrink.Mid 0xB0E9 0xF7 (hurtC [0] ++ homeC) c := h.with fun d hd => by
      simp only [hurtC, homeC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact k _ (by simp [hurtC])
      · exact k _ (by simp [hurtC])
      · simp [VS.mem, z]
      · exact k _ (by simp [homeC])
      · exact k _ (by simp [homeC])
    refine (leg (m := stillM) (js := [(.must, stepJ, stillM)]) step_leg (by decide) (by decide) (fun j hj r => by rw [List.mem_singleton.1 hj]; trivial) h').mono fun c' ⟨a, b, t⟩ => ?_
    obtain ⟨p, s, k1, st, t⟩ := Trip.must t
    have st : Stepped p s := st
    have pe : ∀ i ∈ still, p i = c.p.ram i := k1.1
    have fp : Falls p := fl.congr fun i hi => pe i (by revert i; decide)
    refine ⟨wide (.inl rfl) a, b, ?_, p, s, pe, .inl ⟨(pe 0x70B (by decide)).trans z, st⟩, t.2.1⟩
    have ag := st.agree ⟨fp.state, Fall.walks st.dry fp ((pe 0x70B (by decide)).trans z)⟩
    rw [t.2.1 0x1D (by decide), ag 0x1D (by decide), moveRam_eq]
    exact (move_falls' st.dry fp (by rw [pe 0x0E (by decide), eA]; decide)).state
  · have h' : Shrink.Mid 0xB0E9 0xF7 (hurtC [1] ++ groundC ++ homeC) c := h.with fun d hd => by
      simp only [hurtC, groundC, homeC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact k _ (by simp [hurtC])
      · exact k _ (by simp [hurtC])
      · simp [VS.mem, z]
      · simpa [VS.mem] using fl.state
      · exact k _ (by simp [homeC])
      · exact k _ (by simp [homeC])
    refine (leg (m := stillM) (js := [(.must, sizeJ, stillM)]) move_ok (by decide) (by decide) (fun j hj r => by rw [List.mem_singleton.1 hj]; trivial) h').mono fun c' ⟨a, b, t⟩ => ?_
    obtain ⟨p, s, k1, st, t⟩ := Trip.must t
    have st : Sizing p s := st
    have pe : ∀ i ∈ still, p i = c.p.ram i := k1.1
    have ps : p 0x1D = 0 ∨ p 0x1D = 1 ∨ p 0x1D = 2 := by rw [pe 0x1D (by decide)]; exact fl.state
    refine ⟨wide (.inr rfl) a, b, ?_, p, s, pe, .inr st, t.2.1⟩
    rw [t.2.1 0x1D (by decide), st.agree ps 0x1D (by decide)]
    exact size_state st.dry ps

/-! ## Behind his routine -/

/-- `After`, and what a push does. -/
def Left (s r' : Ram) : Prop := After s r' ∧ (r' 0x0E = 0xA → Moves s r')

theorem signs (v : UInt8) : v = 0 ∨ 1 ≤ v ∧ v < 0x80 ∨ 0x80 ≤ v := by bv_decide

theorem behind_shove {c : Plan.Core} (h : Shrink.Mid 0xB15A 0xF7 (hurtC [0, 1] ++ homeC) c)
    (st : c.p.ram 0x1D = 0 ∨ c.p.ram 0x1D = 1 ∨ c.p.ram 0x1D = 2) (h0 : c.p.ram 0x746 = 0) (h1 : hundreds.2.mem (c.p.ram 0x7F8) = true) :
    Thru passing.spec [] c (passing.Ran Left c.p.ram) := by
  have k : ∀ d ∈ hurtC [0, 1] ++ homeC, d.2.mem (c.p.ram d.1) = true := fun d hd => h.cells d (List.mem_append_left _ hd)
  have eA : c.p.ram 0x0E = 0xA := by simpa [VS.mem] using k (0x0E, .set [0xA]) (by simp [hurtC])
  have eB : c.p.ram 0x70B = 0 ∨ c.p.ram 0x70B = 1 := by simpa [VS.mem] using k (0x70B, .set [0, 1]) (by simp [hurtC])
  have h' : Shrink.Mid 0xB15A 0xF7 (hurtC [0, 1] ++ groundC ++ homeC) c := h.with fun d hd => by
    simp only [List.mem_append] at hd
    rcases hd with (hd | hd) | hd
    · exact k d (List.mem_append_left _ hd)
    · rw [List.mem_singleton.1 hd]; simpa [VS.mem] using st
    · exact k d (List.mem_append_right _ hd)
  refine (legH (m := flyM) (js := shoveJs) (shove_cuts ▸ hit_ok) (by decide) (by decide) (fun j hj r => by
    simp only [shoveJs, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨trivial, fun r' _ _ => ?_⟩
      have three := signs (r' 0x9F)
      rcases three with e | e | e
      · exact ⟨zeroC, by simp, fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, e]⟩
      · exact ⟨downC, by simp, fun d hd => by rw [List.mem_singleton.1 hd]; exact mem_bytes.2 (by simp [e])⟩
      · exact ⟨upC, by simp, fun d hd => by rw [List.mem_singleton.1 hd]; exact mem_bytes.2 (by simp [e])⟩
    · trivial
    · trivial
    · trivial
    · exact coin_need r
    all_goals trivial) h').bind fun c1 ⟨m1, s1, t1⟩ => ?_
  have hit := hit_read eA (shove_hit t1)
  have mv := push_read t1
  refine (leg (m := feetM) (js := deepJs) deep_ok (by decide) (by decide) (fun j hj r => by
    simp only [deepJs, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> trivial) m1).bind fun c2 ⟨m2, s2, t2⟩ => ?_
  have low := low_read t2
  have g : ∀ i ∈ fixG, c2.p.ram i = c.p.ram i := fun i hi => (low.same i ((by decide : ∀ i ∈ fixG, i ∈ lowC) i hi)).trans
    (hit.elim (fun q => q.fix i ((by decide : ∀ i ∈ fixG, i ∈ fixP) i hi)) fun q => q.fix i hi)
  have rng := within_iff.1 (mem_bytes.1 (k (0x747, bytes (within 0xC9 0xEF)) (by simp [hurtC])))
  have x0E : c1.p.ram 0x0E ∈ ([3, 4, 0xA] : List UInt8) := by
    rcases hit with q | q
    · rcases q.goes with e | ⟨e, _⟩ <;> simp [e]
    · simp [q.goes]
  have sl : Sleeps c2.p.ram := by
    refine ⟨?_, ?_, ?_, ?_, by rw [g 0x746 (by decide)]; exact h0, by rw [g 0x7F8 (by decide)]; exact h1⟩
    · rcases low.task with e | ⟨e, _⟩
      · rw [e]; exact (by decide : ∀ v ∈ ([3, 4, 0xA] : List UInt8), v ∈ ([3, 4, 6, 9, 0xA, 0xC] : List UInt8)) _ x0E
      · rw [e]; decide
    · rw [g 0x70B (by decide)]; exact eB
    · rw [g 0x747 (by decide)]; exact UInt8.le_iff_toNat_le.2 (Nat.le_trans (by decide) rng.1)
    · rw [g 0x747 (by decide)]; exact UInt8.le_iff_toNat_le.2 (Nat.le_trans rng.2 (by decide))
  refine (Shrink.ends m2 sl).mono fun c3 R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => ((R.same i hi).trans (s2 i hi)).trans (s1 i hi), after_of hit low R.rel, fun e => ?_⟩
  refine (mv.resolve_left fun four => ?_).of (fun _ _ => rfl) fun i hi => (R.rel.same i ((by decide : ∀ i ∈ four, i ∈ endL) i hi)).trans (low.same i ((by decide : ∀ i ∈ four, i ∈ lowC) i hi))
  rcases R.rel.task with t | ⟨_, t⟩
  · rcases low.task with u | ⟨u, _⟩
    · rw [t, u, four] at e; exact absurd e (by decide)
    · rw [t, u] at e; exact absurd e (by decide)
  · rw [t] at e; exact absurd e (by decide)

/-! ## The frame -/

/-- He is hurt, and his own routine runs. -/
structure Aches (r : Ram) : Prop where
  task : r 0x0E = 0xA
  size : r 0x70B = 0 ∨ r 0x70B = 1
  count : within 0xCA 0xF0 (r 0x747) = true
  falls : Falls r

inductive Ached (r r' : Ram) : Prop
  | paused (same : Paused r r')
  | runs (p d s : Ram) (count : Front r p) (move : Runs p d) (same : ∀ i ∈ still, s i = d i) (left : Left s r')

theorem ache_body {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (mem : passing.Mem c.p.ram) (z : Aches c.p.ram) (h0 : c.p.ram 0x746 = 0) (h1 : hundreds.2.mem (c.p.ram 0x7F8) = true) :
    Thru passing.spec [] c (passing.Ran Ached c.p.ram) := by
  refine (front front_ok (by decide) (by decide) h hf h2 mem (fun d hd => by
    simp only [shrinkC, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · simp [Idle.early, VS.mem, h0]
    · simp [VS.mem, z.task]
    · exact mem_bytes.2 z.count
    · simpa [VS.mem] using z.size)).bind fun c1 R => ?_
  rcases R with R | ⟨m1, s1, p, f, k⟩
  · exact Thru.here R.here.bad (R.mem.quiet passing_limits) ⟨R.here, R.flags, R.mem, R.two, R.same, .paused R.rel⟩
  have f := f.of (q := c1.p.ram) k.1
  have e (i : UInt16) (hi : i ∈ still) (a : i ≠ 0x747) (b : i ≠ 0x09) := f.same i hi a b
  refine (runs_piece m1 (by rw [e 0x70B (by decide) (by decide) (by decide)]; exact z.size)
    (z.falls.congr fun i hi => e i (by revert i; decide) (by revert i; decide) (by revert i; decide))).bind fun c2 ⟨m2, s2, st, q, d, hq, mv, sd⟩ => ?_
  have f := f.of hq
  have o (i : UInt16) (hi : i ∈ ([0x746, 0x7F8] : List UInt16)) : c2.p.ram i = c.p.ram i := by
    have a : i ∈ still := by revert i; decide
    have b : i < 0x800 := by revert i; decide
    have n : inRanges moveRanges i = false := by revert i; decide
    rw [sd i a, mv.elim (fun m => m.2.same i b n) fun m => m.same i b n]
    exact f.same i a (by revert i; decide) (by revert i; decide)
  exact (behind_shove m2 st (by rw [o _ (by simp)]; exact h0) (by rw [o _ (by simp)]; exact h1)).mono fun c3 R =>
    ⟨R.here, R.flags, R.mem, R.two, fun i hi => ((R.same i hi).trans (s2 i hi)).trans (s1 i hi), .runs q d _ f mv sd R.rel⟩

/-! ## Read off -/

/-- Pushed or not, he is where the collision left him. -/
theorem shoved_of {d s r' : Ram} (e : ∀ i ∈ still, s i = d i) (h : Left s r') (eA : r' 0x0E = 0xA) : ∃ z, (z = d ∨ Push.Shoved d z) ∧ Drift z r' ∧ r' 0x785 = z 0x785 := by
  obtain ⟨a, mv⟩ := h
  have b : Shrink.Body s r' := a.goes.resolve_right fun k => by rcases k with k | k | k <;> rw [k] at eA <;> exact absurd eA (by decide)
  have mv := (mv eA).of (s' := d) (fun i hi => (e i (by revert i; decide)).symm) fun _ _ => rfl
  let z : Ram := fun i => if i ∈ four then r' i else d i
  have z1 {i : UInt16} (h : i ∈ four) : z i = r' i := ite_eq_left h
  have z2 {i : UInt16} (h : i ∉ four) : z i = d i := ite_eq_right h
  refine ⟨z, ?_, ⟨fun i hi => ?_, .inl (z1 (by decide)).symm, fun c hc => ?_⟩, (z1 (by decide)).symm⟩
  · rcases mv with m | m
    · refine .inl (funext fun i => ?_)
      by_cases h : i ∈ four
      · rw [z1 h, m i h]
      · exact z2 h
    · refine .inr ⟨fun i hi => z2 fun h => hi ((by decide : ∀ i ∈ four, i ∈ Push.pushed) i h), .inr ?_⟩
      exact m.of (fun _ _ => rfl) fun i hi => z1 hi
  · by_cases h : i ∈ four
    · exact (z1 h).symm
    · rw [z2 h, ← e i (by revert i; decide)]
      by_cases o : i ∈ ([0x33, 0x400, 0x705, 0x70F, 0x713] : List UInt16)
      · exact b.own i o
      · exact a.kept i (by revert i; decide)
  · have air : ∀ c ∈ airs, z c.1 = s c.1 := fun c hc => (z2 (by revert c; decide)).trans (e _ (by revert c; decide)).symm
    rw [air c hc]
    simp only [airs, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases b.air with u | u
    · rcases hc with rfl | rfl | rfl
      · refine u.v.imp id fun v => ?_
        rcases v.2 with v | v | v <;> simp [VS.mem, v]
      · exact .inl u.f
      · refine u.st.imp id fun v => ?_
        rcases v with v | v <;> simp [VS.mem, v]
    · rcases hc with rfl | rfl | rfl
      · exact .inr (by simp [VS.mem, u.v])
      · exact .inr (by simp [VS.mem, u.f])
      · exact .inr (by simp [VS.mem, u.st])

theorem Ached.move {r r' : Ram} (h : Ached r r') (eA : r' 0x0E = 0xA) : Paused r r' ∨ HurtMove r r' := by
  cases h with
  | paused same => exact .inl same
  | runs p d s f mv sd l =>
    have pr (i : UInt16) (hi : i ∈ still) (a : i ≠ 0x747) (b : i ≠ 0x09) : p i = r i := f.same i hi a b
    have o {i : UInt16} (a : i ∈ still) (b : i < 0x800) (n : inRanges moveRanges i = false) : s i = p i := (sd i a).trans (mv.elim (fun m => m.2.same i b n) fun m => m.same i b n)
    have nine : r' 9 = r 9 + 1 := ((l.1.kept 9 (by decide)).trans (o (by decide) (by decide) (by decide))).trans f.turn
    obtain ⟨z, h1, h2, h3⟩ := shoved_of sd l eA
    have seven : (r' 0x747).toNat + 1 = (r 0x747).toNat := by
      rw [l.1.kept 0x747 (by decide), o (by decide) (by decide) (by decide)]; exact f.nat
    refine .inr ⟨nine, seven, ⟨p, d, z, .of_same fun i hi => pr i (by revert i; decide) (by revert i; decide) (by revert i; decide),
      fun i hi => pr i (by revert i; decide) (by revert i; decide) (by revert i; decide), mv, h1, h2, h3⟩, ?_, ?_⟩
    · refine l.1.sees.imp id fun ⟨a, b⟩ => ⟨?_, by rw [l.1.kept 9 (by decide)]; exact a⟩
      rw [b, o (by decide) (by decide) (by decide)]
      exact pr _ (by decide) (by decide) (by decide)
    · have b : Shrink.Body s r' := l.1.goes.resolve_right fun k => by rcases k with k | k | k <;> rw [k] at eA <;> exact absurd eA (by decide)
      refine b.lock.imp (fun e => (e.trans (o (by decide) (by decide) (by decide))).trans (pr _ (by decide) (by decide) (by decide))) fun e => ⟨e.1, ?_⟩
      rw [l.1.kept 0xB5 (by decide)]; exact e.2

end Ache
open Ache Shrink Idle

/-- **One frame while he is hurt and his routine runs**, whether his size changes or not, in any area that fits `clock`. -/
theorem Area.aches {A : Area} (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timed c.p.ram) (h0 : c.p.ram 0x746 = 0) (h100 : 100 ≤ count c.p.ram)
    (z : Aches c.p.ram) : Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry (fun r => passing.Between r ∧ Ached c.p.ram r) c' :=
  have e := Area.ending_entry hA he t
  passing_tick e fun _ h hf er => ache_body h hf (er ▸ e.ram.two) (er ▸ e.ram.mem) (er ▸ z) (er ▸ h0) (er ▸ hundred t.digits h100)

#print axioms Area.aches
#print axioms Ache.Ached.move
end Smb.Level.Play
