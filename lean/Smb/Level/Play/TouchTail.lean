import Smb.Level.Play.TouchSide
import Smb.Level.Play.ShrinkRead
import Smb.Level.Play.ShrinkHit

/-!
# What the collision does to a hurt Mario's height from his feet on

On any map, for `$0E` = `$A` and either `$70B`. `feet_run`, from `$DCF6`: his height, `$9F`, `$433` and `$1D` stay, or he lands (`Rested`), or he takes the pole. `side_run`, from `$DD5E`: they stay, or he takes the pole.
-/
namespace Smb.Level.Play.Shrink
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play.Idle

/-- His height and speed. -/
def pose : List UInt16 := [0xCE, 0x9F, 0x433, 0x1D]
def Poised (s x : Ram) : Prop := ∀ i ∈ pose, x i = s i
/-- He lands from `s`. -/
structure Rested (s x : Ram) : Prop where
  height : x 0xCE = s 0xCE &&& 0xF0
  speed : x 0x9F = 0
  frac : x 0x433 = 0
  stands : x 0x1D = 0

private theorem row_twice (u : UInt8) : u &&& 0xF0 &&& 0xF0 = u &&& 0xF0 := by bv_decide

theorem rested_land {s x y : Ram} (h : Poised s x ∨ Rested s x) (d : Did landFam x y) : Rested s y := by
  obtain ⟨F, hF, q, hq, pre, ⟨l, hl, post⟩, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hq
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hl
  have pC : x 0xCE = n.toUInt8 := by simpa [VS.mem] using pre (0xCE, .set [n.toUInt8]) (by simp)
  have qC : y 0xCE = n.toUInt8 &&& 0xF0 := by simpa [VS.mem] using post (0xCE, .set [n.toUInt8 &&& 0xF0]) (by simp)
  refine ⟨?_, by simpa [VS.mem] using post (0x9F, .set [0]) (by simp), by simpa [VS.mem] using post (0x433, .set [0]) (by simp), by simpa [VS.mem] using post (0x1D, .set [0]) (by simp)⟩
  rw [qC, ← pC]
  rcases h with h | h
  · rw [h 0xCE (by decide)]
  · rw [h.height, row_twice]

theorem pose_of {s x y : Ram} (e : ∀ i ∈ pose, y i = x i) (h : Poised s x ∨ Rested s x) : Poised s y ∨ Rested s y :=
  h.imp (fun h i hi => (e i hi).trans (h i hi)) fun h =>
    ⟨(e _ (by decide)).trans h.height, (e _ (by decide)).trans h.speed, (e _ (by decide)).trans h.frac, (e _ (by decide)).trans h.stands⟩

theorem pose_pushed {x y : Ram} (d : Push.Pushed x y) : ∀ i ∈ pose, y i = x i := fun i hi => d.1 i (by revert i; decide)
theorem pose_feet {x y : Ram} (k : feetM.Still x y) : ∀ i ∈ pose, y i = x i := fun i hi => k.1 i (by revert i; decide)
theorem pole_task {x y : Ram} (d : Did poleFam x y) : y 0x0E = 4 := by
  obtain ⟨F, hF, q, hq, pre, ⟨l, hl, post⟩, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  obtain rfl := List.mem_singleton.1 hq
  obtain rfl := List.mem_singleton.1 hl
  simpa [VS.mem] using post _ (List.mem_singleton.2 rfl)

/-- His sides and the pole. -/
theorem side_read {m : Follow} {Q : Ram → Prop} {s x : Ram} (h : ∀ y, m.Still s y → Q y) (q : ∀ {u v : Ram}, (∀ i ∈ pose, v i = u i) → Q u → Q v)
    (t : Trip false true m (effs2 (hitJs.drop 11)) s x) : Q x ∨ x 0x0E = 4 := by
  have pole {m : Follow} {u : Ram} (h : ∀ y, m.Still u y → Q y) (t : Trip false true m (effs2 (hitJs.drop 12)) u x) : Q x ∨ x 0x0E = 4 := by
    rcases Trip.opt (R := (poleJ : Joint passing).eff) (m' := gripM) t with t | ⟨a, b, _, ef, t⟩
    · exact .inl (h _ t.2)
    · exact .inr ((t.2.1 _ (by decide)).trans (pole_task ef))
  rcases Trip.opt (R := (pushJ : Joint passing).eff) (m' := feetM) t with t | ⟨u, v, k, ef, t⟩
  · exact pole h t
  · exact pole (fun y k' => q (pose_feet k') (q (pose_pushed ef) (h u k))) t

theorem feet_read {s x : Ram} (t : Trip false true feetM (effs2 (hitJs.drop 8)) s x) : Poised s x ∨ Rested s x ∨ x 0x0E = 4 := by
  have t : Trip false true feetM (effs2 ((hitJs.drop 8).take 3) ++ effs2 (hitJs.drop 11)) s x := t
  obtain ⟨m2, b, h2, t⟩ := Trip.split (Q := fun y => Poised s y ∨ Rested s y) (by decide) (fun y k => .inl (pose_feet k)) (fun j hj x y z q ef k => by
    simp only [effs2, hitJs, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact pose_of (pose_feet k) (.inr (rested_land q ef))
    · exact pose_of (pose_feet k) ((show y = x from ef) ▸ q)
    · exact pose_of (pose_feet k) ((show y = x from ef) ▸ q)) t
  exact (side_read h2 (fun e h => pose_of e h) t).elim (·.imp id .inl) fun e => .inr (.inr e)

/-- What the rest of the frame asks for, behind the collision. -/
structure Touches (P : Ram → Ram → Prop) (c d : Plan.Core) : Prop where
  mid : Mid 0xB15D 0xF7 (doneC [0, 1]) d
  saved : ∀ a ∈ saved, d.p.ram a = c.p.ram a
  clock : ∀ a ∈ ([0x746, 0x7F8] : List UInt16), d.p.ram a = c.p.ram a
  does : P c.p.ram d.p.ram

private theorem tail_free {n : Nat} (hn : 8 ≤ n) : ∀ j ∈ hitJs.drop n, ∀ r, j.2.1.need r := fun j hj r => by
  have hj : j ∈ hitJs.drop 8 := by
    have : hitJs.drop n = (hitJs.drop 8).drop (n - 8) := by rw [List.drop_drop]; congr 1; omega
    rw [this] at hj; exact List.mem_of_mem_drop hj
  simp only [hitJs, List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl <;> trivial

/-- The stages of the timer are not touched. -/
theorem tail_clock : ∀ {m : Follow} {n : Nat} {s x : Ram}, 8 ≤ n → m = feetM → Trip false true m (effs2 (hitJs.drop n)) s x → ∀ i ∈ ([0x746, 0x7F8] : List UInt16), x i = s i := by
  intro m n s x hn hm t
  subst hm
  refine Trip.run (Q := fun y => ∀ i ∈ ([0x746, 0x7F8] : List UInt16), y i = s i) (fun y k i hi => k.1 i (by revert i; decide)) (fun j hj x y z q ef k i hi => ?_) t
  have hj : j ∈ effs2 (hitJs.drop 8) := by
    have : hitJs.drop n = (hitJs.drop 8).drop (n - 8) := by rw [List.drop_drop]; congr 1; omega
    rw [this] at hj
    simp only [effs2, List.map_drop] at hj ⊢; exact List.mem_of_mem_drop hj
  have lt : i < 0x800 := by revert i; decide
  simp only [effs2, hitJs, List.drop_succ_cons, List.drop_zero, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨F, hF, _, _, _, _, same⟩ : Did landFam x y := ef
    obtain rfl := List.mem_singleton.1 hF
    exact ((k.1 i (by revert i; decide)).trans (same i lt (by revert i; decide))).trans (q i hi)
  · exact ((k.1 i (by revert i; decide)).trans (congrFun (show y = x from ef) i)).trans (q i hi)
  · exact ((k.1 i (by revert i; decide)).trans (congrFun (show y = x from ef) i)).trans (q i hi)
  · exact ((k.1 i (by revert i; decide)).trans ((show Push.Pushed x y from ef).1 i (by revert i; decide))).trans (q i hi)
  · obtain ⟨F, hF, _, _, _, _, same⟩ : Did poleFam x y := ef
    obtain rfl := List.mem_singleton.1 hF
    exact ((k.1 i (by revert i; decide)).trans (same i lt (by revert i; decide))).trans (q i hi)

theorem feet_run {c : Plan.Core} (h : Mid 0xDCF6 0xF5 touchC c) : Thru passing.spec [] c (Touches (fun s x => Poised s x ∨ Rested s x ∨ x 0x0E = 4) c) :=
  (legH (m := feetM) (js := hitJs.drop 8) touch_feet (by decide) (by decide) (tail_free (by decide)) h).mono fun _ ⟨a, b, t⟩ => ⟨a, b, tail_clock (Nat.le_refl _) rfl t, feet_read t⟩

theorem side_run {c : Plan.Core} (h : Mid 0xDD5E 0xF5 touchC c) : Thru passing.spec [] c (Touches (fun s x => Poised s x ∨ x 0x0E = 4) c) :=
  (legH (m := feetM) (js := hitJs.drop 11) touch_side (by decide) (by decide) (tail_free (by decide)) h).mono fun _ ⟨a, b, t⟩ =>
    ⟨a, b, tail_clock (by decide) rfl t, side_read (Q := Poised c.p.ram) (fun y k => pose_feet k) (fun e h i hi => (e i hi).trans (h i hi)) t⟩

/-- **From the collision**, with nothing known of the map. -/
theorem any_run {c : Plan.Core} (h : Mid 0xB15A 0xF7 (hurtC [0, 1] ++ homeC) c) (st : c.p.ram 0x1D = 0 ∨ c.p.ram 0x1D = 1 ∨ c.p.ram 0x1D = 2) :
    Thru passing.spec [] c (Touches (fun _ _ => True) c) := by
  have k : ∀ d ∈ hurtC [0, 1] ++ homeC, d.2.mem (c.p.ram d.1) = true := fun d hd => h.cells d (List.mem_append_left _ hd)
  have eA : c.p.ram 0x0E = 0xA := by simpa [VS.mem] using k (0x0E, .set [0xA]) (by simp [hurtC])
  have h' : Mid 0xB15A 0xF7 (hurtC [0, 1] ++ groundC ++ homeC) c := h.with fun d hd => by
    simp only [List.mem_append] at hd
    rcases hd with (hd | hd) | hd
    · exact k d (List.mem_append_left _ hd)
    · rw [List.mem_singleton.1 hd]; simpa [VS.mem] using st
    · exact k d (List.mem_append_right _ hd)
  refine (legH (m := flyM) (js := hitJs) hit_ok (by decide) (by decide) (fun j hj r => by
    simp only [hitJs, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨trivial, fun r' _ _ => ?_⟩
      have three : r' 0x9F = 0 ∨ 1 ≤ r' 0x9F ∧ r' 0x9F < 0x80 ∨ 0x80 ≤ r' 0x9F := by generalize r' 0x9F = v; bv_decide
      rcases three with e | e | e
      · exact ⟨zeroC, by simp, fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, e]⟩
      · exact ⟨downC, by simp, fun d hd => by rw [List.mem_singleton.1 hd]; exact mem_bytes.2 (by simp [e])⟩
      · exact ⟨upC, by simp, fun d hd => by rw [List.mem_singleton.1 hd]; exact mem_bytes.2 (by simp [e])⟩
    · trivial
    · trivial
    · trivial
    · exact coin_need r
    all_goals trivial) h').mono fun c1 ⟨m1, s1, t1⟩ => ⟨m1, s1, fun i hi => ?_, trivial⟩
  exact (hit_read eA t1).elim (fun q => q.fix i (by revert i; decide)) fun q => q.fix i (by revert i; decide)

/-- Pieces one behind the other. -/
theorem Touches.behind {P Q : Ram → Ram → Prop} {c c1 d : Plan.Core} (h : Touches Q c1 d) (sv : ∀ a ∈ Play.saved, c1.p.ram a = c.p.ram a) (ck : ∀ a ∈ ([0x746, 0x7F8] : List UInt16), c1.p.ram a = c.p.ram a)
    (p : Q c1.p.ram d.p.ram → P c.p.ram d.p.ram) : Touches P c d :=
  ⟨h.mid, fun a ha => (h.saved a ha).trans (sv a ha), fun a ha => (h.clock a ha).trans (ck a ha), p h.does⟩

#print axioms any_run
#print axioms feet_run
#print axioms side_run
end Smb.Level.Play.Shrink
