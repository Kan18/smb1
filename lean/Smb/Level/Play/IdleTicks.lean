import Smb.Level.Play.IdleGrow
import Smb.Level.Play.IdleHurt
import Smb.Level.Play.IdleStay
import Smb.Level.Play.IdleDying
import Smb.Level.Play.IdleSmall

/-!
# What one frame does to an interrupted Mario

For any area that fits `clock`, and any place and size. `$0E` is his task, `$747` the count of the interruption; `$746` is 0 and the game timer is not run out.

* `Area.wakes`: a frame that ends with `$0E` = 8 ends with `$747` = 0, from 8 with `$747` = 0 and from 9 to `$C` with any `$747`.
* `Area.grown`: from 9 or `$C` he gets to 8 or stays interrupted (9 to `$C`); so he does not take hold of the pole.
* `Area.stays`: from 9 or `$C` with `$747` at `$C9` or more `$0E` stays and `$747` goes down by 1 at most.
* `Area.dying`: from `$B`, he goes on dying or is down (6).
* `Area.small_hit`: small Mario in normal control is not stopped and stays small, or he grows or dies, and then `$747` is `$FF`. He is never hurt (`$A`).

Nothing of the kind is true from `$A`: with `$747` between `$C9` and `$EF` a hurt Mario is moved like any other (`PlayerInjuryBlink`), and may take hold of the pole.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum
namespace Idle

/-- `$0E` and `$747` stay. -/
def Calm (a b : Ram) : Prop := b 0x0E = a 0x0E ∧ b 0x747 = a 0x747

theorem time_eff {m : Follow} : ∀ j ∈ timeJs m, (∀ a b, j.1.eff a b → Calm a b) ∧ j.2 = m := by
  have same {a b : Ram} (h : b = a) : Calm a b := h ▸ ⟨rfl, rfl⟩
  intro j hj
  simp only [timeJs, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun _ _ e => same e, rfl⟩
  · exact ⟨fun _ _ e => same e, rfl⟩
  · refine ⟨fun a b e => ?_, rfl⟩
    have e : TimeUp a b := e
    exact ⟨e.2 _ (by decide) (by decide), e.2 _ (by decide) (by decide)⟩
  · refine ⟨?_, rfl⟩
    rintro a b ⟨m, e, k⟩
    exact ⟨(k.same _ (by decide) (by decide)).trans (e.2.2 _ (by decide) (by decide)), (k.same _ (by decide) (by decide)).trans (e.2.2 _ (by decide) (by decide))⟩
  · exact ⟨fun _ _ e => same e, rfl⟩

theorem long_in {m : Follow} : ∀ j ∈ longJs m, j ∈ timeJs m := by
  intro j hj
  simp only [longJs, timeJs, List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
  rcases hj with h | h | h <;> simp [h]
theorem long_eff {m : Follow} : ∀ j ∈ longJs m, (∀ a b, j.1.eff a b → Calm a b) ∧ j.2 = m := fun j hj => time_eff j (long_in j hj)

/-- Where the time is not up, `$756` stays too. -/
def Same (a b : Ram) : Prop := b 0x0E = a 0x0E ∧ b 0x747 = a 0x747 ∧ b 0x756 = a 0x756
theorem long_same {m : Follow} : ∀ j ∈ longJs m, (∀ a b, j.1.eff a b → Same a b) ∧ j.2 = m := by
  have same {a b : Ram} (h : b = a) : Same a b := h ▸ ⟨rfl, rfl, rfl⟩
  intro j hj
  simp only [longJs, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact ⟨fun _ _ e => same e, rfl⟩
  · refine ⟨?_, rfl⟩
    rintro a b ⟨m, e, k⟩
    exact ⟨(k.same _ (by decide) (by decide)).trans (e.2.2 _ (by decide) (by decide)), (k.same _ (by decide) (by decide)).trans (e.2.2 _ (by decide) (by decide)),
      (k.same _ (by decide) (by decide)).trans (e.2.2 _ (by decide) (by decide))⟩
  · exact ⟨fun _ _ e => same e, rfl⟩

theorem strike_eff {m : Follow} : ∀ j ∈ strikeJs m, (∀ a b, j.1.eff a b → Calm a b ∨ Struck hits a b) ∧ j.2 = m := by
  intro j hj
  have time (h : j ∈ timeJs m) : (∀ a b, j.1.eff a b → Calm a b ∨ Struck hits a b) ∧ j.2 = m := ⟨fun a b e => .inl ((time_eff j h).1 a b e), (time_eff j h).2⟩
  simp only [strikeJs, List.mem_cons, List.mem_append] at hj
  rcases hj with rfl | hj | rfl | hj
  · exact ⟨fun _ _ e => .inr e, rfl⟩
  · exact time (List.mem_of_mem_take hj)
  · exact ⟨fun _ _ e => .inr e, rfl⟩
  · exact time (List.mem_of_mem_drop hj)

theorem time_free {m : Follow} : ∀ j ∈ timeJs m, ∀ r, j.1.need r := by
  intro j hj r
  simp only [timeJs, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl <;> trivial
theorem strike_free {m : Follow} : ∀ j ∈ strikeJs m, ∀ r, j.1.need r := by
  intro j hj r
  simp only [strikeJs, List.mem_cons, List.mem_append] at hj
  rcases hj with rfl | hj | rfl | hj
  · trivial
  · exact time_free j (List.mem_of_mem_take hj) r
  · trivial
  · exact time_free j (List.mem_of_mem_drop hj) r

/-- Through cuts that all have the mode `m`. -/
theorem trail_all {m m' : Follow} {js : List (Joint passing × Follow)} (Q : Ram → Prop) {R : Ram → Ram → Prop} (hj : ∀ j ∈ js, (∀ a b, j.1.eff a b → R a b) ∧ j.2 = m)
    (h' : ∀ x y, m'.Still x y → Q x → Q y) (h : ∀ x y, m.Still x y → Q x → Q y) (hR : ∀ x y, R x y → Q x → Q y) {r r' : Ram} (t : Trail m' (effsOf js) r r') (q : Q r) : Q r' := by
  refine Trail.inv (Q := Q) (fun n hn => ?_) (fun e he x y k => ?_) t q
  · rcases List.mem_cons.1 hn with rfl | hn
    · exact h'
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hn
      obtain ⟨j, h1, rfl⟩ := List.mem_map.1 he
      show ∀ x y, j.2.Still x y → _
      rw [(hj j h1).2]; exact h
  · obtain ⟨j, h1, rfl⟩ := List.mem_map.1 he
    exact hR x y ((hj j h1).1 x y k)

theorem front_free {m : Follow} {js : List (Joint passing × Follow)} (h : ∀ j ∈ js, ∀ r, j.1.need r) : ∀ j ∈ frontJs m js, ∀ r, j.1.need r := by
  intro j hj r
  simp only [frontJs, List.mem_cons] at hj
  rcases hj with rfl | rfl | rfl | rfl | hj
  iterate 4 trivial
  exact h j hj r

/-- A frame through `frontJs` keeps `P` and ends, or it goes on with `P`. -/
theorem front_trail {m : Follow} (hm : m.solo = false) (P : Ram → Prop) (calm : ∀ x y, Calm x y → P x → P y) (mode : ∀ x y, m.Still x y → P x → P y)
    {js : List (Joint passing × Follow)} {r r' : Ram} (p : P r) (t : Trail resting (effsOf (frontJs m js)) r r') : P r' ∨ ∃ a, P a ∧ Trail m (effsOf js) a r' := by
  have rest {x y : Ram} (s : resting.Still x y) : Calm x y := ⟨s.1 _ (by decide), s.1 _ (by decide)⟩
  rcases t with t | ⟨a, b, s, e, t⟩
  · exact .inl (calm _ _ (rest t) p)
  have e : b = a := e
  subst e
  have p := calm _ _ (rest s) p
  rcases t with t | ⟨a, b', s1, e, t⟩
  · exact .inl (calm _ _ (rest t) p)
  have e : b' = a := e
  subst e
  have p := calm _ _ (rest s1) p
  have last {x : Ram} (p : P x) (t : Trail m (((incJoint passing passing_limits passing_tocks).eff, m) :: effsOf js) x r') : ∃ a, P a ∧ Trail m (effsOf js) a r' := by
    rcases t with t | ⟨u, v, s, e, t⟩
    · rw [hm] at t; exact ⟨_, p, t⟩
    · have e : Counted u v := e
      exact ⟨v, calm _ _ ⟨e.2 _ (by decide), e.2 _ (by decide)⟩ (mode _ _ s p), t⟩
  rcases t with t | ⟨u, v, s, e, t⟩
  · rw [hm] at t; exact .inr (last p t)
  · have e : Phasing u v := e
    exact .inr (last (calm _ _ ⟨e.same _ (by decide) (by decide), e.same _ (by decide) (by decide)⟩ (mode _ _ s p)) t)

/-! ## The end of the interruption -/

/-- Normal control only with `$747` at 0; the task is 8 or in `v`. -/
def Woken (v : VS) (r : Ram) : Prop := (r 0x0E = 8 → r 0x747 = 0) ∧ (r 0x0E = 8 ∨ v.mem (r 0x0E) = true)

theorem woken_trail {v : VS} {j : Joint passing} (hd : ∀ x y, j.eff x y → y 0x747 = 0 ∧ y 0x0E = 8) (h8 : v.mem 8 = false) (hh : ∀ u ∈ hits, v.mem u = true) {r r' : Ram}
    (h : v.mem (r 0x0E) = true) (t : Trail resting (effsOf (frontJs (asleep v) ((j, woken v) :: strikeJs (woken v)))) r r') : Woken v r' := by
  have hit {x y : Ram} (s : Struck hits x y) : v.mem (y 0x0E) = true := hh _ s.1
  have loose {m : Follow} (hm : (0x0E, v) ∈ m.loose) {x y : Ram} (s : m.Still x y) : y 0x0E = x 0x0E ∨ v.mem (y 0x0E) = true := s.2 (0x0E, v) hm
  have of {x : Ram} (k : v.mem (x 0x0E) = true) : Woken v x := ⟨fun e => (by rw [e, h8] at k; cases k), .inr k⟩
  rcases front_trail rfl (fun x => v.mem (x 0x0E) = true) (fun x y k q => by rw [k.1]; exact q)
    (fun x y s q => (loose (m := asleep v) (List.mem_singleton.2 rfl) s).elim (fun k => by rw [k]; exact q) id) h t with t | ⟨_, h, t⟩
  · exact of t
  rcases t with t | ⟨a, b, _, e, t⟩
  · refine of (trail_all (m := woken v) (fun x => v.mem (x 0x0E) = true) strike_eff ?_ ?_ ?_ t h)
    · intro x y s q; exact (loose (m := asleep v) (List.mem_singleton.2 rfl) s).elim (fun k => by rw [k]; exact q) id
    · intro x y s q; exact (loose (m := woken v) (List.mem_singleton.2 rfl) s).elim (fun k => by rw [k]; exact q) id
    · intro x y k q; exact k.elim (fun k => by rw [k.1]; exact q) hit
  · obtain ⟨b7, b8⟩ := hd a b e
    have mode : ∀ x y, (woken v).Still x y → Woken v x → Woken v y := fun x y s q => by
      have k7 : y 0x747 = x 0x747 := s.1 _ (List.mem_singleton.2 rfl)
      rcases loose (m := woken v) (List.mem_singleton.2 rfl) s with k | k
      · unfold Woken; rw [k, k7]; exact q
      · exact of k
    exact trail_all (m := woken v) (Woken v) strike_eff mode mode (fun x y k q => k.elim (fun k => by unfold Woken; rw [k.1, k.2]; exact q) fun k => of (hit k)) t ⟨fun _ => b7, .inl b8⟩

/-! ## A frame from normal control -/

/-- What `SetPRout` leaves, if he was in normal control with `$747` = 0. -/
theorem going_struck {r r' : Ram} (h : r 0x747 = 0) (t : Trail resting (effsOf goingJoints) r r') : r' 0x747 = 0 ∨ r' 0x747 = 0xFF ∧ r' 0x0E ∈ hits := by
  have rest {x : Ram} (s : resting.Still r x) : x 0x747 = 0 := (s.1 0x747 (by decide)).trans h
  rcases t with t | ⟨a, b, s, e, t⟩
  · exact .inl (rest t)
  have e : b = a := e
  subst e
  rcases t with t | ⟨a, b', s1, e, t⟩
  · exact .inl (rest (s.trans t))
  have e : b' = a := e
  subst e
  rcases t with t | ⟨x, y, s2, ⟨z, e1, e2⟩, t⟩
  · exact .inl (rest ((s.trans s1).trans t))
  have e1 : Phasing x z := e1
  have e2 : Counted z y := e2
  exact (struck_trail (by rw [e2.2 _ (by decide), e1.same _ (by decide) (by decide)]; exact rest ((s.trans s1).trans s2)) t).2.2

/-- Not stopped, and still small; or stopped just now, growing or dying. -/
def Stopped (r : Ram) : Prop := (r 0x0E ∉ hits ∧ r 0x747 = 0 ∧ r 0x756 = 0) ∨ ((r 0x0E = 9 ∨ r 0x0E = 0xB) ∧ r 0x747 = 0xFF)

theorem small_trail {r r' : Ram} (h8 : r 0x0E = 8) (h7 : r 0x747 = 0) (h6 : r 0x756 = 0) (t : Trail restS (effsOf smallJs) r r') : Stopped r' := by
  have halt : ∀ x y, Same x y → Stopped x → Stopped y := fun x y k q => by unfold Stopped; rw [k.1, k.2.1, k.2.2]; exact q
  have hold : ∀ x y, sameM.Still x y → Stopped x → Stopped y := fun x y s => halt x y ⟨s.1 _ (by decide), s.1 _ (by decide), s.1 _ (by decide)⟩
  let P (r : Ram) : Prop := r 0x0E ∉ hits ∧ r 0x747 = 0 ∧ r 0x756 = 0
  have fresh : ∀ x y, freshM.Still x y → P x → P y := fun x y s q => by
    refine ⟨?_, (s.1 _ (by decide)).trans q.2.1, (s.1 _ (by decide)).trans q.2.2⟩
    rcases s.2 (0x0E, .set [0, 1, 2, 3, 4, 5, 6, 7, 8]) (List.mem_singleton.2 rfl) with k | k
    · have k : y 0x0E = x 0x0E := k
      rw [k]; exact q.1
    · have k : (VS.set [0, 1, 2, 3, 4, 5, 6, 7, 8]).mem (y 0x0E) = true := k
      intro m
      simp only [hits, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with m | m | m | m <;> (rw [m] at k; cases k)
  have keep {x y : Ram} (k : Same x y) (q : P x) : P y := ⟨by rw [k.1]; exact q.1, k.2.1.trans q.2.1, k.2.2.trans q.2.2⟩
  have rest {x y : Ram} (s : restS.Still x y) : P x → P y := keep ⟨s.1 _ (by decide), s.1 _ (by decide), s.1 _ (by decide)⟩
  have p0 : P r := ⟨by rw [h8]; decide, h7, h6⟩
  rcases t with t | ⟨a, b, s, e, t⟩
  · exact .inl (rest t p0)
  have e : b = a := e
  subst e
  rcases t with t | ⟨a, b', s1, e, t⟩
  · exact .inl (rest (s.trans t) p0)
  have e : b' = a := e
  subst e
  rcases t with t | ⟨x, y, s2, ⟨z, e1, e2⟩, t⟩
  · exact .inl (rest ((s.trans s1).trans t) p0)
  have e1 : Phasing x z := e1
  have e2 : Counted z y := e2
  have p1 : P y := keep ⟨e2.2 _ (by decide), e2.2 _ (by decide), e2.2 _ (by decide)⟩
    (keep ⟨e1.same _ (by decide) (by decide), e1.same _ (by decide) (by decide), e1.same _ (by decide) (by decide)⟩ (rest ((s.trans s1).trans s2) p0))
  -- a death, or nothing, and then only the clock
  have strike : ∀ j ∈ (hitJoint passing passing_limits [0xB] small_puts, sameM) :: longJs sameM, (∀ a b, j.1.eff a b → Same a b ∨ Struck [0xB] a b) ∧ j.2 = sameM := fun j hj => by
    rcases List.mem_cons.1 hj with rfl | hj
    · exact ⟨fun _ _ e => .inr e, rfl⟩
    · exact ⟨fun a b e => .inl ((long_same j hj).1 a b e), (long_same j hj).2⟩
  have dies {x y : Ram} (k : Struck [0xB] x y) : Stopped y := .inr ⟨.inr (List.mem_singleton.1 k.1), k.2.1⟩
  rcases t with t | ⟨a, b, _, e, t⟩
  · rcases t with t | ⟨a, b, _, e, t⟩
    · exact .inl (trail_all P long_same fresh (fun x y s => keep ⟨s.1 _ (by decide), s.1 _ (by decide), s.1 _ (by decide)⟩) (fun x y => keep) t p1)
    · exact trail_all Stopped long_same hold hold halt t (dies e)
  · have e := super_eff e
    exact trail_all Stopped strike hold hold (fun x y k q => k.elim (fun k => halt x y k q) dies) t (.inr ⟨.inl e.1, e.2⟩)

theorem stay_trail {r r' : Ram} (t : Trail resting (effsOf stayJs) r r') : r' 0x0E = r 0x0E ∧ (r 0x747).toNat ≤ (r' 0x747).toNat + 1 := by
  have stay {x : Ram} (s : resting.Still r x) : x 0x0E = r 0x0E ∧ (r 0x747).toNat ≤ (x 0x747).toNat + 1 :=
    ⟨s.1 _ (by decide), by rw [s.1 0x747 (by decide)]; omega⟩
  rcases t with t | ⟨a, b, s, e, t⟩
  · exact stay t
  have e : b = a := e
  subst e
  rcases t with t | ⟨a, b', s1, e, t⟩
  · exact stay (s.trans t)
  have e : b' = a := e
  subst e
  rcases t with t | ⟨x, y, s2, e, t⟩
  · exact stay ((s.trans s1).trans t)
  have e : Tocked x y := e
  have z := (s.trans s1).trans s2
  have halt : ∀ x' y', haltWatch.Still x' y' → Calm y x' → Calm y y' := fun x' y' s q => ⟨(s.1 _ (by decide)).trans q.1, (s.1 _ (by decide)).trans q.2⟩
  have k := trail_all (Calm y) long_eff halt halt (fun x' y' k q => ⟨k.1.trans q.1, k.2.trans q.2⟩) t ⟨rfl, rfl⟩
  refine ⟨k.1.trans ((e.2.2.2 _ (by decide) (by decide)).trans (z.1 _ (by decide))), ?_⟩
  rw [k.2, e.2.1, ← z.1 0x747 (by decide)]
  have two := UInt8.le_iff_toNat_le.1 e.1
  have := (x 0x747).toNat_lt
  rw [UInt8.toNat_sub]
  simp only [UInt8.toNat_one, show (2 : UInt8).toNat = 2 from rfl] at two ⊢
  omega

theorem dying_trail {r r' : Ram} (h : r 0x0E = 0xB) (t : Trail resting (effsOf dyingJs) r r') : r' 0x0E = 0xB ∨ r' 0x0E = 6 := by
  have mode : ∀ x y, dyingM.Still x y → (x 0x0E = 0xB ∨ x 0x0E = 6) → (y 0x0E = 0xB ∨ y 0x0E = 6) := fun x y s q => by
    rcases s.2 (0x0E, .set [6, 0xB]) (List.mem_singleton.2 rfl) with k | k
    · have k : y 0x0E = x 0x0E := k
      rw [k]; exact q
    · have k : y 0x0E = 6 ∨ y 0x0E = 0xB := by simpa [VS.mem] using k
      exact k.symm
  have calm : ∀ x y, Calm x y → (x 0x0E = 0xB ∨ x 0x0E = 6) → (y 0x0E = 0xB ∨ y 0x0E = 6) := fun x y k q => by rw [k.1]; exact q
  rcases front_trail rfl (fun x => x 0x0E = 0xB ∨ x 0x0E = 6) calm mode (.inl h) t with t | ⟨_, h, t⟩
  · exact t
  · exact trail_all (fun x => x 0x0E = 0xB ∨ x 0x0E = 6) time_eff mode mode calm t h

end Idle
open Idle

/-! ## The frames -/

section
variable {A : Area} (hA : A.fitsClock = true) {c c' : Plan.Core} {n : Nat} (he : Entry A.Between c) (t : Timed c.p.ram) (h0 : c.p.ram 0x746 = 0) (tick : Tick oneOne c n c')
  (play : c'.p.ram 0x772 = 3)
include hA he t tick play

/-- A check, as a frame of `A` that stays in play. -/
theorem Area.idle_run {st : Cells} {m : Follow} {hints : String} {js : List (Joint passing × Follow)} (hs : passing.startOk (watched st m) = true)
    (hp : passing.frameOk hints st m (cutsOf js) = true) (free : ∀ j ∈ js, ∀ r, j.1.need r) (h : Play.Fit st c.p.ram) : Trail m (effsOf js) c.p.ram c'.p.ram := by
  obtain ⟨_, ⟨_, x⟩ | o⟩ := (run_frame_of hs hp (Area.ending_entry hA he t) h (Needs.trivial free _)).2 n c' tick
  · exact x
  · exact (o.ram.task_ne play).elim

include h0

/-- **From 9 or `$C`** he gets into normal control with `$747` = 0, or he stays interrupted. -/
theorem Area.grown (e : c.p.ram 0x0E = 9 ∨ c.p.ram 0x0E = 0xC) : Woken (.set hits) c'.p.ram :=
  woken_trail (v := .set hits) (j := doneJ done_ok5) (fun _ _ h => done_eff h) (by decide) (by decide) (by rcases e with k | k <;> (rw [k]; rfl))
    (Area.idle_run hA he t tick play grow_start grow_frame (front_free fun j hj r => (List.mem_cons.1 hj).elim (fun e => by subst e; trivial) fun h => strike_free j h r)
      (.cons (by rcases e with e | e <;> simp [VS.mem, e]) (.cons (by simp [VS.mem, h0]) .nil)))

/-- **From `$B`** he goes on dying or is down. -/
theorem Area.dying (e : c.p.ram 0x0E = 0xB) : c'.p.ram 0x0E = 0xB ∨ c'.p.ram 0x0E = 6 :=
  dying_trail e (Area.idle_run hA he t tick play dying_start dying_frame (front_free time_free) (.cons (by simp [VS.mem, e]) (.cons (by simp [VS.mem, h0]) .nil)))

/-- **Normal control comes with `$747` = 0.** -/
theorem Area.wakes (h100 : 100 ≤ count c.p.ram) (e : c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∨ c.p.ram 0x0E ∈ hits) : c'.p.ram 0x0E = 8 → c'.p.ram 0x747 = 0 := by
  rcases e with ⟨e, z⟩ | e
  · have x := going_struck z (Area.idle_run hA he t tick play going_start going_frame (fun j hj r => by
      simp only [goingJoints, List.mem_cons] at hj
      rcases hj with rfl | rfl | rfl | rfl | hj
      iterate 4 trivial
      exact free_joints j hj r)
      (.cons (by rw [show c.p.ram _ = 8 from e]; rfl) (.cons (by simp [VS.mem, h0]) (.cons (by simp [VS.mem, z]) (.cons (hundred t.digits h100) .nil)))))
    intro e8
    exact x.resolve_right fun k => by have := k.2; rw [e8] at this; exact absurd this (by decide)
  · simp only [hits, List.mem_cons, List.not_mem_nil, or_false] at e
    rcases e with e | e | e | e
    · exact (Area.grown hA he t h0 tick play (.inl e)).1
    · exact (woken_trail (v := notEight) (j := doneJ done_ok7) (fun _ _ h => done_eff h) (by decide) (by decide) (by rw [e]; rfl)
        (Area.idle_run hA he t tick play hurt_start hurt_frame (front_free fun j hj r => (List.mem_cons.1 hj).elim (fun e => by subst e; trivial) fun h => strike_free j h r)
          (.cons (by simp [VS.mem, e]) (.cons (by simp [VS.mem, h0]) .nil)))).1
    · intro k; rcases Area.dying hA he t h0 tick play e with x | x <;> rw [k] at x <;> exact absurd x (by decide)
    · exact (Area.grown hA he t h0 tick play (.inr e)).1

/-- **From 9 or `$C` with `$747` at `$C9` or more** he stays as he is. -/
theorem Area.stays (h100 : 100 ≤ count c.p.ram) (e : c.p.ram 0x0E = 9 ∨ c.p.ram 0x0E = 0xC) (h7 : 0xC9 ≤ c.p.ram 0x747) :
    c'.p.ram 0x0E = c.p.ram 0x0E ∧ (c.p.ram 0x747).toNat ≤ (c'.p.ram 0x747).toNat + 1 := by
  have k : (allBytes.all fun u => !decide (0xC9 ≤ u) || (VS.set (bytesFrom 0xC9 55)).mem u) = true := by native_decide
  exact stay_trail (Area.idle_run hA he t tick play stay_start stay_frame (fun j hj r => by
      simp only [stayJs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with (rfl | rfl | rfl) | hj
      iterate 3 trivial
      exact time_free j (long_in j hj) r)
    (.cons (by rcases e with e | e <;> simp [VS.mem, e]) (.cons (by simp [VS.mem, h0]) (.cons (by simpa [h7] using List.all_eq_true.1 k _ (mem_allBytes (c.p.ram 0x747)))
      (.cons (hundred t.digits h100) .nil)))))

/-- **Small Mario in normal control** is not stopped, and stays small, or he grows or dies, and `$747` is `$FF`. -/
theorem Area.small_hit (h100 : 100 ≤ count c.p.ram) (e : c.p.ram 0x0E = 8) (h7 : c.p.ram 0x747 = 0) (small : c.p.ram 0x756 = 0) : Idle.Stopped c'.p.ram :=
  small_trail e h7 small (Area.idle_run hA he t tick play small_start small_frame (fun j hj r => by
      simp only [smallJs, List.mem_cons] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | hj
      iterate 5 trivial
      exact time_free j (long_in j hj) r)
    (.cons (by simp [VS.mem, e]) (.cons (by simp [VS.mem, h0]) (.cons (by simp [VS.mem, h7]) (.cons (by simp [VS.mem, small]) (.cons (hundred t.digits h100) .nil))))))
end

#print axioms Area.grown
#print axioms Area.dying
#print axioms Area.wakes
#print axioms Area.stays
#print axioms Area.small_hit
end Smb.Level.Play
