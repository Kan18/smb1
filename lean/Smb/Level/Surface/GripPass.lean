import Smb.Level.Surface.GripEnds
import Smb.Level.Surface.GripStart
import Smb.Level.Surface.HaltFrame
import Smb.Level.Play.SightFrame

/-!
# A frame of normal control in `last`, at any size: what its two halves do

`grip_head`: up to the enemies he has moved as in `SeeCore`, and he does not hold the pole; or he has moved so up to `a`, where `$723` is 0, and takes hold of the pole there (`Took`).
`grip_tail`: from the enemies on (`Pass`) his cells, the screen's, `$723`, `$785` and `$09` stay, `$755` is taken when he is drawn, and `$0E` goes to 5 only from 4.
-/
namespace Smb.Level.Surface.Grip
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Stride Fall
open Smb.Bound.Opening33 (X readX)
open Smb.Level.Surface.Halt (lastKit moveS poleW slideJ trip_mid trip_miss wrote)

variable {r r' s x y z : Ram}

/-! ## From the enemies on -/

/-- He has been hit, or the time is up. -/
abbrev hits : List UInt8 := [9, 0xA, 0xB, 0xC]
/-- `$0E` between two steps. -/
def Engine (x y : Ram) : Prop := y 0x0E = x 0x0E ∨ x 0x0E = 4 ∧ y 0x0E = 5 ∨ y 0x0E ∈ hits

theorem Engine.trans (a : Engine x y) (b : Engine y z) : Engine x z := by
  unfold Engine at *
  simp only [hits, List.mem_cons, List.not_mem_nil, or_false] at *
  generalize x 0x0E = u at *; generalize y 0x0E = v at *; generalize z 0x0E = w at *
  bv_decide

/-- What every step from the enemies on leaves alone. -/
structure Pass (x y : Ram) : Prop where
  drift : Drift x y
  keep : ∀ a ∈ ([9, 0x723, 0x785, 0xB5] : List UInt16), y a = x a
  engine : Engine x y

theorem Pass.trans (a : Pass x y) (b : Pass y z) : Pass x z := ⟨a.drift.trans b.drift, fun i hi => (b.keep i hi).trans (a.keep i hi), a.engine.trans b.engine⟩

/-- A step that sets only cells of its own. -/
theorem Pass.same (o : ∀ a ∈ (0xB5 : UInt16) :: 0x723 :: 0x785 :: 9 :: 0x0E :: 0x57 :: 0x1D :: 0x9F :: 0x433 :: mine, y a = x a) : Pass x y :=
  ⟨.of_same fun a ha => o a (by revert a; decide), fun a ha => o a (by revert a; decide), .inl (o _ (by decide))⟩

theorem Pass.foes {lo : Cells} (h : (lockEnds (Play.foes [0x70B] lo)).Still x y) : Pass x y := by
  have f := foes_quiet (ends_less h)
  obtain ⟨⟨h1, h2⟩, h3⟩ := ends_same h
  refine ⟨f.drift, fun a ha => ?_, .inl (f.keep _ (by decide))⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact f.keep _ (by decide)
  · exact h1
  · exact h2
  · exact h3

theorem Pass.ends {ex : List UInt16} (h : (sightEnds ex).Still x y) : Pass x y ∧ ∀ a ∈ ex, y a = x a := by
  obtain ⟨h, e⟩ := withMore_less h
  exact ⟨.foes h, e⟩

theorem Pass.struck {vs : List UInt8} (h : Struck vs x y) (h2 : ∀ v ∈ vs, v ∈ hits) : Pass x y := by
  have o := h.2.2.2.2.1
  exact ⟨(Play.struck h).1, fun a ha => o a (by revert a; decide) (by revert a; decide) (by revert a; decide) (by revert a; decide), .inr (.inr (h2 _ h.1))⟩

theorem hurt_pass (h : hurtJ.eff x y) : Pass x y ∧ ∀ a ∈ ([0x755, 0x86, 0x71C, 9, 0x79E] : List UInt16), y a = x a :=
  have k : Struck _ x y := h
  ⟨.struck k (by decide), struck_five k⟩
theorem late_pass (h : lateJ.eff x y) : Pass x y ∧ ∀ a ∈ ([0x755, 0x86, 0x71C, 9, 0x79E] : List UInt16), y a = x a :=
  have k : Struck _ x y := h
  ⟨.struck k (by decide), struck_five k⟩
theorem off_pass (h : offJ.eff x y) : Pass x y ∧ ∀ a ∈ ([0x755, 0x86, 0x71C, 9, 0x79E] : List UInt16), y a = x a := by
  obtain ⟨e, o⟩ := wrote h.1
  exact ⟨⟨.of_same fun a ha => o a (by revert a; decide) (by revert a; decide), fun a ha => o a (by revert a; decide) (by revert a; decide), .inr (.inl ⟨List.mem_singleton.1 h.2, e⟩)⟩,
    fun a ha => o a (by revert a; decide) (by revert a; decide)⟩

/-- **The second half.** -/
theorem grip_tail (e : x 0x755 = r 0x755) (t : Trip true true (withMore [0x755] (lockEnds (foes [0x70B] []))) (effs2 tail) x r') : Pass x r' ∧ Sighted r r' := by
  -- behind the draw
  have late {u : Ram} (q : Pass x u ∧ Sighted r u) (t : Trip true true sightLast (effs2 (tail.drop 5)) u r') : Pass x r' ∧ Sighted r r' := by
    refine Trip.inv (fun y => Pass x y ∧ Sighted r y) (fun m hm a b s q => ?_) (fun j hj a b s q => ?_) t q
    · have hm : m = sightLast := by
        simp only [tail, List.drop_succ_cons, List.drop_zero, effs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, or_self] at hm
        exact hm
      subst hm
      obtain ⟨p, e⟩ := Pass.ends (ex := [0x755]) ⟨s.1, fun d hd => s.2 d (List.mem_cons_of_mem _ hd)⟩
      refine ⟨q.1.trans p, ?_⟩
      unfold Sighted
      rw [e _ List.mem_cons_self, p.drift.own 0x86 (by decide), p.drift.own 0x71C (by decide), p.keep 9 (by decide)]
      refine q.2.imp id fun k => ⟨k.1, k.2.1, ?_⟩
      rcases s.2 (0x79E, .set [8]) List.mem_cons_self with h | h
      · have h : b 0x79E = a 0x79E := h
        rw [h]; exact k.2.2
      · have h : b 0x79E = 8 := by simpa [VS.mem] using h
        rw [h]; decide
    · simp only [tail, List.drop_succ_cons, List.drop_zero, effs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · obtain ⟨p, o⟩ := hurt_pass s; exact ⟨q.1.trans p, q.2.same o⟩
      · obtain ⟨p, o⟩ := off_pass s; exact ⟨q.1.trans p, q.2.same o⟩
      · obtain ⟨p, o⟩ := late_pass s; exact ⟨q.1.trans p, q.2.same o⟩
      · have s : (LoadEff last a b ∨ True) ∧ ∀ i ∈ seeAll, b i = a i := ⟨.inr trivial, s.2⟩
        exact ⟨q.1.trans (.same fun i hi => s.2 i (by revert i; decide)), q.2.same fun i hi => s.2 i (by revert i; decide)⟩
  -- in front of it
  have draw {m : Follow} {u : Ram} (st : ∀ {y}, m.Still u y → Pass x y ∧ y 0x755 = r 0x755) (t : Trip true true m (effs2 (tail.drop 2)) u r') : Pass x r' ∧ Sighted r r' := by
    obtain ⟨a, b, h1, h2, t⟩ := t.each
    have h2 : b = a := h2.1
    subst h2
    obtain ⟨q, e⟩ := st h1
    obtain ⟨a, b, h1, h2, t⟩ := t.each
    obtain ⟨p, o⟩ := Pass.ends h1
    have q := q.trans p
    have e := (o 0x755 (by decide)).trans e
    have h2 : Related a b := h2
    have q := q.trans (Pass.same (y := b) fun i hi => h2.2 i (by revert i; decide))
    have e := (h2.2 0x755 (by decide)).trans e
    have p : b 0x3AD = b 0x86 - b 0x71C := by rw [h2.1, h2.2 0x86 (by decide), h2.2 0x71C (by decide)]
    obtain ⟨u, v, h1, h2, t⟩ := t.each
    obtain ⟨p1, o⟩ := Pass.ends h1
    have q := q.trans p1
    have e := (o 0x755 (by decide)).trans e
    have p : u 0x3AD = u 0x86 - u 0x71C := by rw [o _ (by decide), p1.drift.own 0x86 (by decide), p1.drift.own 0x71C (by decide)]; exact p
    have h2 : Drew u v := h2
    refine late ⟨q.trans (.same fun i hi => h2.same i (by revert i; decide) (by revert i; decide)), ?_⟩ t
    unfold Sighted
    rw [h2.same 0x86 (by decide) (by decide), h2.same 0x71C (by decide) (by decide), h2.same 9 (by decide) (by decide), h2.same 0x79E (by decide) (by decide)]
    exact h2.seen.imp (·.trans p) fun k => ⟨k.1.trans e, k.2⟩
  have stay {a b : Ram} (q : Pass x a ∧ a 0x755 = r 0x755) (p : Pass a b ∧ ∀ i ∈ ([0x755, 0x86, 0x71C, 9, 0x79E] : List UInt16), b i = a i) {y : Ram} (s : (sightEnds [0x755]).Still b y) :
      Pass x y ∧ y 0x755 = r 0x755 := by
    obtain ⟨c, o⟩ := Pass.ends s
    exact ⟨(q.1.trans p.1).trans c, (o _ (by decide)).trans ((p.2 _ (by decide)).trans q.2)⟩
  have hit {m : Follow} {u : Ram} (st : ∀ {y}, m.Still u y → Pass x y ∧ y 0x755 = r 0x755) (t : Trip true true m (effs2 (tail.drop 1)) u r') : Pass x r' ∧ Sighted r r' := by
    rcases t.opt with t | ⟨a, b, h1, h2, t⟩
    · exact draw st t
    · exact draw (stay (st h1) (late_pass h2)) t
  have st0 {y : Ram} (s : (withMore [0x755] (lockEnds (foes [0x70B] []))).Still x y) : Pass x y ∧ y 0x755 = r 0x755 := by
    obtain ⟨s, o⟩ := sight_less s
    exact ⟨.foes s, o.trans e⟩
  rcases t.opt with t | ⟨a, b, h1, h2, t⟩
  · exact hit st0 t
  · exact hit (stay (st0 h1) (hurt_pass h2)) t

theorem SeeCore.pass (q : SeeCore r x) (p : Pass x y) : SeeCore r y := q.step p.drift (p.keep _ (by decide)) ⟨p.keep _ (by decide), p.keep _ (by decide)⟩ (p.keep _ (by decide))

/-! ## Up to the enemies -/

/-- The screen's cells and `$785`. -/
def frameCells : List UInt16 := [0x71A, 0x71B, 0x71C, 0x71D, 0x785]

/-- **He takes hold of the pole**: up to `a` the frame is as any other (`SeeCore`); from there on the screen and `$785` stay, and `$723` is 1. -/
structure Took (r s : Ram) : Prop where
  engine : s 0x0E = 4 ∨ s 0x0E = 6
  count : s 9 = r 9 + 1
  lock : s 0x723 = 1
  front : ∃ a, SeeCore r a ∧ a 0x723 = 0 ∧ ∀ i ∈ frameCells, s i = a i

theorem grip_eff (h : gripJ.eff x y) : x 0x723 = 0 ∧ y 0x0E = 4 ∧ y 0x723 = 1 ∧ ∀ i, i < 0x800 → inRanges poleW i = false → y i = x i := by
  obtain ⟨F, hF, q, hq, pre, ⟨p, hp, post⟩, same⟩ := h
  obtain rfl := List.mem_singleton.1 hF
  obtain rfl := List.mem_singleton.1 hq
  obtain rfl := List.mem_singleton.1 hp
  exact ⟨by simpa [VS.mem] using pre _ (List.mem_singleton.2 rfl), by simpa [VS.mem] using post (0x0E, .set [4]) (by simp),
    by simpa [VS.mem] using post (0x723, .set [1]) (by simp), same⟩

/-- What comes behind the pole. -/
abbrev past : List (Play.Kind × (Ram → Ram → Prop) × Follow) :=
  [(.opt, shoveG.eff, withMore [0x755] (lockHolds (pushed []))), (.opt, Holed, withMore [0x755] (lockEnds (pushed [])))]
theorem head_effs : effs2 head = effs2 (head.take 6) ++ (.opt, gripJ.eff, gripped) :: past := rfl
/-- Without the pole it is `sightHead`, as `moveS` does what the kit's movement does. -/
theorem kit_trip (t : Trip false true sightWait (effs2 (head.take 6) ++ past) r s) : Trip false true sightWait (effs2 (lastKit.sightHead last_cool last_hole)) r s := by
  refine t.coarser (fun _ _ h => h) ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨rfl, fun _ _ h => h.1, fun _ _ h => h⟩, ?_, trivial⟩ <;> exact ⟨rfl, fun _ _ h => h, fun _ _ h => h⟩

/-- **The first half.** -/
theorem grip_front (t : Trip false true sightWait (effs2 head) r s) (e8 : r 0x0E = 8) :
    s 0x755 = r 0x755 ∧ ((SeeCore r s ∧ (s 0x0E = 8 ∨ s 0x0E = 6 ∨ s 0x0E = 3)) ∨ Took r s) := by
  rw [head_effs] at t
  have dn {q c d y z s : Ram} (rd : Play.Ready q c) (e8 : q 0x0E = 8) (st : Play.Stepped c d) (n : Near [] d y) (p : z = y ∨ Push.Pushed y z) (m : (moving []).Still z s) :
      s 0x0E = 8 ∨ s 0x0E = 6 ∨ s 0x0E = 3 := by
    have c8 : c 0x0E = 8 := (rd.keep _ (by decide)).trans e8
    have d8 : d 0x0E = 8 := (st.same _ (by decide) (by decide)).trans c8
    exact (runs_end (by simp) n p m).2.2.2.imp (·.trans d8) id
  rcases trip_mid t with t | ⟨a, b, t, k, u⟩
  · have t := kit_trip t
    obtain ⟨q, e⟩ := (sight_head t).1
    refine ⟨e, .inl ⟨q, ?_⟩⟩
    -- `$0E`
    have t : Trip false true (lockHolds waiting) (effs2 (lastKit.lockHead last_cool last_hole)) r s := t.coarser (fun _ _ h => (sight_less h).1) (finer_all [0x755] (lastKit.lockHead last_cool last_hole))
    obtain ⟨c, d, y, z, L, h4, h5, _, h6, h7, _⟩ := lock_head t
    exact dn L.ready e8 h4 h5 (h6.imp id Push.Shoved.pushed) h7
  · have t := trip_miss (R := shoveG.eff) (m' := withMore [0x755] (lockHolds (pushed []))) t
    have t := trip_miss (R := Holed) (m' := withMore [0x755] (lockEnds (pushed []))) t
    have t := kit_trip (List.append_assoc _ _ _ ▸ t)
    obtain ⟨q, e⟩ := (sight_head t).1
    obtain ⟨z, e4, e1, o⟩ := grip_eff k
    -- behind the grab
    have G {x : Ram} (st : gripped.Still b x) : (x 0x0E = 4 ∨ x 0x0E = 6) ∧ x 0x723 = 1 ∧ ∀ i ∈ ([9, 0x755] ++ frameCells : List UInt16), x i = a i := by
      refine ⟨?_, (st.1 _ (by decide)).trans e1, fun i hi => (st.1 i (by revert i; decide)).trans (o i (by revert i; decide) (by revert i; decide))⟩
      rcases st.2 (0x0E, .set [4, 6]) (List.mem_singleton.2 rfl) with k | k
      · exact .inl (k.trans e4)
      · simpa [VS.mem] using k
    have fin {x : Ram} (h : (x 0x0E = 4 ∨ x 0x0E = 6) ∧ x 0x723 = 1 ∧ ∀ i ∈ ([9, 0x755] ++ frameCells : List UInt16), x i = a i) : x 0x755 = r 0x755 ∧ Took r x :=
      ⟨(h.2.2 _ (by decide)).trans e, h.1, (h.2.2 _ (by decide)).trans q.count, h.2.1, a, q, z, fun i hi => h.2.2 i (List.mem_append_right _ hi)⟩
    rcases Trip.opt u with u | ⟨x, y, h1, h2, _⟩
    rotate_left
    · -- no push finds him there
      exfalso
      have g := (G h1).1
      have h2 : x 0x0E ∈ ([3, 8] : List UInt8) := h2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases g with g | g <;> rw [g] at h2 <;> exact absurd h2 (by decide)
    rcases Trip.opt u with u | ⟨x, y, h1, h2, u⟩
    · exact (fin (G u.2)).imp id .inr
    · obtain ⟨g1, g2, g3⟩ := G h1
      have u := (sight_less u.2)
      obtain ⟨⟨u1, u2⟩, _⟩ := ends_same u.1
      have m := ends_less u.1
      have y4 : y 0x0E = x 0x0E := h2.1 _ (by decide)
      refine (fin ⟨?_, u1.trans (h2.2.elim (·.trans g2) (·.1)), fun i hi => ?_⟩).imp id .inr
      · rcases m.2 (0x0E, .set [6]) (by simp [pushed, moving]) with k | k
        · rw [k, y4]; exact g1
        · exact .inr (by simpa [VS.mem] using k)
      · have hy : y i = x i := h2.1 i (by revert i; decide)
        refine Eq.trans ?_ (hy.trans (g3 i hi))
        by_cases k5 : i = 0x755
        · subst k5; exact u.2
        by_cases k7 : i = 0x785
        · subst k7; exact u2
        exact m.1 i (by clear hy; revert i; decide)

/-! ## Both -/

/-- **He has taken hold of the pole in this frame**: `$0E` is 4, or 5 if he is down already. The other cases are 6, he has fallen into a hole, and `hits`: a hammer has hit him on the pole in this
very frame. There are no hammers in this level, but `last` does not say so. -/
structure Gripped (r r' : Ram) : Prop where
  engine : r' 0x0E = 4 ∨ r' 0x0E = 5 ∨ r' 0x0E = 6 ∨ r' 0x0E ∈ hits
  count : r' 9 = r 9 + 1
  lock : r' 0x723 = 1
  /-- `$755` is taken behind the grab, so with the place on the pole; or it is as before the frame. -/
  seen : Sighted r r'
  /-- In front of the grab, in `a`, all is as in any other frame. -/
  front : ∃ a, SeeCore r a ∧ a 0x723 = 0 ∧ ∀ i ∈ frameCells, r' i = a i

/-- **A frame**: from its first half and its second. -/
theorem grip_both (t : Trip false true sightWait (effs2 head) r s) (u : Trip true true (withMore [0x755] (lockEnds (foes [0x70B] []))) (effs2 tail) s r') (e8 : r 0x0E = 8) :
    SightMove r r' ∧ r' 0x0E ≠ 4 ∧ r' 0x0E ≠ 5 ∨ Gripped r r' := by
  obtain ⟨e, h⟩ := grip_front t e8
  obtain ⟨p, v⟩ := grip_tail e u
  have E := p.engine
  unfold Engine at E
  simp only [hits, List.mem_cons, List.not_mem_nil, or_false] at E
  rcases h with ⟨q, h⟩ | h
  · refine .inl ⟨⟨SeeCore.pass q p, v⟩, ?_⟩
    revert E h; generalize s 0x0E = u; generalize r' 0x0E = w; intro E h; bv_decide
  · refine .inr ⟨?_, (p.keep _ (by decide)).trans h.count, (p.keep _ (by decide)).trans h.lock, v, ?_⟩
    · have h := h.engine
      simp only [hits, List.mem_cons, List.not_mem_nil, or_false]
      revert E h; generalize s 0x0E = u; generalize r' 0x0E = w; intro E h; bv_decide
    · obtain ⟨a, q, z, o⟩ := h.front
      refine ⟨a, q, z, fun i hi => ?_⟩
      refine Eq.trans ?_ (o i hi)
      by_cases k7 : i = 0x785
      · subst k7; exact p.keep _ (by decide)
      · exact p.drift.own i (by revert i; decide)

end Smb.Level.Surface.Grip
