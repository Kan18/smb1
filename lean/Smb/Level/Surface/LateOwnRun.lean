import Smb.Level.Surface.LateOwnFire
import Smb.Level.Surface.LateOwnWays
import Smb.Level.Surface.LateOwnGrip0
import Smb.Level.Surface.LateTurnsRun

/-!
# The fireballs and the six turns, with Mario's cells

`slots_own` is `slots_run` with one line more: the cells `keeps` come through. What the enemies need for it is `Quiet G N`: whenever `G` holds, which hangs on
those cells only, a live goomba's turn (up to behind the collision), a defeated one's turn, and a power-up's turn leave them alone.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

theorem mem_of {l m : List UInt16} (h : (l.all fun a => m.contains a) = true) {a : UInt16} (ha : a ∈ l) : a ∈ m := by
  simpa using List.all_eq_true.1 h a ha
theorem mem_ofs {ks : List Foe} {l m : Foe → List UInt16} (h : (ks.all fun k => (l k).all fun a => (m k).contains a) = true) {k : Foe} (hk : k ∈ ks) {a : UInt16}
    (ha : a ∈ l k) : a ∈ m k := mem_of (List.all_eq_true.1 h k hk) ha
theorem low_ofs {ks : List Foe} {l : Foe → List UInt16} (h : (ks.all fun k => (l k).all (· < 0x800)) = true) {k : Foe} (hk : k ∈ ks) :
    (l k).all (· < 0x800) = true := List.all_eq_true.1 h k hk

theorem Walker.cls {n : Nat} {r : Ram} {k : Foe} (w : Walker n r k) : ∃ q : Cls, Has (q.cells k) r := by
  cases w with
  | off h => exact ⟨.off, h⟩
  | flag h => exact ⟨.flag, h⟩
  | dead h => exact ⟨.dead, h⟩
  | live h _ => exact ⟨.live, h⟩
theorem Walker.like {n : Nat} {r r' : Ram} {k : Foe} (w : Walker n r k) (e : ∀ a ∈ placeOf k, r' a = r a) {q p : Cls} (h : Has (q.cells k) r)
    (h' : Has (p.cells k) r') (l : p = .live → q = .live) : Walker n r' k := by
  refine w.of e ?_
  cases p with
  | off => exact .inl h'
  | flag => exact .inr (.inl h')
  | dead => exact .inr (.inr (.inl h'))
  | live => exact .inr (.inr (.inr ⟨h', by have := l rfl; subst this; exact h⟩))

/-- `Goes`, with his cells and the sixth slot as they were. -/
structure GoesBy (pc : UInt16) (x : VS) (tl : Cells) (n0 n1 : Nat) (r : Ram) (c : Plan.Core) : Prop extends Goes pc x tl n0 n1 r c where
  own : ∀ a ∈ keeps, c.p.ram a = r a
  five : ∀ a ∈ lookOf 5, c.p.ram a = r a

theorem fire_by {n0 n1 : Nat} {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (H : Herd n0 n1 c.p.ram) :
    Thru late.spec V c (GoesBy 0xAF01 .top bodyC n0 n1 c.p.ram) := by
  obtain ⟨p, hp⟩ := H.zero.cls
  obtain ⟨q, hq⟩ := H.one.cls
  refine (across (fire_own p q) (by native_decide) (List.mem_singleton.2 rfl) h ((hp.app hq).app b).sort).mono ?_
  rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  obtain ⟨p', hp', hl'⟩ := List.mem_flatMap.1 hl'
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hl'
  have hit {p p' : Cls} (h : p' ∈ p.hit) (e : p' = .live) : p = .live := by subst e; cases p <;> simp_all [Cls.hit]
  have m {l : List UInt16} (hl : (l.all fun a => fireKept.contains a) = true) : ∀ a ∈ l, c'.p.ram a = c.p.ram a := fun a ha =>
    same a (List.mem_append_right _ (mem_of hl ha))
  exact ⟨⟨h', post.right, H.looks (m (by native_decide)) (H.zero.like (m (by native_decide)) hp post.left.left (hit hp'))
    (H.one.like (m (by native_decide)) hq post.left.right (hit hq')), m (by native_decide)⟩, fun a ha => same a (List.mem_append_left _ ha), m (by native_decide)⟩

/-! ## The parts of a turn -/

/-- Slot `k`'s turn is over, or its collision with Mario: his cells, and what is kept of the other slots. -/
structure TurnBy (pc : UInt16) (s : UInt8) (k : Foe) (kept : List UInt16) (C : Ram → Prop) (r : Ram) (c : Plan.Core) : Prop where
  here : Here pc s (.set [k.x]) c
  tl : Has (turnC k) c.p.ram
  cls : C c.p.ram
  own : ∀ a ∈ keeps, c.p.ram a = r a
  kept : ∀ a ∈ kept, c.p.ram a = r a
  other : ∀ m, Walker m r (1 - k) → Walker m c.p.ram (1 - k)

theorem still_by {k : Foe} (hk : k ∈ ([0, 1, 2, 3, 4] : List Foe)) {q : Cells} (hq : q ∈ [offC k, flagC k]) {c : Plan.Core} (h : Here 0xAF05 0xF9 (.set [k.x]) c)
    (t : Has (turnC k) c.p.ram) (w : Has q c.p.ram) : Thru late.spec V c fun c' => Here 0xAF08 0xF9 (.set [k.x]) c' ∧ Has (turnC k) c'.p.ram ∧ Has q c'.p.ram ∧
      ∀ a ∈ keeps ++ (bodyStack ++ (if k = 0 then [] else wholeOf 0) ++ (if k = 1 then [] else wholeOf 1) ++ looksBut k), c'.p.ram a = c.p.ram a := by
  refine (across (List.all_eq_true.1 (List.all_eq_true.1 own_still k hk) q hq) (low_ofs (ks := [0, 1, 2, 3, 4]) (l := fun k =>
    keeps ++ (bodyStack ++ (if k = 0 then [] else wholeOf 0) ++ (if k = 1 then [] else wholeOf 1) ++ looksBut k)) (by native_decide) hk)
    (List.mem_singleton.2 rfl) h (w.app t).sort).mono ?_
  rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
  obtain rfl := List.mem_singleton.1 hl
  exact ⟨h', post.right, post.left, same⟩

/-- A live goomba moves (`move_run` with his cells). -/
theorem move_by {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {n : Nat} (hn : n ≤ 5000) {c : Plan.Core} (h : Here 0xC8FA 0xF7 (.set [k.x]) c)
    (b : Has backC c.p.ram) (t : Has (turnC k) c.p.ram) (l : Has (liveC k) c.p.ram) (p : Strolled n c.p.ram k) :
    Thru late.spec V c fun c' => Here 0xAF08 0xF9 (.set [k.x]) c' ∧ Has (turnC k) c'.p.ram ∧ Walker (n + 1) c'.p.ram k ∧
      (∀ a ∈ keeps ++ (looks ++ wholeOf (1 - k)), c'.p.ram a = c.p.ram a) ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a := by
  refine (Area.trip late_limits (Area.routine late_loader) (ownStations k) _ _ _ _ (List.all_eq_true.1 own_move k hk) (.inl ⟨List.mem_singleton.2 rfl, rfl⟩)
    (h.fit ((b.app l).app t).sort) (Needs2.trivial (fun j hj r => by rw [List.mem_singleton.1 hj]; exact True.intro) _)).mono ?_
  intro c' T
  cases T with
  | done _ _ _ _ _ t => exact (t.not_whole (by simp [effs2, ownStations])).elim
  | fit b eq box same t =>
    obtain rfl := Option.some.inj eq
    have place : Strolled (n + 1) c'.p.ram k ∧ ∀ a ∈ keeps ++ (looks ++ wholeOf (1 - k)), c'.p.ram a = c.p.ram a := by
      have plc {r r' : Ram} (s : (ownMove k).Still r r') : ∀ a ∈ placeOf k, r' a = r a := fun a ha =>
        s.1 a (List.mem_append_right _ (List.mem_append_right _ ha))
      have oth {r r' : Ram} (s : (ownMove k).Still r r') : ∀ a ∈ keeps ++ (looks ++ wholeOf (1 - k)), r' a = r a := fun a ha =>
        s.1 a ((List.mem_append.1 ha).elim (List.mem_append_left _) fun h => List.mem_append_right _ (List.mem_append_left _ h))
      rcases t with ⟨_, _, s⟩ | ⟨e, _⟩ | ⟨a, b, s1, ⟨⟨k', hk', d⟩, v⟩, _, s2⟩
      · refine ⟨?_, oth s⟩
        have q := p.same (plc s)
        exact ⟨by have := q.low; omega, by have := q.high; omega⟩
      · cases e
      · obtain rfl := List.mem_singleton.1 hk'
        have v : a k'.speed = 8 ∨ a k'.speed = 0xF8 := by simpa [VS.mem] using v (k'.speed, .set [8, 0xF8]) (by simp [goingC])
        refine ⟨((p.same (plc s1)).drift hn d v).same (plc s2), fun i hi => (oth s2 i hi).trans (Eq.trans ?_ (oth s1 i hi))⟩
        have := List.all_eq_true.1 (List.all_eq_true.1 (by native_decide : ([0, 1] : List Foe).all (fun k => (keeps ++ (looks ++ wholeOf (1 - k))).all fun a =>
          decide (a < 0x800) && !inRanges (driftRanges k) a) = true) k' hk) i hi
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
        exact d.same i this.1 this.2
    obtain ⟨y, hy, f⟩ := box
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · obtain ⟨h1, h2⟩ := Here.of_fit f
      have h2 : Has (offC k ++ turnC k) c'.p.ram := h2.unsort (Bool.and_eq_true_iff.1 (List.all_eq_true.1 ends_plain k hk)).1
      exact ⟨h1, h2.right, .off h2.left, place.2, same⟩
    · obtain ⟨h1, h2⟩ := Here.of_fit f
      have h2 : Has (liveC k ++ turnC k) c'.p.ram := h2.unsort (Bool.and_eq_true_iff.1 (List.all_eq_true.1 ends_plain k hk)).2
      exact ⟨h1, h2.right, .live h2.left place.1, place.2, same⟩

/-- **From behind the collision to the end of the turn**, whatever became of the goomba. -/
theorem rest_by {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {n : Nat} (hn : n ≤ 5000) {c : Plan.Core} (h : Here 0xC8FA 0xF7 (.set [k.x]) c)
    (b : Has backC c.p.ram) (t : Has (turnC k) c.p.ram) (w : Has (offC k) c.p.ram ∨ Has (deadC k) c.p.ram ∨ (Has (liveC k) c.p.ram ∧ Strolled n c.p.ram k)) :
    Thru late.spec V c fun c' => Here 0xAF08 0xF9 (.set [k.x]) c' ∧ Has (turnC k) c'.p.ram ∧ Walker (n + 1) c'.p.ram k ∧
      (∀ a ∈ keeps ++ (looks ++ wholeOf (1 - k)), c'.p.ram a = c.p.ram a) ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a := by
  have go {pre : Cells} {posts : List Cells}
      (hp : stepOk (turnR [k.val]) k 0xC8FA 0xD6D5 0xF7 (8 :: turnStack ++ looks ++ wholeOf (1 - k)) pre posts = true) (hv : Has pre c.p.ram)
      (q : ∀ l ∈ posts, ∀ r', Has l r' → Has (offC k) r' ∨ Has (deadC k) r') : Thru late.spec V c fun c' => Here 0xAF08 0xF9 (.set [k.x]) c' ∧
        Has (turnC k) c'.p.ram ∧ Walker (n + 1) c'.p.ram k ∧ (∀ a ∈ keeps ++ (looks ++ wholeOf (1 - k)), c'.p.ram a = c.p.ram a) ∧
        ∀ a ∈ saved, c'.p.ram a = c.p.ram a := by
    refine (across hp (low_ofs (ks := [0, 1]) (l := fun k => keeps ++ (8 :: turnStack ++ looks ++ wholeOf (1 - k))) (by native_decide) hk)
      (List.mem_singleton.2 rfl) h (hv.app t).sort).bind ?_
    rintro c1 ⟨h1, ⟨l, hl, post⟩, same⟩
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    have b1 : Has backC c1.p.ram := b.same fun d hd => same _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (by
      simp only [backC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [turnStack]))))
    refine (way (List.all_eq_true.1 own_back k hk) h1 (b1.app post.right)).mono ?_
    rintro c2 ⟨h2, t2, kept, s⟩
    have w2 : Has (offC k) c2.p.ram ∨ Has (deadC k) c2.p.ram := (q l' hl' _ post.left).imp
      (fun h => h.same fun d hd => kept _ (mem_ofs (ks := [0, 1]) (l := fun k => (offC k).map (·.1)) (m := fun _ => ownAll.held) (by native_decide) hk (List.mem_map_of_mem hd)))
      (fun h => h.same fun d hd => kept _ (mem_ofs (ks := [0, 1]) (l := fun k => (deadC k).map (·.1)) (m := fun _ => ownAll.held) (by native_decide) hk (List.mem_map_of_mem hd)))
    exact ⟨h2, Has.unsort (l := turnC k) t2 (turn_plain1 hk), w2.elim .off .dead, fun a ha => (kept a (mem_ofs (ks := [0, 1])
      (l := fun k => keeps ++ (looks ++ wholeOf (1 - k))) (m := fun _ => ownAll.held) (by native_decide) hk ha)).trans (same a (mem_ofs (ks := [0, 1])
      (l := fun k => keeps ++ (looks ++ wholeOf (1 - k))) (m := fun k => keeps ++ (8 :: turnStack ++ looks ++ wholeOf (1 - k))) (by native_decide) hk ha)),
      fun a ha => (s a ha).trans (same a (mem_ofs (ks := [0, 1]) (l := fun _ => saved) (m := fun k => keeps ++ (8 :: turnStack ++ looks ++ wholeOf (1 - k)))
        (by native_decide) hk ha))⟩
  have hr := List.all_eq_true.1 own_rest k hk
  simp only [Bool.and_eq_true] at hr
  rcases w with w | w | ⟨w, p⟩
  · exact go hr.1 w (by simp only [List.forall_mem_singleton]; exact fun _ => .inl)
  · exact go hr.2 w (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨fun _ => .inl, fun _ => .inr⟩)
  · exact move_by hk hn h b t w p

/-! ## What the enemies are asked for -/

/-- While `G` holds, and with at most `N` movements, no enemy does anything to him. -/
structure Quiet (G : Ram → Prop) (N : Nat) : Prop where
  stable : ∀ {r r' : Ram}, (∀ a ∈ keeps, r' a = r a) → G r → G r'
  /-- A live goomba's turn from `$C8E0` to behind the collision. -/
  live : ∀ {k : Foe}, k ∈ ([0, 1] : List Foe) → ∀ {n m : Nat} {c : Plan.Core}, n ≤ N → Here 0xC8E0 0xF7 (.set [k.x]) c → Has backC c.p.ram →
    Has (turnC k) c.p.ram → Has (liveC k) c.p.ram → Strolled n c.p.ram k → Walker m c.p.ram (1 - k) → G c.p.ram → Thru late.spec V c
      (TurnBy 0xC8FA 0xF7 k (turnStack ++ looks ++ placeOf k) (fun r => Has (offC k) r ∨ Has (deadC k) r ∨ Has (liveC k) r) c.p.ram)
  /-- A defeated one's whole turn. -/
  dead : ∀ {k : Foe}, k ∈ ([0, 1] : List Foe) → ∀ {m : Nat} {c : Plan.Core}, Here 0xAF05 0xF9 (.set [k.x]) c →
    Has (turnC k) c.p.ram → Has (deadC k) c.p.ram → Walker m c.p.ram (1 - k) → G c.p.ram → Thru late.spec V c
      (TurnBy 0xAF08 0xF9 k (bodyStack ++ looks) (fun r => Has (offC k) r ∨ Has (deadC k) r) c.p.ram)

/-- **The turn of slot 0 or 1.** -/
theorem turn_by {G : Ram → Prop} {N : Nat} (Q : Quiet G N) {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {n m : Nat} (hn : n ≤ N) (hN : N ≤ 5000) {c : Plan.Core}
    (h : Here 0xAF05 0xF9 (.set [k.x]) c) (t : Has (turnC k) c.p.ram) (w : Walker n c.p.ram k) (o : Walker m c.p.ram (1 - k)) (g : G c.p.ram) :
    Thru late.spec V c (TurnBy 0xAF08 0xF9 k (saved ++ looks) (fun r => Walker (n + 1) r k ∧ Walker m r (1 - k)) c.p.ram) := by
  have still {q : Cells} (hq : q ∈ [offC k, flagC k]) (w : Has q c.p.ram) (f : ∀ r, Has q r → Walker (n + 1) r k) :
      Thru late.spec V c (TurnBy 0xAF08 0xF9 k (saved ++ looks) (fun r => Walker (n + 1) r k ∧ Walker m r (1 - k)) c.p.ram) := by
    refine (still_by ((by decide : ∀ k ∈ ([0, 1] : List Foe), k ∈ ([0, 1, 2, 3, 4] : List Foe)) k hk) hq h t w).mono ?_
    rintro c' ⟨h', t', w', same⟩
    have sub {l : Foe → List UInt16} (hl : (([0, 1] : List Foe).all fun k => (l k).all fun a =>
        (keeps ++ (bodyStack ++ (if k = 0 then [] else wholeOf 0) ++ (if k = 1 then [] else wholeOf 1) ++ looksBut k)).contains a) = true) :
        ∀ a ∈ l k, c'.p.ram a = c.p.ram a := fun a ha => same a (mem_ofs (m := fun k =>
          keeps ++ (bodyStack ++ (if k = 0 then [] else wholeOf 0) ++ (if k = 1 then [] else wholeOf 1) ++ looksBut k)) hl hk ha)
    have ot : ∀ m, Walker m c.p.ram (1 - k) → Walker m c'.p.ram (1 - k) := fun m o => o.same (sub (l := fun k => wholeOf (1 - k)) (by native_decide))
    exact ⟨h', t', ⟨f _ w', ot _ o⟩, sub (l := fun _ => keeps) (by native_decide), sub (l := fun _ => saved ++ looks) (by native_decide), ot⟩
  cases w with
  | off w => exact still List.mem_cons_self w fun _ => .off
  | flag w => exact still (List.mem_cons_of_mem _ List.mem_cons_self) w fun _ => .flag
  | dead w => exact (Q.dead hk h t w o g).mono fun c' T => ⟨T.here, T.tl, ⟨T.cls.elim .off .dead, T.other _ o⟩, T.own,
      fun a ha => T.kept a ((List.mem_append.1 ha).elim (fun h => List.mem_append_left _ (saved_stack h)) (List.mem_append_right _)), T.other⟩
  | live w p =>
    refine Thru.bind (Q := fun c' => Here 0xC8E0 0xF7 (.set [k.x]) c' ∧ Has backC c'.p.ram ∧ Has (turnC k) c'.p.ram ∧
      (∀ a ∈ ownAll.held, c'.p.ram a = c.p.ram a) ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a) ((way (List.all_eq_true.1 own_in k hk) h (w.app t)).mono ?_) ?_
    · rintro c' ⟨h', t', kept, s⟩
      have t' := Has.unsort (l := backC ++ turnC k) t' (turn_plain2 hk)
      exact ⟨h', t'.left, t'.right, kept, s⟩
    rintro c1 ⟨h1, b1, t1, kept, s1⟩
    have k1 {l : Foe → List UInt16} (hl : (([0, 1] : List Foe).all fun k => (l k).all fun a => ownAll.held.contains a) = true) :
        ∀ a ∈ l k, c1.p.ram a = c.p.ram a := fun a ha => kept a (mem_ofs (m := fun _ => ownAll.held) hl hk ha)
    have e1 : ∀ a ∈ keeps, c1.p.ram a = c.p.ram a := k1 (l := fun _ => keeps) (by native_decide)
    have w1 : Has (liveC k) c1.p.ram := w.same fun d hd => k1 (l := fun k => (liveC k).map (·.1)) (by native_decide) _ (List.mem_map_of_mem hd)
    have p1 : Strolled n c1.p.ram k := p.same (k1 (l := placeOf) (by native_decide))
    have o1 {m : Nat} (o : Walker m c.p.ram (1 - k)) : Walker m c1.p.ram (1 - k) := o.same (k1 (l := fun k => wholeOf (1 - k)) (by native_decide))
    refine (Q.live hk hn h1 b1 t1 w1 p1 (o1 o) (Q.stable e1 g)).bind fun c2 T => ?_
    have t2 {l : Foe → List UInt16} (hl : (([0, 1] : List Foe).all fun k => (l k).all fun a => (turnStack ++ looks ++ placeOf k).contains a) = true) :
        ∀ a ∈ l k, c2.p.ram a = c1.p.ram a := fun a ha => T.kept a (mem_ofs (m := fun k => turnStack ++ looks ++ placeOf k) hl hk ha)
    refine (rest_by hk (Nat.le_trans hn hN) T.here (b1.same fun d hd => t2 (l := fun _ => backC.map (·.1)) (by native_decide) _ (List.mem_map_of_mem hd)) T.tl
      (T.cls.imp_right (·.imp_right fun l => ⟨l, p1.same (t2 (l := placeOf) (by native_decide))⟩))).mono ?_
    rintro c3 ⟨h3, t3, w3, kept3, s3⟩
    have ot : ∀ m, Walker m c.p.ram (1 - k) → Walker m c3.p.ram (1 - k) := fun m o => (T.other m (o1 o)).same fun a ha =>
      kept3 a (List.mem_append_right _ (List.mem_append_right _ ha))
    refine ⟨h3, t3, ⟨w3, ot _ o⟩, fun a ha => ((kept3 a (List.mem_append_left _ ha)).trans (T.own a ha)).trans (e1 a ha), fun a ha => ?_, ot⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact ((s3 a ha).trans (t2 (l := fun _ => saved) (by native_decide) a ha)).trans (s1 a ha)
    · exact ((kept3 a (List.mem_append_right _ (List.mem_append_left _ ha))).trans (t2 (l := fun _ => looks) (by native_decide) a ha)).trans
        (k1 (l := fun _ => looks) (by native_decide) a ha)

/-! ## All six -/

theorem next_by {k : Foe} (hk : k ∈ ([0, 1, 2, 3, 4] : List Foe)) {n0 n1 : Nat} {c : Plan.Core} {r : Ram}
    (g : GoesBy 0xAF08 (.set [k.x]) (turnC k) n0 n1 r c) : Thru late.spec V c (GoesBy 0xAF05 (.set [(k + 1).x]) (turnC (k + 1)) n0 n1 r) := by
  refine (way (l := [] ++ turnC k) (l' := [] ++ turnC (k + 1)) (List.all_eq_true.1 own_next k hk) g.here g.tl).mono ?_
  rintro c' ⟨h', t', kept, s⟩
  exact ⟨⟨h', Has.unsort (l := turnC (k + 1)) t' (List.all_eq_true.1 turns_plain (k + 1) ((by decide : ∀ k : Foe, k + 1 ∈ ([0, 1, 2, 3, 4, 5] : List Foe)) k)),
    g.herd.same fun a ha => kept a (List.mem_append_right _ ha), fun a ha => (s a ha).trans (g.same a ha)⟩,
    fun a ha => (kept a (List.mem_append_left _ ha)).trans (g.own a ha), fun a ha => (kept a (mem_of (by native_decide) ha)).trans (g.five a ha)⟩

theorem still_run_by {k : Foe} (hk : k ∈ ([2, 3, 4] : List Foe)) {n0 n1 : Nat} {c : Plan.Core} {r : Ram}
    (g : GoesBy 0xAF05 (.set [k.x]) (turnC k) n0 n1 r c) : Thru late.spec V c (GoesBy 0xAF08 (.set [k.x]) (turnC k) n0 n1 r) := by
  have go {q : Cells} (hq : q ∈ [offC k, flagC k]) (w : Has q c.p.ram) (f : ∀ r', Has q r' → Has (offC k) r' ∨ Has (flagC k) r') :
      Thru late.spec V c (GoesBy 0xAF08 (.set [k.x]) (turnC k) n0 n1 r) := by
    refine (still_by ((by decide : ∀ k ∈ ([2, 3, 4] : List Foe), k ∈ ([0, 1, 2, 3, 4] : List Foe)) k hk) hq g.here g.tl w).mono ?_
    rintro c' ⟨h', t', w', same⟩
    have sub {l : Foe → List UInt16} (hl : (([2, 3, 4] : List Foe).all fun k => (l k).all fun a =>
        (keeps ++ (bodyStack ++ (if k = 0 then [] else wholeOf 0) ++ (if k = 1 then [] else wholeOf 1) ++ looksBut k)).contains a) = true) :
        ∀ a ∈ l k, c'.p.ram a = c.p.ram a := fun a ha => same a (mem_ofs (m := fun k =>
          keeps ++ (bodyStack ++ (if k = 0 then [] else wholeOf 0) ++ (if k = 1 then [] else wholeOf 1) ++ looksBut k)) hl hk ha)
    have five := sub (l := fun _ => lookOf 5) (by native_decide)
    refine ⟨⟨h', t', ⟨g.herd.zero.same (sub (l := fun _ => wholeOf 0) (by native_decide)), g.herd.one.same (sub (l := fun _ => wholeOf 1) (by native_decide)),
      fun j hj => ?_, ?_⟩, fun a ha => (sub (l := fun _ => saved) (by native_decide) a ha).trans (g.same a ha)⟩,
      fun a ha => (sub (l := fun _ => keeps) (by native_decide) a ha).trans (g.own a ha), fun a ha => (five a ha).trans (g.five a ha)⟩
    · by_cases e : j = k
      · subst e; exact f _ w'
      · have m : ∀ a ∈ lookOf j, a ∈ looksBut k := by
          have := List.all_eq_true.1 (List.all_eq_true.1 (by native_decide : ([2, 3, 4] : List Foe).all (fun k => ([2, 3, 4] : List Foe).all fun j =>
            j == k || (lookOf j).all fun a => (looksBut k).contains a) = true) k hk) j hj
          simpa [e] using this
        have m : ∀ a ∈ lookOf j, c'.p.ram a = c.p.ram a := fun a ha => same a (List.mem_append_right _ (List.mem_append_right _ (m a ha)))
        exact (g.herd.rest j hj).imp (fun h => h.same fun d hd => m _ (by rw [List.mem_singleton.1 hd]; simp [lookOf]))
          (fun h => h.same fun d hd => m _ (by simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [lookOf]))
    · exact g.herd.six.imp (fun h => h.same fun d hd => five _ (by rw [List.mem_singleton.1 hd]; decide))
        (fun h => h.same fun d hd => five _ (by rw [List.mem_singleton.1 hd]; decide))
  rcases g.herd.rest k hk with w | w
  · exact go List.mem_cons_self w fun _ => .inl
  · exact go (List.mem_cons_of_mem _ List.mem_cons_self) w fun _ => .inr

/-- No power-up in the sixth slot, or he holds the pole. -/
def NoPower (r : Ram) : Prop := r 0x14 = 0 ∨ r 0x1B ≠ 0x2E ∨ r 0x0E = 4

theorem six_by {n0 n1 : Nat} {c : Plan.Core} {r : Ram} (np : NoPower r) (g : GoesBy 0xAF05 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r c) :
    Thru late.spec V c fun c' => Goes 0xAF08 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r c' ∧ ∀ a ∈ keeps, c'.p.ram a = r a := by
  have go {pre : Cells} {posts : List Cells} (hp : stepOk (turnR [5]) 5 0xAF05 0xAF08 0xF9 (bodyStack ++ wholeOf 0 ++ wholeOf 1 ++ looksBut 5) pre posts = true)
      (hv : Has pre c.p.ram) (q : ∀ l ∈ posts, ∀ r', Has l r' → Has (offC 5) r' ∨ Has itemK r') :
      Thru late.spec V c fun c' => Goes 0xAF08 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r c' ∧ ∀ a ∈ keeps, c'.p.ram a = r a := by
    refine (across hp (by native_decide) (List.mem_singleton.2 rfl) g.here (hv.app g.tl).sort).mono ?_
    rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    have m {l : List UInt16} (hl : (l.all fun a => (keeps ++ (bodyStack ++ wholeOf 0 ++ wholeOf 1 ++ looksBut 5)).contains a) = true) :
      ∀ a ∈ l, c'.p.ram a = c.p.ram a := fun a ha => same a (mem_of hl ha)
    refine ⟨⟨h', post.right, ⟨g.herd.zero.same (m (by native_decide)), g.herd.one.same (m (by native_decide)), fun j hj => ?_, q l' hl' _ post.left⟩,
      fun a ha => (m (l := saved) (by native_decide) a ha).trans (g.same a ha)⟩, fun a ha => (m (l := keeps) (by native_decide) a ha).trans (g.own a ha)⟩
    have m : ∀ a ∈ lookOf j, c'.p.ram a = c.p.ram a := fun a ha => same a (mem_ofs (ks := [2, 3, 4]) (l := lookOf)
      (m := fun _ => keeps ++ (bodyStack ++ wholeOf 0 ++ wholeOf 1 ++ looksBut 5)) (by native_decide) hj ha)
    exact (g.herd.rest j hj).imp (fun h => h.same fun d hd => m _ (by rw [List.mem_singleton.1 hd]; simp [lookOf]))
      (fun h => h.same fun d hd => m _ (by simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [lookOf]))
  have ok (q : Cells) (hq : q ∈ [offC 5, itemC 0x30, itemC 0x31]) := List.all_eq_true.1 own_six q hq
  by_cases w : Has (offC 5) c.p.ram
  · exact go (ok _ List.mem_cons_self) w (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨fun _ => .inl, fun _ => .inl⟩)
  · have on := six_on g.here.mem w
    have k : (VS.set [0x2E, 0x30, 0x31]).mem (c.p.ram 0x1B) = true := (g.herd.six.resolve_left w) (0x1B, _) (by simp [itemK])
    have it (v : UInt8) (e : c.p.ram 0x1B = v) : Has (itemC v) c.p.ram := fun d hd => by
      simp only [itemC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact on
      · simp [VS.mem, e]
    have q (v : UInt8) (hv : v ∈ ([0x2E, 0x30, 0x31] : List UInt8)) : ∀ l ∈ [offC 5, itemC v], ∀ r', Has l r' → Has (offC 5) r' ∨ Has itemK r' := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨fun _ => .inl, fun r' h => .inr fun d hd => ?_⟩
      rw [List.mem_singleton.1 hd]
      have : r' 0x1B = v := by simpa [VS.mem] using h (0x1B, .set [v]) (by simp [itemC])
      show (VS.set [0x2E, 0x30, 0x31]).mem (r' 0x1B) = true
      rw [this]; simpa [VS.mem] using hv
    simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with k | k | k
    · have e : c.p.ram 0x0E = 4 := by
        rcases np with e | e | e
        · exact absurd (fun d hd => by rw [List.mem_singleton.1 hd]; show (VS.set [0]).mem (c.p.ram 0x14) = true; rw [g.five 0x14 (by decide), e]; rfl) w
        · exact absurd ((g.five 0x1B (by decide)).symm.trans k) e
        · exact (g.own 0x0E (by native_decide)).trans e
      exact go grip_six (Has.app (fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, e]) (it 0x2E k)) (q 0x2E (by decide))
    · exact go (ok _ (by simp)) (it 0x30 k) (q 0x30 (by decide))
    · exact go (ok _ (by simp)) (it 0x31 k) (q 0x31 (by decide))

/-- **The fireballs and the six turns leave him alone**, and the slots are as `slots_run` says. -/
theorem slots_by {G : Ram → Prop} {N : Nat} (Q : Quiet G N) (hN : N ≤ 5000) {n0 n1 : Nat} (h0 : n0 ≤ N) (h1 : n1 ≤ N) {c : Plan.Core}
    (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (H : Herd n0 n1 c.p.ram) (g : G c.p.ram) (np : NoPower c.p.ram) :
    Thru late.spec V c fun c' => Goes 0xAF08 (.set [(5 : Foe).x]) (turnC 5) (n0 + 1) (n1 + 1) c.p.ram c' ∧ ∀ a ∈ keeps, c'.p.ram a = c.p.ram a := by
  refine (fire_by h b H).bind fun c1 g1 => ?_
  refine Thru.bind (Q := GoesBy 0xAF05 (.set [(0 : Foe).x]) (turnC 0) n0 n1 c.p.ram) ?_ fun c2 g2 => ?_
  · refine (way (l := bodyC) (l' := [] ++ turnC 0) own_first g1.here g1.tl).mono ?_
    rintro c' ⟨h', t', kept, s⟩
    exact ⟨⟨h', Has.unsort (l := turnC 0) t' mid_plain, g1.herd.same fun a ha => kept a (List.mem_append_right _ ha), fun a ha => (s a ha).trans (g1.same a ha)⟩,
      fun a ha => (kept a (List.mem_append_left _ ha)).trans (g1.own a ha), fun a ha => (kept a (mem_of (by native_decide) ha)).trans (g1.five a ha)⟩
  refine Thru.bind (Q := GoesBy 0xAF08 (.set [(0 : Foe).x]) (turnC 0) (n0 + 1) n1 c.p.ram) ((turn_by Q (k := 0) (by decide) h0 hN g2.here g2.tl g2.herd.zero
    g2.herd.one (Q.stable g2.own g)).mono fun c' T => ⟨⟨T.here, T.tl, g2.herd.looks (fun a ha => T.kept a (List.mem_append_right _ ha)) T.cls.1 T.cls.2,
      fun a ha => (T.kept a (List.mem_append_left _ ha)).trans (g2.same a ha)⟩, fun a ha => (T.own a ha).trans (g2.own a ha),
      fun a ha => (T.kept a (List.mem_append_right _ (mem_of (by native_decide) ha))).trans (g2.five a ha)⟩) fun c3 g3 => ?_
  refine (next_by (k := 0) (by decide) g3).bind fun c4 g4 => ?_
  refine Thru.bind (Q := GoesBy 0xAF08 (.set [(1 : Foe).x]) (turnC 1) (n0 + 1) (n1 + 1) c.p.ram) ((turn_by Q (k := 1) (by decide) h1 hN g4.here g4.tl g4.herd.one
    g4.herd.zero (Q.stable g4.own g)).mono fun c' T => ⟨⟨T.here, T.tl, g4.herd.looks (fun a ha => T.kept a (List.mem_append_right _ ha)) T.cls.2 T.cls.1,
      fun a ha => (T.kept a (List.mem_append_left _ ha)).trans (g4.same a ha)⟩, fun a ha => (T.own a ha).trans (g4.own a ha),
      fun a ha => (T.kept a (List.mem_append_right _ (mem_of (by native_decide) ha))).trans (g4.five a ha)⟩) fun c5 g5 => ?_
  refine (next_by (k := 1) (by decide) g5).bind fun c6 g6 => ?_
  refine (still_run_by (k := 2) (by decide) g6).bind fun c7 g7 => ?_
  refine (next_by (k := 2) (by decide) g7).bind fun c8 g8 => ?_
  refine (still_run_by (k := 3) (by decide) g8).bind fun c9 g9 => ?_
  refine (next_by (k := 3) (by decide) g9).bind fun c10 g10 => ?_
  refine (still_run_by (k := 4) (by decide) g10).bind fun c11 g11 => ?_
  exact (next_by (k := 4) (by decide) g11).bind fun c12 g12 => six_by np g12

#print axioms slots_by
end Smb.Level.Surface
