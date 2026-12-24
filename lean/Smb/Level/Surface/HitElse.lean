import Smb.Level.Surface.HitEnd
import Smb.Level.Surface.HitElseB

/-!
# The second half of a frame when he is in a pipe, on the pole or lost

`half_else`: from `$AEF6` with `$0E` 3, 4 or 6 to `$8178`: the slots go on as in `half_any`, and `$0E` is not 8 behind it.
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Falling (Downed)

/-- `$0E` is 3, 4, 5 or 6. -/
def Else (r : Ram) : Prop := elseV.mem (r 0x0E) = true
/-- So, or out of control: a hammer hurts him all the same. -/
def Loose (r : Ram) : Prop := Else r ∨ Out r
theorem Else.of {r r' : Ram} (h : Else r) (e : r' 0x0E = r 0x0E) : Else r' := by unfold Else; rw [e]; exact h
theorem Else.has {r : Ram} (h : Else r) : Has elseC r := fun d hd => by rw [List.mem_singleton.1 hd]; exact h
theorem Loose.same {r r' : Ram} (h : Loose r) (e : r' 0x0E = r 0x0E) : Loose r' := h.imp (·.of e) (·.of (.inl e))
theorem Loose.ne {r : Ram} (h : Loose r) : r 0x0E ≠ 8 := h.elim (fun h e => by unfold Else at h; rw [e] at h; revert h; decide) Out.ne
theorem Loose.keep {x y : Ram} (h : Loose x) (e : ∀ a ∈ his ++ foes, y a = x a) : Loose y := h.same (e _ (by native_decide))

/-! ## The turns -/

theorem else_live1_all (q : Cls) : ∃ hints, elseLive1 hints q = true := by
  cases q
  · exact ⟨_, List.all_eq_true.1 else_live1 _ (by simp)⟩
  · exact ⟨_, List.all_eq_true.1 else_live1 _ (by simp)⟩
  · exact ⟨_, List.all_eq_true.1 else_live1 _ (by simp)⟩
  · exact ⟨_, else_live1_live⟩

theorem else_live {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {n m : Nat} (hn : n ≤ 5000) {c : Plan.Core} (h : Here 0xC8E0 0xF7 (.set [k.x]) c)
    (t : Has (missTail k) c.p.ram) (w : Has (liveC k) c.p.ram) (p : Strolled n c.p.ram k) (o : Walker m c.p.ram (1 - k)) (z : Else c.p.ram) :
    Thru late.spec V c (Turned k n c.p.ram) := by
  have hk' := hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
  rcases hk' with rfl | rfl
  · refine (across else_live0 (by native_decide) (List.mem_singleton.2 rfl) h ((z.has.app w).app t.right).sort).bind ?_
    rintro c2 ⟨h2, ⟨l1, hl1, post⟩, same⟩
    obtain ⟨l2, hl2, rfl⟩ := List.mem_map.1 hl1
    have s {l : List UInt16} (hs : (l.all fun a => (his ++ (turnStack ++ placeOf 0 ++ looks ++ wholeOf 1)).contains a) = true) : ∀ a ∈ l, c2.p.ram a = c.p.ram a :=
      fun a ha => same a (mem_of hs ha)
    refine rest_turn hk hn h2 ((t.left.same fun d hd => s (l := backC.map (·.1)) (by native_decide) _ (List.mem_map_of_mem hd)).app post.right) (s (by native_decide))
      (fun _ => s (by native_decide)) (fun _ w => Walker.same (k := 1) w (s (by native_decide))) ?_ (p.same (s (by native_decide))) (.inr (s (by native_decide)))
    have pl := post.left
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl2
    rcases hl2 with rfl | rfl | rfl
    · exact .inl pl
    · exact .inr (.inr pl)
    · exact .inr (.inl pl)
  · obtain ⟨q, zc⟩ := Walker.cls (k := 0) o
    obtain ⟨hints, hp⟩ := else_live1_all q
    refine (across hp (by native_decide) (List.mem_singleton.2 rfl) h (((z.has.app w).app zc).app t.right).sort).bind ?_
    rintro c2 ⟨h2, ⟨l1, hl1, post⟩, same⟩
    obtain ⟨l2, hl2, rfl⟩ := List.mem_map.1 hl1
    have s {l : List UInt16} (hs : (l.all fun a => (his ++ (turnStack ++ looks ++ lookOf 0 ++ placeOf 0 ++ placeOf 1)).contains a) = true) : ∀ a ∈ l, c2.p.ram a = c.p.ram a :=
      fun a ha => same a (mem_of hs ha)
    have go {x : Cells} (hx : Has (x ++ q.cells 0) c2.p.ram) (cl : Has x c2.p.ram → Has (offC 1) c2.p.ram ∨ Has (deadC 1) c2.p.ram ∨ Has (liveC 1) c2.p.ram) :
        Thru late.spec V c2 (Turned 1 n c.p.ram) :=
      rest_turn hk hn h2 ((t.left.same fun d hd => s (l := backC.map (·.1)) (by native_decide) _ (List.mem_map_of_mem hd)).app post.right) (s (by native_decide))
        (fun e => absurd e (by decide)) (fun _ w => Walker.like (k := 0) w (s (by native_decide)) zc hx.right id) (cl hx.left) (p.same (s (by native_decide)))
        (.inr (s (by native_decide)))
    have pl := post.left
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl2
    rcases hl2 with rfl | rfl | rfl
    · exact go pl .inl
    · exact go pl fun h => .inr (.inr h)
    · exact go pl fun h => .inr (.inl h)

/-- **The turn of slot 0 or 1.** -/
theorem turn_else {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {n m : Nat} (hn : n ≤ 5000) {c : Plan.Core} (h : Here 0xAF05 0xF9 (.set [k.x]) c)
    (t : Has (turnC k) c.p.ram) (w : Walker n c.p.ram k) (o : Walker m c.p.ram (1 - k)) (z : Else c.p.ram) :
    Thru late.spec V c (Turned k n c.p.ram) := by
  cases w with
  | off w => exact still_turn hk List.mem_cons_self h t w fun _ => .off
  | flag w => exact still_turn hk (List.mem_cons_of_mem _ List.mem_cons_self) h t w fun _ => .flag
  | dead w => exact dead_turn hk (fun _ => else_dead0) (fun _ => (fun q => List.all_eq_true.1 else_dead1 q q.mem_all)) h t w o z.has
  | live w p =>
    refine (into hk h t w).bind fun c1 ⟨h1, t1, e1, s1⟩ => ?_
    have k1 {l : Foe → List UInt16} (hl : (([0, 1] : List Foe).all fun k => (l k).all fun a => ownAll.held.contains a) = true) :
        ∀ a ∈ l k, c1.p.ram a = c.p.ram a := fun a ha => e1 a (mem_ofs (m := fun _ => ownAll.held) hl hk ha)
    exact (else_live hk hn h1 t1 (w.same fun d hd => k1 (l := fun k => (liveC k).map (·.1)) (by native_decide) _ (List.mem_map_of_mem hd))
      (p.same (k1 (l := placeOf) (by native_decide))) (o.same (k1 (l := fun k => wholeOf (1 - k)) (by native_decide)))
      (z.of (k1 (l := fun _ => his) (by native_decide) _ (by decide)))).mono fun c' T => T.since hk e1 s1

theorem turn_loose {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {n m : Nat} (hn : n ≤ 5000) {c : Plan.Core} (h : Here 0xAF05 0xF9 (.set [k.x]) c)
    (t : Has (turnC k) c.p.ram) (w : Walker n c.p.ram k) (o : Walker m c.p.ram (1 - k)) (z : Loose c.p.ram) :
    Thru late.spec V c fun c' => Turned k n c.p.ram c' ∧ Loose c'.p.ram := by
  refine Thru.mono (Q := Turned k n c.p.ram) (z.elim (turn_else hk hn h t w o) (turn_out hk hn h t w o)) fun c' T => ⟨T, ?_⟩
  rcases T.fate with f | f | ⟨_, s, _⟩
  · exact .inr f
  · exact z.same (f _ (by decide))
  · exact z.same (s.1 _ (by decide))

variable {n0 n1 : Nat} {r : Ram} {c : Plan.Core}

theorem six_loose (g : With Loose 0xAF05 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r c) : Thru late.spec V c (With Loose 0xAF08 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r) := by
  have go {pre : Cells} {posts : List Cells} (hp : stepOk (turnR [5]) 5 0xAF05 0xAF08 0xF9 sixKept pre posts = true)
      (hv : Has pre c.p.ram) (q : ∀ l ∈ posts, ∀ r', Has l r' → Has (offC 5) r' ∨ Has itemK r') :
      Thru late.spec V c (With Loose 0xAF08 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r) := by
    refine (across hp (by native_decide) (List.mem_singleton.2 rfl) g.here (hv.app g.tl).sort).mono ?_
    rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact ⟨six_goes g.toGoes h' post.right (q l' hl' _ post.left) fun a ha => same a (List.mem_append_right _ ha), g.him.same (same _ (by native_decide))⟩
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
      exact ⟨fun _ => .inl, fun _ h => .inr (item_of hv h)⟩
    simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with k | k | k
    · exact g.him.elim (fun e => go else_six (e.has.app (it 0x2E k)) (q 0x2E (by decide))) fun o => go out_six (o.has.app (it 0x2E k)) (q 0x2E (by decide))
    · exact go (ok _ (by simp)) (it 0x30 k) (q 0x30 (by decide))
    · exact go (ok _ (by simp)) (it 0x31 k) (q 0x31 (by decide))

theorem slots_else (h0 : n0 ≤ 5000) (h1 : n1 ≤ 5000) (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (H : Herd n0 n1 c.p.ram) (z : Else c.p.ram) :
    Thru late.spec V c (With Loose 0xAF08 (.set [(5 : Foe).x]) (turnC 5) (n0 + 1) (n1 + 1) c.p.ram) := by
  refine (Surface.fire_by h b H).bind fun c1 g1 => ?_
  have z1 : Loose c1.p.ram := .inl (z.of (g1.own _ (by native_decide)))
  refine Thru.bind (Q := With Loose 0xAF05 (.set [(0 : Foe).x]) (turnC 0) n0 n1 c.p.ram) ?_ fun c2 g2 => ?_
  · refine (way (l := bodyC) (l' := [] ++ turnC 0) own_first g1.here g1.tl).mono ?_
    rintro c' ⟨h', t', kept, s⟩
    exact ⟨⟨h', Has.unsort (l := turnC 0) t' mid_plain, g1.herd.same fun a ha => kept a (List.mem_append_right _ ha), fun a ha => (s a ha).trans (g1.same a ha)⟩,
      z1.same (kept _ (by native_decide))⟩
  refine ((turn_loose (k := 0) (by decide) h0 g2.here g2.tl g2.herd.zero g2.herd.one g2.him).mono fun c' T =>
    (⟨Goes.turned0 g2.toGoes T.1, T.2⟩ : With Loose _ _ _ (n0 + 1) n1 c.p.ram c')).bind fun c3 g3 => ?_
  refine (next_go Loose.keep (k := 0) (by decide) g3).bind fun c4 g4 => ?_
  refine ((turn_loose (k := 1) (by decide) h1 g4.here g4.tl g4.herd.one g4.herd.zero g4.him).mono fun c' T =>
    (⟨Goes.turned1 g4.toGoes T.1, T.2⟩ : With Loose _ _ _ (n0 + 1) (n1 + 1) c.p.ram c')).bind fun c5 g5 => ?_
  refine (next_go Loose.keep (k := 1) (by decide) g5).bind fun c6 g6 => ?_
  refine (still_go Loose.keep (k := 2) (by decide) g6).bind fun c7 g7 => ?_
  refine (next_go Loose.keep (k := 2) (by decide) g7).bind fun c8 g8 => ?_
  refine (still_go Loose.keep (k := 3) (by decide) g8).bind fun c9 g9 => ?_
  refine (next_go Loose.keep (k := 3) (by decide) g9).bind fun c10 g10 => ?_
  refine (still_go Loose.keep (k := 4) (by decide) g10).bind fun c11 g11 => ?_
  exact (next_go Loose.keep (k := 4) (by decide) g11).bind fun c12 g12 => six_loose g12

/-! ## The tail -/

/-- A piece that keeps `$0E` and the slots. -/
theorem Loose.piece {pc e : UInt16} {x : VS} {tl l : Cells} {m : List UInt16} (g : With Loose pc x tl n0 n1 r c)
    (hp : Surface.pieceOk lightR pc e x .top m l bodyC = true) (hm : ((0x0E :: allKept.held).all fun a => m.contains a) = true) (h : Has l c.p.ram) :
    Thru late.spec V c (With Loose e .top bodyC n0 n1 r) :=
  (Surface.piece hp bodyC_plain g.here h).mono fun _ ⟨h', t, k, s⟩ => ⟨⟨h', t, g.herd.same fun a ha => k a (mem_of hm (List.mem_cons_of_mem _ ha)),
    fun a ha => (s a ha).trans (g.same a ha)⟩, g.him.same (k _ (mem_of hm List.mem_cons_self))⟩

theorem Loose.flag (g : With Loose 0xAF32 .top bodyC n0 n1 r c) : Thru late.spec V c (With Loose 0xAF35 .top bodyC n0 n1 r) := by
  rcases g.him with e | o
  · exact (Surface.piece else_flag (by native_decide) g.here (g.tl.app e.has)).mono fun _ ⟨h', t, k, s⟩ => ⟨⟨h', t.left, g.herd.same k,
      fun a ha => (s a ha).trans (g.same a ha)⟩, .inl (t.right (0x0E, elseV) (List.mem_singleton.2 rfl))⟩
  · exact Loose.piece g out_flag (by native_decide) (g.tl.app o.has)

theorem Loose.misc (g : With Loose 0xAF29 .top bodyC n0 n1 r c) : Thru late.spec V c (With Loose 0xAF2C .top bodyC n0 n1 r) := by
  obtain ⟨l, hl, hs, soft⟩ := state_soft g.herd.zero
  have go {m : Follow} {pre : Cells} (hp : miscOk m l pre = true) (h : Has pre c.p.ram) (hm : ∀ x y, m.Still x y → Softly allBut0 l x y)
      (f : ∀ y, m.Still c.p.ram y → Out y ∨ ∀ a ∈ his, y a = c.p.ram a) : Thru late.spec V c (With Loose 0xAF2C .top bodyC n0 n1 r) := by
    refine (Area.trip late_limits (Area.routine late_loader) (hammers l) _ _ _ _ hp (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (g.here.fit ((h.app hs).app g.tl).sort)
      (Needs2.trivial (fun j hj r => by
        simp only [hammers, hammer, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;> exact True.intro) _)).mono ?_
    intro c' T
    cases T with
    | done _ _ _ _ _ t => exact (t.not_whole fun s hs e => by rw [(hammers_soft hl s hs).1] at e; cases e).elim
    | fit b eq box same t =>
      obtain rfl := Option.some.inj eq
      obtain ⟨y, hy, ft⟩ := box
      obtain rfl := List.mem_singleton.1 hy
      obtain ⟨h1, h2⟩ := Here.of_fit ft
      have key : Softly allBut0 l c.p.ram c'.p.ram ∧ (Out c'.p.ram ∨ ∀ a ∈ his, c'.p.ram a = c.p.ram a) := by
        rcases soft_trip (hammers_soft hl) hm t with s | ⟨o, s⟩
        · exact ⟨hm _ _ s, f _ s⟩
        · exact ⟨s, .inl o⟩
      obtain ⟨sf, fate⟩ := key
      obtain ⟨w0, d0⟩ := soft _ sf
      have o1 : ∀ a ∈ wholeOf 1, c'.p.ram a = c.p.ram a := fun a ha => sf.1 a (mem_of (by native_decide) ha)
      exact ⟨⟨h1, h2.unsort ctrl_plain, g.herd.looks (fun a ha => sf.1 a (mem_of (by native_decide) ha)) w0 (g.herd.one.same o1), fun a ha => (same a ha).trans (g.same a ha)⟩,
        fate.elim .inr fun e => g.him.same (e _ (by decide))⟩
  rcases g.him with e | o
  · exact go (List.all_eq_true.1 else_misc l hl) e.has (fun x y s => ⟨fun a ha => s.1 a (List.mem_append_right _ ha), fun d hd => s.2 d (List.mem_append_right _ hd)⟩)
      fun y s => before_his s
  · exact go (List.all_eq_true.1 out_misc l hl) o.has (fun x y s => ⟨s.1, fun d hd => s.2 d (List.mem_append_right _ hd)⟩)
      fun y s => .inl (o.of (s.2 (0x0E, outV) (List.mem_append_left _ (List.mem_singleton.2 rfl))))

theorem Loose.timer (g : With Loose 0xAF35 .top bodyC n0 n1 r c) : Thru late.spec V c (With Loose 0xAF38 .top bodyC n0 n1 r) := by
  rcases g.him with e | o
  · exact Loose.piece g else_timer (by native_decide) (g.tl.app e.has)
  · refine (Area.trip late_limits (Area.routine late_loader) (leaves gone) _ _ _ _ out_timer (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (g.here.fit (o.has.app g.tl).sort)
      (Needs2.trivial (fun j hj r => by
        simp only [leaves, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> exact True.intro) _)).mono ?_
    intro c' T
    cases T with
    | done _ _ _ _ _ t => exact (t.not_whole (by simp [effs2, leaves])).elim
    | fit b eq box same t =>
      obtain rfl := Option.some.inj eq
      obtain ⟨y, hy, ft⟩ := box
      obtain rfl := List.mem_singleton.1 hy
      obtain ⟨h1, h2⟩ := Here.of_fit ft
      have key : (∀ a ∈ allKept.held, c'.p.ram a = c.p.ram a) ∧ Out c'.p.ram := by
        rcases leave_trip (B := allKept.held) (by native_decide) 2 (m := gone) (fun _ h => h) t with s | ⟨o, s⟩
        · exact ⟨s.1, o.of (s.2 (0x0E, outV) (List.mem_singleton.2 rfl))⟩
        · exact ⟨s, o⟩
      exact ⟨⟨h1, h2.unsort ctrl_plain, g.herd.same key.1, fun a ha => (same a ha).trans (g.same a ha)⟩, .inr key.2⟩

theorem Loose.finish (g : With Loose 0xAF67 .top bodyC n0 n1 r c) : Thru late.spec V c (late.Ran (fun _ r' => Herd n0 n1 r' ∧ Loose r') r) := by
  have Q0 : Herd n0 n1 c.p.ram ∧ Loose c.p.ram := ⟨g.herd, g.him⟩
  have st {x y : Ram} (s : ownAll.Still x y) (q : Herd n0 n1 x ∧ Loose x) : Herd n0 n1 y ∧ Loose y :=
    ⟨q.1.same fun a ha => s.1 a (List.mem_append_right _ ha), q.2.same (s.1 _ (by native_decide))⟩
  have ld {x y : Ram} (d : Did lateFams x y) (q : Herd n0 n1 x ∧ Loose x) : Herd n0 n1 y ∧ Loose y :=
    ⟨q.1.loaded d, q.2.same (loaded_his d _ (by decide))⟩
  refine (Area.trip late_limits (Area.routine late_loader) ownEnd _ _ _ _ tail_end (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (g.here.fit g.tl.sort)
    (Needs2.inv (fun r => Herd n0 n1 r ∧ Loose r) (fun m' hm x y s => by
        have : m' = ownAll := by simpa [ownEnd] using hm
        subst this; exact st s)
      (fun j hj x y ef k => by rw [List.mem_singleton.1 hj] at ef; exact ld ef k)
      (fun j hj x k => by rw [List.mem_singleton.1 hj]; exact k.1.six) Q0)).mono fun c5 T => ?_
  cases T with
  | done a b d e s' t' =>
    refine ⟨a, b, d, e, fun i hi => (s' i hi).trans (g.same i hi), ?_⟩
    exact Trip.inv (fun r => Herd n0 n1 r ∧ Loose r) (fun m' hm x y s => by
        have : m' = ownAll := by simpa [ownEnd, effs2] using hm
        subst this; exact st s)
      (fun j hj x y ef k => by
        have hj : j = (.opt, lateLoadJ.eff, ownAll) := by simpa [ownEnd, effs2] using hj
        subst hj; exact ld ef k) t' Q0
  | fit l e => cases e

/-- **The second half of a frame, `$0E` = 3, 4 or 6.** -/
theorem half_else (h0 : n0 ≤ 5000) (h1 : n1 ≤ 5000) (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (H : Herd n0 n1 c.p.ram)
    (z : c.p.ram 0x0E = 3 ∨ c.p.ram 0x0E = 4 ∨ c.p.ram 0x0E = 6) :
    Thru late.spec V c (late.Ran (fun _ r' => Herd (n0 + 1) (n1 + 1) r' ∧ r' 0x0E ≠ 8) c.p.ram) := by
  refine (slots_else h0 h1 h b H (by unfold Else; rcases z with e | e | e <;> rw [e] <;> decide)).bind fun c0 g => ?_
  refine (Loose.piece g tail_floatey (by native_decide) g.tl).bind fun c1 g1 => ?_
  refine (Loose.piece g1 out_draw (by native_decide) g1.tl).bind fun c2 g2 => ?_
  refine (Loose.piece g2 tail_blocks (by native_decide) g2.tl).bind fun c3 g3 => ?_
  refine (Loose.misc g3).bind fun c4 g4 => ?_
  refine (Loose.piece g4 tail_whirl (by native_decide) g4.tl).bind fun c5 g5 => ?_
  refine (Loose.flag g5).bind fun c6 g6 => ?_
  refine (Loose.timer g6).bind fun c7 g7 => ?_
  refine (Loose.piece g7 tail_colour (by native_decide) g7.tl).bind fun c8 g8 => ?_
  exact (Loose.finish g8).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, R.same, R.rel.1, R.rel.2.ne⟩

#print axioms half_else
end Smb.Level.Surface.Hits
