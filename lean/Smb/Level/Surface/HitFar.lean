import Smb.Level.Surface.HitEnd
import Smb.Level.Surface.LateOwnHalf
import Smb.Level.Room.CalmDown

/-!
# The second half of a frame when no goomba can reach him, and the sixth slot may hold anything

He is under control and `Right` of both goombas, so their turns leave him alone (`quiet_ctrl`). A power-up in the sixth slot may be caught, a hammer may hit him and
the game timer may run out: then he is out of control (`Out`). Otherwise his cells are as they were.

* `half_but`: nothing asked of `$791` or `$70B`; `$70B` is left out of what is said.
* `half_far`: with `$70B` = 0 and `$791` as `slots_hit` asks, all of `his`.

`Steady` is what the sixth turn and the tail ask of an invariant; `six_any` and `tail_any` hold for any such one.
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Falling (Downed)

/-- `his` without `$70B`. -/
def hisBut : List UInt16 := his.filter (· != 0x70B)
theorem but_his {a : UInt16} (h : a ∈ hisBut) : a ∈ his := (List.mem_filter.1 h).1

/-- `S` hangs on his cells only, holds when he is out of control, and else says that he is under it. -/
structure Steady (S : Ram → Prop) : Prop where
  keep : ∀ {x y : Ram}, S x → (∀ a ∈ hisBut, y a = x a) → S y
  lost : ∀ {y : Ram}, Out y → S y
  does : ∀ {x : Ram}, S x → Out x ∨ x 0x0E = 8

/-- Out of control, or as in `r0`. -/
def Kept (r0 r : Ram) : Prop := Out r ∨ ∀ a ∈ hisBut, r a = r0 a
theorem Kept.steady {r0 : Ram} (z : r0 0x0E = 8) : Steady (Kept r0) where
  keep h e := h.imp (·.of (.inl (e _ (by native_decide)))) fun h a ha => (e a ha).trans (h a ha)
  lost := .inl
  does h := h.imp_right fun h => (h _ (by native_decide)).trans z

variable {S : Ram → Prop} {n0 n1 : Nat} {r : Ram} {c : Plan.Core}

/-! ## The sixth turn -/

theorem six_any (st : Steady S) (g : With S 0xAF05 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r c) :
    Thru late.spec V c (With S 0xAF08 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r) := by
  have go {pre : Cells} {posts : List Cells} (hp : stepOk (turnR [5]) 5 0xAF05 0xAF08 0xF9 sixKept pre posts = true)
      (hv : Has pre c.p.ram) (q : ∀ l ∈ posts, ∀ r', Has l r' → Has (offC 5) r' ∨ Has itemK r') :
      Thru late.spec V c (With S 0xAF08 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r) := by
    refine (across hp (by native_decide) (List.mem_singleton.2 rfl) g.here (hv.app g.tl).sort).mono ?_
    rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact ⟨six_goes g.toGoes h' post.right (q l' hl' _ post.left) fun a ha => same a (List.mem_append_right _ ha), st.keep g.him fun a ha => same a (List.mem_append_left _ (but_his ha))⟩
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
    · rcases st.does g.him with o | e
      · exact go out_six (o.has.app (it 0x2E k)) (q 0x2E (by decide))
      · exact (power_by g.here g.tl (it 0x2E k) e).mono fun c' P => ⟨six_goes g.toGoes P.here P.tl P.slot P.kept, P.fate.elim st.lost fun e =>
          st.keep g.him fun a ha => e a (but_his ha)⟩
    · exact go (ok _ (by simp)) (it 0x30 k) (q 0x30 (by decide))
    · exact go (ok _ (by simp)) (it 0x31 k) (q 0x31 (by decide))

/-! ## The tail -/

theorem piece_any (st : Steady S) {pc e : UInt16} {x : VS} {tl l : Cells} {m : List UInt16} (g : With S pc x tl n0 n1 r c)
    (hp : Surface.pieceOk lightR pc e x .top m l bodyC = true) (hm : ((hisBut ++ allKept.held).all fun a => m.contains a) = true) (h : Has l c.p.ram) :
    Thru late.spec V c (With S e .top bodyC n0 n1 r) :=
  (Surface.piece hp bodyC_plain g.here h).mono fun _ ⟨h', t, k, s⟩ => ⟨⟨h', t, g.herd.same fun a ha => k a (mem_of hm (List.mem_append_right _ ha)),
    fun a ha => (s a ha).trans (g.same a ha)⟩, st.keep g.him fun a ha => k a (mem_of hm (List.mem_append_left _ ha))⟩

theorem flag_any (st : Steady S) (g : With S 0xAF32 .top bodyC n0 n1 r c) : Thru late.spec V c (With S 0xAF35 .top bodyC n0 n1 r) := by
  rcases st.does g.him with o | e
  · exact piece_any st g out_flag (by native_decide) (g.tl.app o.has)
  · exact piece_any st g tail_flag (by native_decide) (g.tl.app (ctrl_has e))

theorem misc_any (st : Steady S) (g : With S 0xAF29 .top bodyC n0 n1 r c) : Thru late.spec V c (With S 0xAF2C .top bodyC n0 n1 r) := by
  obtain ⟨l, hl, hs, soft⟩ := state_soft g.herd.zero
  have go {m : Follow} {pre : Cells} (hp : miscOk m l pre = true) (h : Has pre c.p.ram) (hm : ∀ x y, m.Still x y → Softly allBut0 l x y)
      (f : ∀ y, m.Still c.p.ram y → Out y ∨ ∀ a ∈ his, y a = c.p.ram a) : Thru late.spec V c (With S 0xAF2C .top bodyC n0 n1 r) := by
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
      exact ⟨⟨h1, h2.unsort ctrl_plain, g.herd.looks (fun a ha => sf.1 a (mem_of (by native_decide) ha)) (soft _ sf).1
        (g.herd.one.same fun a ha => sf.1 a (mem_of (by native_decide) ha)), fun a ha => (same a ha).trans (g.same a ha)⟩,
        fate.elim st.lost fun e => st.keep g.him fun a ha => e a (but_his ha)⟩
  rcases st.does g.him with o | e
  · exact go (List.all_eq_true.1 out_misc l hl) o.has (fun x y s => ⟨s.1, fun d hd => s.2 d (List.mem_append_right _ hd)⟩)
      fun y s => .inl (o.of (s.2 (0x0E, outV) (List.mem_append_left _ (List.mem_singleton.2 rfl))))
  · exact go (List.all_eq_true.1 tail_misc l hl) (ctrl_has e) (fun x y s => ⟨fun a ha => s.1 a (List.mem_append_right _ ha), fun d hd => s.2 d (List.mem_append_right _ hd)⟩)
      fun y s => before_his s

theorem timer_any (st : Steady S) (g : With S 0xAF35 .top bodyC n0 n1 r c) : Thru late.spec V c (With S 0xAF38 .top bodyC n0 n1 r) := by
  have go {m : Follow} {pre : Cells} (hp : late.tripOk lightR (some (0xAF38, [bodyBox 0xAF38])) none m (cuts2 (leaves gone)) [ctrlBox 0xAF35 pre] [] = true)
      (h : Has pre c.p.ram) (hm : ∀ a ∈ allKept.held, a ∈ m.held) (f : ∀ y, m.Still c.p.ram y → Out y ∨ ∀ a ∈ his, y a = c.p.ram a) :
      Thru late.spec V c (With S 0xAF38 .top bodyC n0 n1 r) := by
    refine (Area.trip late_limits (Area.routine late_loader) (leaves gone) _ _ _ _ hp (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (g.here.fit (h.app g.tl).sort)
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
      have key : (∀ a ∈ allKept.held, c'.p.ram a = c.p.ram a) ∧ (Out c'.p.ram ∨ ∀ a ∈ his, c'.p.ram a = c.p.ram a) := by
        rcases leave_trip (B := allKept.held) (by native_decide) 2 hm t with s | ⟨o, s⟩
        · exact ⟨fun a ha => s.1 a (hm a ha), f _ s⟩
        · exact ⟨s, .inl o⟩
      exact ⟨⟨h1, h2.unsort ctrl_plain, g.herd.same key.1, fun a ha => (same a ha).trans (g.same a ha)⟩, key.2.elim st.lost fun e =>
        st.keep g.him fun a ha => e a (but_his ha)⟩
  rcases st.does g.him with o | e
  · exact go out_timer o.has (fun _ h => h) fun y s => .inl (o.of (s.2 (0x0E, outV) (List.mem_singleton.2 rfl)))
  · exact go tail_timer (ctrl_has e) (fun _ h => List.mem_append_right _ h) fun y s => by
      rcases s.2 (0x0E, outV) (List.mem_singleton.2 rfl) with e | e
      · refine .inr fun a ha => ?_
        by_cases z : a = 0x0E
        · subst z; exact e
        · exact s.1 a (List.mem_append_left _ (List.mem_filter.2 ⟨ha, by simpa using z⟩))
      · exact .inl e

theorem finish_any (st : Steady S) (g : With S 0xAF67 .top bodyC n0 n1 r c) : Thru late.spec V c (late.Ran (fun _ r' => Herd n0 n1 r' ∧ S r') r) := by
  have Q0 : Herd n0 n1 c.p.ram ∧ S c.p.ram := ⟨g.herd, g.him⟩
  have sl {x y : Ram} (s : ownAll.Still x y) (q : Herd n0 n1 x ∧ S x) : Herd n0 n1 y ∧ S y :=
    ⟨q.1.same fun a ha => s.1 a (List.mem_append_right _ ha), st.keep q.2 fun a ha => s.1 a (List.mem_append_left _ (but_his ha))⟩
  have ld {x y : Ram} (d : Did lateFams x y) (q : Herd n0 n1 x ∧ S x) : Herd n0 n1 y ∧ S y :=
    ⟨q.1.loaded d, st.keep q.2 fun a ha => loaded_his d a (but_his ha)⟩
  refine (Area.trip late_limits (Area.routine late_loader) ownEnd _ _ _ _ tail_end (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (g.here.fit g.tl.sort)
    (Needs2.inv (fun r => Herd n0 n1 r ∧ S r) (fun m' hm x y s => by
        have : m' = ownAll := by simpa [ownEnd] using hm
        subst this; exact sl s)
      (fun j hj x y ef k => by rw [List.mem_singleton.1 hj] at ef; exact ld ef k)
      (fun j hj x k => by rw [List.mem_singleton.1 hj]; exact k.1.six) Q0)).mono fun c5 T => ?_
  cases T with
  | done a b d e s' t' =>
    refine ⟨a, b, d, e, fun i hi => (s' i hi).trans (g.same i hi), ?_⟩
    exact Trip.inv (fun r => Herd n0 n1 r ∧ S r) (fun m' hm x y s => by
        have : m' = ownAll := by simpa [ownEnd, effs2] using hm
        subst this; exact sl s)
      (fun j hj x y ef k => by
        have hj : j = (.opt, lateLoadJ.eff, ownAll) := by simpa [ownEnd, effs2] using hj
        subst hj; exact ld ef k) t' Q0
  | fit l e => cases e

/-- **From behind the sixth turn to the end of the handler, for any steady invariant.** Nothing is asked of `$70B`. -/
theorem tail_any (st : Steady S) (g : With S 0xAF08 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r c) :
    Thru late.spec V c (late.Ran (fun _ r' => Herd n0 n1 r' ∧ S r') r) := by
  refine (piece_any st g tail_floatey (by native_decide) g.tl).bind fun c1 g1 => ?_
  refine (piece_any st g1 out_draw (by native_decide) g1.tl).bind fun c2 g2 => ?_
  refine (piece_any st g2 tail_blocks (by native_decide) g2.tl).bind fun c3 g3 => ?_
  refine (misc_any st g3).bind fun c4 g4 => ?_
  refine (piece_any st g4 tail_whirl (by native_decide) g4.tl).bind fun c5 g5 => ?_
  refine (flag_any st g5).bind fun c6 g6 => ?_
  refine (timer_any st g6).bind fun c7 g7 => ?_
  exact (piece_any st g7 tail_colour (by native_decide) g7.tl).bind fun c8 g8 => finish_any st g8

/-! ## The slots 0 to 4 -/

/-- **The fireballs and the first five turns leave him alone**: `slots_by` up to the sixth turn, so nothing is asked of a power-up. All of `keeps` comes through. -/
theorem five_by {G : Ram → Prop} {N : Nat} (Q : Quiet G N) (hN : N ≤ 5000) (h0 : n0 ≤ N) (h1 : n1 ≤ N)
    (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (H : Herd n0 n1 c.p.ram) (g : G c.p.ram) :
    Thru late.spec V c (GoesBy 0xAF05 (.set [(5 : Foe).x]) (turnC 5) (n0 + 1) (n1 + 1) c.p.ram) := by
  refine (Surface.fire_by h b H).bind fun c1 g1 => ?_
  refine Thru.bind (Q := GoesBy 0xAF05 (.set [(0 : Foe).x]) (turnC 0) n0 n1 c.p.ram) ?_ fun c2 g2 => ?_
  · refine (way (l := bodyC) (l' := [] ++ turnC 0) Surface.own_first g1.here g1.tl).mono ?_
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
  exact next_by (k := 4) (by decide) g11

/-! ## The theorems -/

/-- **No goomba reaches him, anything in the sixth slot**: he is out of control, or his cells but `$70B` are as they were. Nothing asked of `$791` or `$70B`. -/
theorem half_but (h0 : n0 ≤ 401) (h1 : n1 ≤ 401) {m : UInt16} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (H : Herd n0 n1 c.p.ram)
    (g : Right m c.p.ram) : Thru late.spec V c (late.Ran (fun r r' => Herd (n0 + 1) (n1 + 1) r' ∧ (Out r' ∨ ∀ a ∈ hisBut, r' a = r a)) c.p.ram) := by
  have st := Kept.steady g.does
  refine (five_by (quiet_ctrl m) (by decide) h0 h1 h b H g).bind fun c1 G => ?_
  refine (six_any st ⟨G.toGoes, .inr fun a ha => G.own a (mem_of (by native_decide) ha)⟩).bind fun c2 g2 => ?_
  exact (tail_any st g2).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, R.same, R.rel⟩

/-- **All of his cells.** A stomp is out of the question, because `$791` would have changed. -/
theorem half_far (h0 : n0 ≤ 401) (h1 : n1 ≤ 401) {m : UInt16} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (H : Herd n0 n1 c.p.ram)
    (g : Right m c.p.ram) (z : c.p.ram 0x70B = 0) (q : c.p.ram 0x791 = 0 ∨ (c.p.ram 0x791 = 1 ∧ Downed 0 c.p.ram ∧ Downed 1 c.p.ram)) :
    Thru late.spec V c (late.Ran (fun r r' => Herd (n0 + 1) (n1 + 1) r' ∧ (Out r' ∨ ∀ a ∈ his, r' a = r a)) c.p.ram) := by
  have one := (slots_hit (Nat.le_trans h0 (by decide)) (Nat.le_trans h1 (by decide)) h b H g.does q).bind fun _ g' => tail_hit g.does z g'
  refine (one.both (half_but h0 h1 h b H g) (b := 0x8178) (by decide) (fun _ R => R.here.pc) (fun _ R => R.here.pc)).mono ?_
  rintro c' ⟨R, R'⟩
  refine ⟨R.here, R.flags, R.mem, R.two, R.same, R.rel.1, ?_⟩
  rcases R'.rel.2 with o | e
  · exact .inl o
  have e9 : c'.p.ram 0x791 = c.p.ram 0x791 := e _ (by native_decide)
  rcases R.rel.2 with o | s | s | ⟨s, _⟩
  · exact .inl o
  · exact .inr s
  · have := s.count; rw [e9, s.none] at this; exact absurd this (by decide)
  · have := s.count; rw [e9, s.none] at this; exact absurd this (by decide)

#print axioms half_but
#print axioms half_far
end Smb.Level.Surface.Hits
