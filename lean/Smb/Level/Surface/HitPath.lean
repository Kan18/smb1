import Smb.Level.Surface.HitPathA
import Smb.Level.Surface.HitPathB
import Smb.Level.Surface.HitPathC
import Smb.Level.Surface.HitPathD
import Smb.Level.Surface.PolePath
import Smb.Level.Surface.UnitNine

/-!
# The second half of a frame when no goomba can reach him, with everything the path by the pole looks at

`half_path`: he is out of control, or under control with `$B5` and all of `Soon.pathCells` as they were; `$09` is as it was. Nothing is asked of his size, of `$747`,
`$70B` or `$791`, of the coins, the game timer or the sixth slot. `half_full` is the same with the whole list `full`.
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- Out of control, or his cells are as in `r0`. -/
def Whole (r0 r : Ram) : Prop := Out r ∨ ∀ a ∈ full, r a = r0 a
theorem Whole.keep {r0 x y : Ram} (h : Whole r0 x) (e : ∀ a ∈ full, y a = x a) : Whole r0 y :=
  h.imp (·.of (.inl (e _ (by native_decide)))) fun h a ha => (e a ha).trans (h a ha)
theorem Whole.does {r0 x : Ram} (z : r0 0x0E = 8) (h : Whole r0 x) : Out x ∨ x 0x0E = 8 := h.imp_right fun h => (h _ (by native_decide)).trans z

/-- Before a cut that takes him out of control: it has, or `full` is as it was. -/
theorem before_full {B : List UInt16} {L : Cells} {x y : Ram} (s : Follow.Still { held := fullBut ++ B, loose := outC ++ L } x y) : Out y ∨ ∀ a ∈ full, y a = x a := by
  rcases s.2 (0x0E, outV) (List.mem_append_left _ (List.mem_singleton.2 rfl)) with e | e
  · refine .inr fun a ha => ?_
    by_cases z : a = 0x0E
    · subst z; exact e
    · exact s.1 a (List.mem_append_left _ (List.mem_filter.2 ⟨ha, by simpa using z⟩))
  · exact .inl e

/-! ## The sixth turn with a power-up (as `HitPowerRun`) -/

structure PoweredW (r : Ram) (c : Plan.Core) : Prop where
  here : Here 0xAF08 0xF9 (.set [(5 : Foe).x]) c
  tl : Has (turnC 5) c.p.ram
  slot : Has (offC 5) c.p.ram ∨ Has itemK c.p.ram
  kept : ∀ a ∈ sixKept, c.p.ram a = r a
  fate : Whole r c.p.ram

theorem PoweredW.since {r r1 : Ram} {c : Plan.Core} (P : PoweredW r1 c) (e : ∀ a ∈ full ++ sixKept, r1 a = r a) : PoweredW r c :=
  ⟨P.here, P.tl, P.slot, fun a ha => (P.kept a ha).trans (e a (List.mem_append_right _ ha)), P.fate.imp_right fun f a ha => (f a ha).trans (e a (List.mem_append_left _ ha))⟩
theorem PoweredW.along {r r1 : Ram} {c : Plan.Core} (P : PoweredW r1 c) (e : ∀ a ∈ full ++ (turnStack ++ sixKept), r1 a = r a) : PoweredW r c :=
  P.since fun a ha => e a (mem_of (by native_decide) ha)

theorem quiet_wide {pc : UInt16} {l : Cells} {hints : String} (hp : quietW hints (powerBox pc l) = true) {c : Plan.Core}
    (h : Here pc 0xF7 (.set [(5 : Foe).x]) c) (t : Has (missTail 5) c.p.ram) (k : Has l c.p.ram) : Thru late.spec V c (PoweredW c.p.ram) := by
  refine (Area.trip (js := []) late_limits (Area.routine late_loader) _ _ _ _ hp (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (h.fit ((t.left.app k).app t.right).sort) trivial).mono ?_
  intro c' T
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit b eq box same t =>
    obtain rfl := Option.some.inj eq
    obtain ⟨y, hy, f⟩ := box
    obtain ⟨h1, h2, h3⟩ := ends_have hy f
    exact ⟨h1, h2, h3, fun a ha => t.2.1 a (List.mem_append_right _ ha), .inr fun a ha => t.2.1 a (List.mem_append_left _ ha)⟩

/-- From `$BCD8` on. -/
theorem drawn_wide {c2 : Plan.Core} (h2 : Here 0xBCD8 0xF7 (.set [(5 : Foe).x]) c2) (m2 : Has (missTail 5) c2.p.ram) (p2 : Has power c2.p.ram) (z : c2.p.ram 0x0E = 8) :
    Thru late.spec V c2 (PoweredW c2.p.ram) := by
  obtain ⟨b, hb⟩ := highs_all (c2.p.ram (Foe.high 5))
  refine (miss_step (List.all_eq_true.1 wide_draws b (three b)) (by native_decide) h2 m2 (p2.app (one_has hb))).bind ?_
  rintro c3 ⟨h3, m3, ⟨l3, hl3, p3⟩, e3⟩
  refine Thru.mono (Q := PoweredW c3.p.ram) ?_ fun c' P => P.along e3
  have z3 : c3.p.ram 0x0E = 8 := (e3 _ (by native_decide)).trans z
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl3
  rcases hl3 with rfl | rfl
  · exact quiet_wide wide_gone h3 m3 p3
  refine (Area.trip late_limits (Area.routine late_loader) takes _ _ _ _ wide_met (.inl ⟨List.mem_singleton.2 rfl, rfl⟩)
    (h3.fit ((m3.left.app ((ctrl_has z3).app p3)).app m3.right).sort) (Needs2.trivial (fun j hj r => by
      simp only [takes, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> exact True.intro) _)).mono ?_
  intro c' T
  cases T with
  | done _ _ _ _ _ t => exact (t.not_whole (by simp [effs2, takes])).elim
  | fit b eq box same t =>
    obtain rfl := Option.some.inj eq
    obtain ⟨y, hy, f⟩ := box
    obtain ⟨g1, g2, g3⟩ := ends_have hy f
    have t : Trip false true sixBeforeW [(.opt, Did outFam5, away sixKept), (.opt, Did outFam5, away sixKept)] c3.p.ram c'.p.ram := t
    have t : Trip false true sixBeforeW (List.replicate 2 (.opt, Did outFam, away sixKept)) c3.p.ram c'.p.ram := by
      have w {m : Follow} {es es'} {r r' : Ram} (H : ∀ m r, Trip false true m es r r' → Trip false true m es' r r')
          (t : Trip false true m ((.opt, Did outFam5, away sixKept) :: es) r r') : Trip false true m ((.opt, Did outFam, away sixKept) :: es') r r' := by
        rcases t with ⟨e, t⟩ | ⟨e, _⟩ | ⟨a, b, s, d, t⟩
        · exact .inl ⟨e, H _ _ t⟩
        · cases e
        · exact .inr (.inr ⟨a, b, s, out5_did d, H _ _ t⟩)
      exact w (fun _ _ t => w (es' := []) (fun _ _ t => t) t) t
    rcases leave_trip (B := sixKept) (by native_decide) 2 (fun a ha => List.mem_append_right _ ha) t with s | ⟨o, s⟩
    · exact ⟨g1, g2, g3, fun a ha => s.1 a (List.mem_append_right _ ha), before_full (L := []) s⟩
    · exact ⟨g1, g2, g3, s, .inl o⟩

/-- **A power-up's turn under control.** -/
theorem power_wide {c : Plan.Core} (h : Here 0xAF05 0xF9 (.set [(5 : Foe).x]) c) (t : Has (turnC 5) c.p.ram) (k : Has (itemC 0x2E) c.p.ram) (z : c.p.ram 0x0E = 8) :
    Thru late.spec V c (PoweredW c.p.ram) := by
  refine (way (l := power ++ turnC 5) (l' := (backC ++ power) ++ turnC 5) wide_in h (k.app t)).bind fun c1 ⟨h1, t1, e1, _⟩ => ?_
  have t1 : Has ((backC ++ power) ++ turnC 5) c1.p.ram := t1.unsort (by native_decide)
  have m1 : Has (missTail 5) c1.p.ram := t1.left.left.app t1.right
  refine Thru.mono (Q := PoweredW c1.p.ram) ?_ fun c' P => P.since e1
  have z1 : c1.p.ram 0x0E = 8 := (e1 _ (by native_decide)).trans z
  have step {pc e : UInt16} {v : VS} (hp : movesW pc e v = true) {c : Plan.Core} (h : Here pc 0xF7 (.set [(5 : Foe).x]) c) (m : Has (missTail 5) c.p.ram)
      (p : Has power c.p.ram) (s : v.mem (c.p.ram 0x23) = true) : Thru late.spec V c fun c' => Here e 0xF7 (.set [(5 : Foe).x]) c' ∧ Has (missTail 5) c'.p.ram ∧
        Has power c'.p.ram ∧ ∀ a ∈ full ++ (turnStack ++ sixKept), c'.p.ram a = c.p.ram a :=
    (miss_step hp (by native_decide) h m (p.app (one_has s))).mono fun c' ⟨h, m, ⟨l, hl, p⟩, e⟩ => ⟨h, m, by rw [List.mem_singleton.1 hl] at p; exact p, e⟩
  rcases byte5 (c1.p.ram 0x23) with s | s | s
  · exact quiet_wide wide_rests h1 m1 (t1.left.right.app (one_has (by simp [VS.mem, s])))
  · refine (step wide_grows h1 m1 t1.left.right s).bind fun c2 ⟨h2, m2, p2, e2⟩ => ?_
    refine Thru.mono (Q := PoweredW c2.p.ram) ?_ fun c' P => P.along e2
    rcases byte6 (c2.p.ram 0x23) with s | ⟨v, hv, s⟩
    · exact quiet_wide wide_low h2 m2 (p2.app (one_has s))
    · exact (step (List.all_eq_true.1 wide_high v hv) h2 m2 p2 s).bind fun c3 ⟨h3, m3, p3, e3⟩ =>
        (drawn_wide h3 m3 p3 (((e3 _ (by native_decide)).trans (e2 _ (by native_decide))).trans z1)).mono fun c' P => P.along e3
  · exact (step wide_moves h1 m1 t1.left.right s).bind fun c2 ⟨h2, m2, p2, e2⟩ =>
      (drawn_wide h2 m2 p2 ((e2 _ (by native_decide)).trans z1)).mono fun c' P => P.along e2

variable {n0 n1 : Nat} {r r0 : Ram} {c : Plan.Core}

/-- **The sixth turn, whatever is in the slot.** -/
theorem six_wide (z : r0 0x0E = 8) (g : With (Whole r0) 0xAF05 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r c) :
    Thru late.spec V c (With (Whole r0) 0xAF08 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r) := by
  have go {q : Cells} (hq : q ∈ [offC 5, itemC 0x30, itemC 0x31]) (hv : Has q c.p.ram) (f : ∀ r', Has q r' → Has (offC 5) r' ∨ Has itemK r') :
      Thru late.spec V c (With (Whole r0) 0xAF08 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r) := by
    refine (across (List.all_eq_true.1 Surface.own_six q hq) (by native_decide) (List.mem_singleton.2 rfl) g.here (hv.app g.tl).sort).mono ?_
    rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    refine ⟨six_goes g.toGoes h' post.right ?_ fun a ha => same a (List.mem_append_right _ ha), g.him.keep fun a ha => same a (List.mem_append_left _ (mem_of (by native_decide) ha))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl
    · exact .inl post.left
    · exact f _ post.left
  by_cases w : Has (offC 5) c.p.ram
  · exact go List.mem_cons_self w fun _ => .inl
  · have on := six_on g.here.mem w
    have k : (VS.set [0x2E, 0x30, 0x31]).mem (c.p.ram 0x1B) = true := (g.herd.six.resolve_left w) (0x1B, _) (by simp [itemK])
    have it (v : UInt8) (e : c.p.ram 0x1B = v) : Has (itemC v) c.p.ram := fun d hd => by
      simp only [itemC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact on
      · simp [VS.mem, e]
    simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with k | k | k
    · rcases g.him.does z with o | e
      · exact (six_any (S := Out) ⟨fun h e => h.of (.inl (e _ (by native_decide))), id, .inl⟩ ⟨g.toGoes, o⟩).mono fun _ G => ⟨G.toGoes, .inl G.him⟩
      · exact (power_wide g.here g.tl (it 0x2E k) e).mono fun c' P => ⟨six_goes g.toGoes P.here P.tl P.slot P.kept, P.fate.elim .inl g.him.keep⟩
    · exact go (by simp) (it 0x30 k) fun _ h => .inr (item_of (by decide) h)
    · exact go (by simp) (it 0x31 k) fun _ h => .inr (item_of (by decide) h)

/-! ## The tail -/

theorem piece_wide {pc e : UInt16} {x : VS} {tl l : Cells} (g : With (Whole r0) pc x tl n0 n1 r c) (hp : pieceW pc e x l = true) (h : Has l c.p.ram) :
    Thru late.spec V c (With (Whole r0) e .top bodyC n0 n1 r) :=
  (Surface.piece hp bodyC_plain g.here h).mono fun _ ⟨h', t, k, s⟩ => ⟨⟨h', t, g.herd.same fun a ha => k a (List.mem_append_right _ ha),
    fun a ha => (s a ha).trans (g.same a ha)⟩, g.him.keep fun a ha => k a (List.mem_append_left _ ha)⟩

theorem steady_out : Steady Out := ⟨fun h e => h.of (.inl (e _ (by native_decide))), id, .inl⟩
theorem With.lost {pc : UInt16} {x : VS} {tl : Cells} (g : With Out pc x tl n0 n1 r c) : With (Whole r0) pc x tl n0 n1 r c := ⟨g.toGoes, .inl g.him⟩

theorem flag_wide (z : r0 0x0E = 8) (g : With (Whole r0) 0xAF32 .top bodyC n0 n1 r c) : Thru late.spec V c (With (Whole r0) 0xAF35 .top bodyC n0 n1 r) := by
  rcases g.him.does z with o | e
  · exact (flag_any steady_out ⟨g.toGoes, o⟩).mono fun _ => With.lost
  · exact piece_wide g wide_flag (g.tl.app (ctrl_has e))

theorem misc_wide (z : r0 0x0E = 8) (g : With (Whole r0) 0xAF29 .top bodyC n0 n1 r c) : Thru late.spec V c (With (Whole r0) 0xAF2C .top bodyC n0 n1 r) := by
  rcases g.him.does z with o | e
  · exact (misc_any steady_out ⟨g.toGoes, o⟩).mono fun _ => With.lost
  obtain ⟨l, hl, hs, soft⟩ := state_soft g.herd.zero
  refine (Area.trip late_limits (Area.routine late_loader) (hammersW l) _ _ _ _ (List.all_eq_true.1 wide_misc l hl) (.inl ⟨List.mem_singleton.2 rfl, rfl⟩)
    (g.here.fit (((ctrl_has e).app hs).app g.tl).sort) (Needs2.trivial (fun j hj r => by
      simp only [hammersW, hammerW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;> exact True.intro) _)).mono ?_
  intro c' T
  cases T with
  | done _ _ _ _ _ t => exact (t.not_whole fun s hs e => by rw [(hammersW_soft hl s hs).1] at e; cases e).elim
  | fit b eq box same t =>
    obtain rfl := Option.some.inj eq
    obtain ⟨y, hy, ft⟩ := box
    obtain rfl := List.mem_singleton.1 hy
    obtain ⟨h1, h2⟩ := Here.of_fit ft
    have key : Softly allBut0 l c.p.ram c'.p.ram ∧ (Out c'.p.ram ∨ ∀ a ∈ full, c'.p.ram a = c.p.ram a) := by
      have hm (x y : Ram) (s : (tailSoftW l).Still x y) : Softly allBut0 l x y := ⟨fun a ha => s.1 a (List.mem_append_right _ ha), fun d hd => s.2 d (List.mem_append_right _ hd)⟩
      rcases soft_trip (hammersW_soft hl) hm t with s | ⟨o, s⟩
      · exact ⟨hm _ _ s, before_full s⟩
      · exact ⟨s, .inl o⟩
    obtain ⟨sf, fate⟩ := key
    exact ⟨⟨h1, h2.unsort ctrl_plain, g.herd.looks (fun a ha => sf.1 a (mem_of (by native_decide) ha)) (soft _ sf).1
      (g.herd.one.same fun a ha => sf.1 a (mem_of (by native_decide) ha)), fun a ha => (same a ha).trans (g.same a ha)⟩, fate.elim .inl g.him.keep⟩

theorem timer_wide (z : r0 0x0E = 8) (g : With (Whole r0) 0xAF35 .top bodyC n0 n1 r c) : Thru late.spec V c (With (Whole r0) 0xAF38 .top bodyC n0 n1 r) := by
  rcases g.him.does z with o | e
  · exact (timer_any steady_out ⟨g.toGoes, o⟩).mono fun _ => With.lost
  refine (Area.trip late_limits (Area.routine late_loader) leavesW _ _ _ _ wide_timer (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (g.here.fit ((ctrl_has e).app g.tl).sort)
    (Needs2.trivial (fun j hj r => by
      simp only [leavesW, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> exact True.intro) _)).mono ?_
  intro c' T
  cases T with
  | done _ _ _ _ _ t => exact (t.not_whole (by simp [effs2, leavesW])).elim
  | fit b eq box same t =>
    obtain rfl := Option.some.inj eq
    obtain ⟨y, hy, ft⟩ := box
    obtain rfl := List.mem_singleton.1 hy
    obtain ⟨h1, h2⟩ := Here.of_fit ft
    have key : (∀ a ∈ allKept.held, c'.p.ram a = c.p.ram a) ∧ (Out c'.p.ram ∨ ∀ a ∈ full, c'.p.ram a = c.p.ram a) := by
      rcases soft_trip (m := tailBeforeW) leavesW_soft (fun x y s => ⟨fun a ha => s.1 a (List.mem_append_right _ ha), fun _ h => absurd h List.not_mem_nil⟩) t with s | ⟨o, s⟩
      · exact ⟨fun a ha => s.1 a (List.mem_append_right _ ha), before_full (L := []) s⟩
      · exact ⟨s.1, .inl o⟩
    exact ⟨⟨h1, h2.unsort ctrl_plain, g.herd.same key.1, fun a ha => (same a ha).trans (g.same a ha)⟩, key.2.elim .inl g.him.keep⟩

theorem loaded_full {x y : Ram} (d : Did lateFams x y) : ∀ a ∈ full, y a = x a := by
  obtain ⟨F, hF, _, _, _, _, same⟩ := d
  exact clear_of same (List.all_eq_true.1 (by native_decide : (lateFams.all fun F => full.all fun a => decide (a < 0x800) && !inRanges F.writes a) = true) F hF)

theorem finish_wide (g : With (Whole r0) 0xAF67 .top bodyC n0 n1 r c) : Thru late.spec V c (late.Ran (fun _ r' => Herd n0 n1 r' ∧ Whole r0 r') r) := by
  have Q0 : Herd n0 n1 c.p.ram ∧ Whole r0 c.p.ram := ⟨g.herd, g.him⟩
  have sl {x y : Ram} (s : tailWide.Still x y) (q : Herd n0 n1 x ∧ Whole r0 x) : Herd n0 n1 y ∧ Whole r0 y :=
    ⟨q.1.same fun a ha => s.1 a (List.mem_append_right _ ha), q.2.keep fun a ha => s.1 a (List.mem_append_left _ ha)⟩
  have ld {x y : Ram} (d : Did lateFams x y) (q : Herd n0 n1 x ∧ Whole r0 x) : Herd n0 n1 y ∧ Whole r0 y := ⟨q.1.loaded d, q.2.keep (loaded_full d)⟩
  refine (Area.trip late_limits (Area.routine late_loader) endW _ _ _ _ wide_end (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (g.here.fit g.tl.sort)
    (Needs2.inv (fun r => Herd n0 n1 r ∧ Whole r0 r) (fun m' hm x y s => by
        have : m' = tailWide := by simpa [endW] using hm
        subst this; exact sl s)
      (fun j hj x y ef k => by rw [List.mem_singleton.1 hj] at ef; exact ld ef k)
      (fun j hj x k => by rw [List.mem_singleton.1 hj]; exact k.1.six) Q0)).mono fun c5 T => ?_
  cases T with
  | done a b d e s' t' =>
    refine ⟨a, b, d, e, fun i hi => (s' i hi).trans (g.same i hi), ?_⟩
    exact Trip.inv (fun r => Herd n0 n1 r ∧ Whole r0 r) (fun m' hm x y s => by
        have : m' = tailWide := by simpa [endW, effs2] using hm
        subst this; exact sl s)
      (fun j hj x y ef k => by
        have hj : j = (.opt, lateLoadJ.eff, tailWide) := by simpa [endW, effs2] using hj
        subst hj; exact ld ef k) t' Q0
  | fit l e => cases e

/-- **From behind the sixth turn to the end of the handler, with `full`.** -/
theorem tail_wide (z : r0 0x0E = 8) (g : With (Whole r0) 0xAF08 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r c) :
    Thru late.spec V c (late.Ran (fun _ r' => Herd n0 n1 r' ∧ Whole r0 r') r) := by
  refine (piece_wide g wide_floatey g.tl).bind fun c1 g1 => ?_
  refine (piece_wide g1 wide_draw g1.tl).bind fun c2 g2 => ?_
  refine (piece_wide g2 wide_blocks g2.tl).bind fun c3 g3 => ?_
  refine (misc_wide z g3).bind fun c4 g4 => ?_
  refine (piece_wide g4 wide_whirl g4.tl).bind fun c5 g5 => ?_
  refine (flag_wide z g5).bind fun c6 g6 => ?_
  refine (timer_wide z g6).bind fun c7 g7 => ?_
  exact (piece_wide g7 wide_colour g7.tl).bind fun c8 g8 => finish_wide g8

/-! ## The theorems -/

/-- **No goomba reaches him, anything in the sixth slot**: he is out of control, or `full` is as it was. -/
theorem half_full (h0 : n0 ≤ 401) (h1 : n1 ≤ 401) {m : UInt16} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (H : Herd n0 n1 c.p.ram) (g : Right m c.p.ram) :
    Thru late.spec V c (late.Ran (fun r r' => Herd (n0 + 1) (n1 + 1) r' ∧ (Out r' ∨ ∀ a ∈ full, r' a = r a)) c.p.ram) := by
  refine (five_by (quiet_ctrl m) (by decide) h0 h1 h b H g).bind fun c1 G => ?_
  refine (six_wide g.does ⟨G.toGoes, .inr fun a ha => G.own a (mem_of (by native_decide) ha)⟩).bind fun c2 g2 => ?_
  exact (tail_wide g.does g2).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, R.same, R.rel⟩

/-- **What the path by the pole asks of the enemies' half.** -/
theorem half_path (h0 : n0 ≤ 401) (h1 : n1 ≤ 401) {m : UInt16} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (H : Herd n0 n1 c.p.ram) (g : Right m c.p.ram) :
    Thru late.spec V c (late.Ran (fun r r' => Herd (n0 + 1) (n1 + 1) r' ∧ r' 0x09 = r 0x09 ∧
      (Out r' ∨ (r' 0x0E = 8 ∧ ∀ i ∈ 0xB5 :: Soon.pathCells, r' i = r i))) c.p.ram) :=
  (Thru.both (half_full h0 h1 h b H g) (Smb.Level.Surface.Steer.nine_kept h b g.does) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ x => x.1)).mono fun _ ⟨R, _, n⟩ =>
    ⟨R.here, R.flags, R.mem, R.two, R.same, R.rel.1, n, R.rel.2.imp_right fun e =>
      ⟨(e _ (by native_decide)).trans g.does, fun i hi => e i (mem_of (by native_decide) hi)⟩⟩

#print axioms half_full
#print axioms half_path
end Smb.Level.Surface.Hits
