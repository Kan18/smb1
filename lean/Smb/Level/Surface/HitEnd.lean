import Smb.Level.Surface.HitSlots
import Smb.Level.Surface.HitTailOut
import Smb.Level.Surface.LateOwnEnd

/-!
# From behind the sixth turn to the end of the frame, whatever happens to him

`tail_hit`. He can still be hurt by a hammer or when the game timer runs out; then he is out of control at the end.
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Falling (Downed)

/-! ## Cuts at which he gets out of control, with a cell that stays in a set -/

/-- `B` is as it was, and each cell of `L` is as it was or in its set. -/
def Softly (B : List UInt16) (L : Cells) (r r' : Ram) : Prop := (∀ a ∈ B, r' a = r a) ∧ ∀ d ∈ L, r' d.1 = r d.1 ∨ d.2.mem (r' d.1) = true
theorem Softly.trans {B : List UInt16} {L : Cells} {r s t : Ram} (h : Softly B L r s) (g : Softly B L s t) : Softly B L r t :=
  ⟨fun a ha => (g.1 a ha).trans (h.1 a ha), fun d hd => (g.2 d hd).elim (fun e => by rw [e]; exact h.2 d hd) .inr⟩

theorem soft_trip {g e : Bool} {B : List UInt16} {L : Cells} : ∀ {es : List (Play.Kind × (Ram → Ram → Prop) × Follow)} {m : Follow} {r r' : Ram},
    (∀ s ∈ es, s.1 = .opt ∧ s.2.2 = { held := B, loose := outC ++ L } ∧ ∀ x y, s.2.1 x y → Out y ∧ Softly B L x y) →
    (∀ x y, m.Still x y → Softly B L x y) → Trip g e m es r r' → m.Still r r' ∨ (Out r' ∧ Softly B L r r')
  | [], _, _, _, _, _, t => .inl t.2
  | s :: es, m, r, r', hs, hm, t => by
    obtain ⟨k, R, m'⟩ := s
    obtain ⟨h1, h2, h3⟩ := hs _ List.mem_cons_self
    have h1 : k = .opt := h1
    have h2 : m' = _ := h2
    subst h1 h2
    have hs' : ∀ s ∈ es, s.1 = .opt ∧ s.2.2 = { held := B, loose := outC ++ L } ∧ ∀ x y, s.2.1 x y → Out y ∧ Softly B L x y := fun s h => hs s (List.mem_cons_of_mem _ h)
    have aw (x y : Ram) (s : Follow.Still { held := B, loose := outC ++ L } x y) : Softly B L x y := ⟨s.1, fun d hd => s.2 d (List.mem_append_right _ hd)⟩
    rcases t.opt with t | ⟨a, b, s, d, t⟩
    · exact soft_trip hs' hm t
    · obtain ⟨o, w⟩ := h3 _ _ d
      have ab := (hm _ _ s).trans w
      rcases soft_trip hs' aw t with s2 | ⟨o2, k⟩
      · exact .inr ⟨o.of (s2.2 (0x0E, outV) (List.mem_append_left _ (List.mem_singleton.2 rfl))), ab.trans (aw _ _ s2)⟩
      · exact .inr ⟨o2, ab.trans k⟩

theorem out3_did {r r' : Ram} (d : Did outFam3 r r') : Out r' ∧ ∀ a, a < 0x800 → inRanges outW3 a = false → r' a = r a := by
  obtain ⟨F, hF, q, hq, _, ⟨l, hl, post⟩, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  obtain rfl := List.mem_singleton.1 hq
  obtain rfl := List.mem_singleton.1 hl
  exact ⟨post (0x0E, outV) (List.mem_singleton.2 rfl), same⟩

theorem hammers_soft {l : Cells} (hl : l ∈ softs) : ∀ s ∈ effs2 (hammers l), s.1 = .opt ∧ s.2.2 = { held := allBut0, loose := outC ++ l } ∧
    ∀ x y, s.2.1 x y → Out y ∧ Softly allBut0 l x y := by
  have go (x y : Ram) (d : Did outFam3 x y) : Out y ∧ Softly allBut0 l x y := by
    obtain ⟨o, w⟩ := out3_did d
    have cl := List.all_eq_true.1 (by native_decide : (softs.all fun l => (allBut0 ++ l.map (·.1)).all fun a => decide (a < 0x800) && !inRanges outW3 a) = true) l hl
    have cl {a : UInt16} (ha : a ∈ allBut0 ++ l.map (·.1)) : y a = x a := by
      have := List.all_eq_true.1 cl a ha
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
      exact w a this.1 this.2
    exact ⟨o, fun a ha => cl (List.mem_append_left _ ha), fun d hd => .inl (cl (List.mem_append_right _ (List.mem_map_of_mem hd)))⟩
  intro s hs
  simp only [effs2, hammers, hammer, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;> exact ⟨rfl, rfl, go⟩

/-! ## Slot 0's state in the misc objects' routine -/

/-- What of slot 0's state is told to the check, and that this is enough. -/
theorem state_soft {n : Nat} {r : Ram} (w : Walker n r 0) : ∃ l ∈ softs, Has l r ∧ ∀ r', Softly allBut0 l r r' → Walker n r' 0 ∧ (Downed 0 r → Downed 0 r') := by
  have on {r' : Ram} {l : Cells} (s : Softly allBut0 l r r') {a : UInt16} (ha : (allBut0.contains a) = true) : r' a = r a := s.1 a (by simpa using ha)
  have st {r' : Ram} {v : VS} (h : v.mem (r 0x1E) = true) (s : Softly allBut0 [(0x1E, v)] r r') : v.mem (r' 0x1E) = true :=
    (s.2 _ (List.mem_singleton.2 rfl)).elim (fun e => by rw [show r' 0x1E = r 0x1E from e]; exact h) id
  have pl {r' : Ram} {l : Cells} (s : Softly allBut0 l r r') : ∀ a ∈ placeOf 0, r' a = r a := fun a ha => s.1 a (mem_of (by native_decide) ha)
  have one {v : VS} {a : UInt16} (h : v.mem (r a) = true) : Has [(a, v)] r := fun d hd => by rw [List.mem_singleton.1 hd]; exact h
  cases w with
  | off h =>
    have t (r' : Ram) (s : Softly allBut0 [] r r') : Has (offC 0) r' := h.same fun d hd => by rw [List.mem_singleton.1 hd]; exact on s (by native_decide)
    exact ⟨[], by simp [softs], fun _ h => absurd h List.not_mem_nil, fun r' s => ⟨.off (t r' s), fun _ => .inl (t r' s)⟩⟩
  | flag h =>
    have t (r' : Ram) (s : Softly allBut0 [] r r') : Has (flagC 0) r' := h.same fun d hd => by
      simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> exact on s (by native_decide)
    exact ⟨[], by simp [softs], fun _ h => absurd h List.not_mem_nil, fun r' s => ⟨.flag (t r' s), fun _ => .inr (.inl (t r' s))⟩⟩
  | dead h =>
    have m : (VS.set [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27]).mem (r 0x1E) = true := h (0x1E, _) (by simp [deadC, Foe.state])
    have t (r' : Ram) (s : Softly allBut0 [(0x1E, .set [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27])] r r') : Has (deadC 0) r' := fun d hd => by
      have hd' := hd
      simp only [deadC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · rw [on s (by native_decide)]; exact h _ hd'
      · rw [on s (by native_decide)]; exact h _ hd'
      · exact st m s
    exact ⟨_, by simp [softs, states], one m, fun r' s => ⟨.dead (t r' s), fun _ => .inr (.inr (.inl (t r' s)))⟩⟩
  | live h p =>
    have cells {v : VS} {r' : Ram} (s : Softly allBut0 [(0x1E, v)] r r') (m : v.mem (r 0x1E) = true) :
        Has [(Foe.on 0, .set [1]), (Foe.kind 0, .set [6]), (Foe.state 0, v), (Foe.speed 0, .set [8, 0xF8])] r' := fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · rw [on s (by native_decide)]; exact h (Foe.on 0, .set [1]) (by simp [liveC])
      · rw [on s (by native_decide)]; exact h (Foe.kind 0, .set [6]) (by simp [liveC])
      · exact st m s
      · rw [on s (by native_decide)]; exact h (Foe.speed 0, .set [8, 0xF8]) (by simp [liveC])
    rcases part_live h with f | ⟨nd, _⟩
    · have m : (VS.set [4]).mem (r 0x1E) = true := f (0x1E, .set [4]) (by simp [flatC, Foe.state])
      exact ⟨_, by simp [softs, states], one m, fun r' s => ⟨.live (live_flat (cells s m)) (p.same (pl s)), fun _ => .inr (.inr (.inr (cells s m)))⟩⟩
    · have m : (VS.set [0, 1, 2, 3]).mem (r 0x1E) = true := by
        have m : (VS.set [0, 1, 2, 3, 4]).mem (r 0x1E) = true := h (0x1E, .set [0, 1, 2, 3, 4]) (by simp [liveC, Foe.state])
        have n4 : r 0x1E ≠ 4 := fun e => nd (.inr (.inr (.inr fun d hd => by
          have hd' := hd
          simp only [Smb.Level.Surface.Falling.flatC, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl
          · exact h (Foe.on 0, .set [1]) (by simp [liveC])
          · exact h (Foe.kind 0, .set [6]) (by simp [liveC])
          · show (VS.set [4]).mem (r 0x1E) = true; rw [e]; rfl
          · exact h (Foe.speed 0, .set [8, 0xF8]) (by simp [liveC]))))
        simpa [VS.mem, n4] using m
      refine ⟨_, by simp [softs, states], one m, fun r' s => ⟨.live (fun d hd => ?_) (p.same (pl s)), fun d => absurd d nd⟩⟩
      have c := cells s m
      simp only [liveC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact c (Foe.on 0, .set [1]) (by simp)
      · exact c (Foe.kind 0, .set [6]) (by simp)
      · exact VS.sub_sound (by decide : (VS.set [0, 1, 2, 3]).sub (.set [0, 1, 2, 3, 4]) = true) (c (Foe.state 0, .set [0, 1, 2, 3]) (by simp))
      · exact c (Foe.speed 0, .set [8, 0xF8]) (by simp)

/-! ## The pieces -/

theorem After.like {r0 r r' : Ram} (h : After r0 r) (e : ∀ a ∈ his, r' a = r a) (z : Downed 0 r → Downed 0 r') (o : Downed 1 r → Downed 1 r') : After r0 r' := by
  rcases h with h | h | h | ⟨h, d, d'⟩
  · exact .inl (h.of (.inl (e _ (by decide))))
  · exact .inr (.inl fun a ha => (e a ha).trans (h a ha))
  · exact .inr (.inr (.inl (h.same e)))
  · exact .inr (.inr (.inr ⟨h.same e, z d, o d'⟩))

variable {n0 n1 : Nat} {r r0 : Ram} {c : Plan.Core}

/-- A piece that keeps everything. -/
theorem With.piece {pc e : UInt16} {x : VS} {tl l : Cells} (g : With (After r0) pc x tl n0 n1 r c) (hp : pieceOk pc e x l bodyC = true) (h : Has l c.p.ram) :
    Thru late.spec V c (With (After r0) e .top bodyC n0 n1 r) :=
  (Surface.piece hp bodyC_plain g.here h).mono fun _ ⟨h', t, m, s⟩ => ⟨⟨h', t, g.herd.same fun a ha => m a (List.mem_append_right _ ha),
    fun a ha => (s a ha).trans (g.same a ha)⟩, g.him.same fun a ha => m a (mem_of (by native_decide) ha)⟩

theorem With.draw (z : r0 0x70B = 0) (g : With (After r0) 0xAF10 .top bodyC n0 n1 r c) : Thru late.spec V c (With (After r0) 0xAF1C .top bodyC n0 n1 r) := by
  rcases g.him.either with o | ⟨_, e⟩
  · exact (Surface.piece out_draw bodyC_plain g.here g.tl).mono fun _ ⟨h', t, m, s⟩ => ⟨⟨h', t, g.herd.same fun a ha => m a (mem_of (by native_decide) ha),
      fun a ha => (s a ha).trans (g.same a ha)⟩, .inl (o.of (.inl (m _ (by native_decide))))⟩
  · exact g.piece tail_draw (g.tl.app fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, e, z])

theorem With.flag (z : r0 0x0E = 8) (g : With (After r0) 0xAF32 .top bodyC n0 n1 r c) : Thru late.spec V c (With (After r0) 0xAF35 .top bodyC n0 n1 r) := by
  rcases g.him.either with o | ⟨e, _⟩
  · exact g.piece out_flag (g.tl.app o.has)
  · exact g.piece tail_flag (g.tl.app (ctrl_has (e.trans z)))

theorem before_his {B : List UInt16} {L : Cells} {x y : Ram} (s : Follow.Still { held := his.filter (· != 0x0E) ++ B, loose := outC ++ L } x y) :
    Out y ∨ ∀ a ∈ his, y a = x a := by
  rcases s.2 (0x0E, outV) (List.mem_append_left _ (List.mem_singleton.2 rfl)) with e | e
  · refine .inr fun a ha => ?_
    by_cases z : a = 0x0E
    · subst z; exact e
    · exact s.1 a (List.mem_append_left _ (List.mem_filter.2 ⟨ha, by simpa using z⟩))
  · exact .inl e

theorem ctrl_plain : plain bodyC = true := by native_decide

theorem With.misc (z : r0 0x0E = 8) (g : With (After r0) 0xAF29 .top bodyC n0 n1 r c) : Thru late.spec V c (With (After r0) 0xAF2C .top bodyC n0 n1 r) := by
  obtain ⟨l, hl, hs, soft⟩ := state_soft g.herd.zero
  have go {m : Follow} {pre : Cells} (hp : miscOk m l pre = true) (h : Has pre c.p.ram) (hm : ∀ x y, m.Still x y → Softly allBut0 l x y)
      (f : ∀ y, m.Still c.p.ram y → Out y ∨ ∀ a ∈ his, y a = c.p.ram a) : Thru late.spec V c (With (After r0) 0xAF2C .top bodyC n0 n1 r) := by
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
        fate.elim .inl fun e => g.him.like e d0 fun d => Downed.same d o1⟩
  rcases g.him.either with o | ⟨e, _⟩
  · exact go (List.all_eq_true.1 out_misc l hl) o.has (fun x y s => ⟨s.1, fun d hd => s.2 d (List.mem_append_right _ hd)⟩)
      fun y s => .inl (o.of (s.2 (0x0E, outV) (List.mem_append_left _ (List.mem_singleton.2 rfl))))
  · exact go (List.all_eq_true.1 tail_misc l hl) (ctrl_has (e.trans z)) (fun x y s => ⟨fun a ha => s.1 a (List.mem_append_right _ ha), fun d hd => s.2 d (List.mem_append_right _ hd)⟩)
      fun y s => before_his s

theorem With.timer (z : r0 0x0E = 8) (g : With (After r0) 0xAF35 .top bodyC n0 n1 r c) : Thru late.spec V c (With (After r0) 0xAF38 .top bodyC n0 n1 r) := by
  have go {m : Follow} {pre : Cells} (hp : late.tripOk lightR (some (0xAF38, [bodyBox 0xAF38])) none m (cuts2 (leaves gone)) [ctrlBox 0xAF35 pre] [] = true)
      (h : Has pre c.p.ram) (hm : ∀ a ∈ allKept.held, a ∈ m.held) (f : ∀ y, m.Still c.p.ram y → Out y ∨ ∀ a ∈ his, y a = c.p.ram a) :
      Thru late.spec V c (With (After r0) 0xAF38 .top bodyC n0 n1 r) := by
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
      exact ⟨⟨h1, h2.unsort ctrl_plain, g.herd.same key.1, fun a ha => (same a ha).trans (g.same a ha)⟩, key.2.elim .inl fun e =>
        g.him.same fun a ha => (List.mem_append.1 ha).elim (e a) fun ha => key.1 a (mem_of (l := foes) (by native_decide) ha)⟩
  rcases g.him.either with o | ⟨e, _⟩
  · exact go out_timer o.has (fun _ h => h) fun y s => .inl (o.of (s.2 (0x0E, outV) (List.mem_singleton.2 rfl)))
  · exact go tail_timer (ctrl_has (e.trans z)) (fun _ h => List.mem_append_right _ h) fun y s => by
      rcases s.2 (0x0E, outV) (List.mem_singleton.2 rfl) with e | e
      · refine .inr fun a ha => ?_
        by_cases z : a = 0x0E
        · subst z; exact e
        · exact s.1 a (List.mem_append_left _ (List.mem_filter.2 ⟨ha, by simpa using z⟩))
      · exact .inl e

/-! ## The end, with the loader -/

theorem loaded_his {x y : Ram} (d : Did lateFams x y) : ∀ a ∈ his, y a = x a := by
  obtain ⟨F, hF, _, _, _, _, same⟩ := d
  exact clear_of same (List.all_eq_true.1 (by native_decide : (lateFams.all fun F => his.all fun a => decide (a < 0x800) && !inRanges F.writes a) = true) F hF)

/-- The loader leaves the slot alone, or puts the star flag into it. -/
theorem loaded_foe {j : Foe} (hj : j ∈ ([0, 1] : List Foe)) {x y : Ram} (d : Did lateFams x y) : (∀ a ∈ wholeOf j, y a = x a) ∨ Has (flagC j) y := by
  obtain ⟨F, hF, q, hq, pre, ⟨l, hl, post⟩, same⟩ := d
  have rst {w : List (UInt16 × UInt16)} (hw : (([0, 1] : List Foe).all fun j => (wholeOf j).all fun a => decide (a < 0x800) && !inRanges w a) = true)
      (s : ∀ a, a < 0x800 → inRanges w a = false → y a = x a) : ∀ a ∈ wholeOf j, y a = x a := clear_of s (List.all_eq_true.1 hw j hj)
  simp only [lateFams, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hF
  rcases hF with rfl | rfl | rfl | ⟨k, _, rfl⟩
  · exact .inl (rst (by native_decide) same)
  · exact .inl (rst (by native_decide) same)
  · exact .inl (rst (by native_decide) same)
  · obtain rfl := List.mem_singleton.1 hq
    by_cases e : j = k
    · subst e
      have new : Has (starNew j) y := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> exact Has.right post
      refine .inr fun d hd => ?_
      simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact new (onOf j, .set [1]) (by simp [starNew])
      · exact new (idOf j, .set [0x31]) (by simp [starNew])
    · refine .inl (clear_of same ?_)
      have := List.all_eq_true.1 (List.all_eq_true.1 (by native_decide : allSlots.all (fun k => allSlots.all fun j => j == k ||
          (wholeOf j).all fun a => decide (a < 0x800) && !inRanges (lateWrites ++ slotCellsOf k) a) = true) k (List.mem_finRange k)) j (List.mem_finRange j)
      have f : (starFam k).writes = lateWrites ++ slotCellsOf k := rfl
      rw [f]; simpa [e] using this
theorem Downed.loaded {j : Foe} (hj : j ∈ ([0, 1] : List Foe)) {x y : Ram} (d : Did lateFams x y) (h : Downed j x) : Downed j y :=
  (loaded_foe hj d).elim (Downed.same h) fun f => .inr (.inl f)

theorem With.finish (g : With (After r0) 0xAF67 .top bodyC n0 n1 r c) : Thru late.spec V c (late.Ran (fun _ r' => Herd n0 n1 r' ∧ After r0 r') r) := by
  have Q0 : Herd n0 n1 c.p.ram ∧ After r0 c.p.ram := ⟨g.herd, g.him⟩
  have st {x y : Ram} (s : ownAll.Still x y) (q : Herd n0 n1 x ∧ After r0 x) : Herd n0 n1 y ∧ After r0 y :=
    ⟨q.1.same fun a ha => s.1 a (List.mem_append_right _ ha), q.2.same fun a ha => s.1 a (mem_of (by native_decide) ha)⟩
  have ld {x y : Ram} (d : Did lateFams x y) (q : Herd n0 n1 x ∧ After r0 x) : Herd n0 n1 y ∧ After r0 y :=
    ⟨q.1.loaded d, q.2.like (loaded_his d) (Downed.loaded (by decide) d) (Downed.loaded (by decide) d)⟩
  refine (Area.trip late_limits (Area.routine late_loader) ownEnd _ _ _ _ tail_end (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (g.here.fit g.tl.sort)
    (Needs2.inv (fun r => Herd n0 n1 r ∧ After r0 r) (fun m' hm x y s => by
        have : m' = ownAll := by simpa [ownEnd] using hm
        subst this; exact st s)
      (fun j hj x y ef k => by rw [List.mem_singleton.1 hj] at ef; exact ld ef k)
      (fun j hj x k => by rw [List.mem_singleton.1 hj]; exact k.1.six) Q0)).mono fun c5 T => ?_
  cases T with
  | done a b d e s' t' =>
    refine ⟨a, b, d, e, fun i hi => (s' i hi).trans (g.same i hi), ?_⟩
    exact Trip.inv (fun r => Herd n0 n1 r ∧ After r0 r) (fun m' hm x y s => by
        have : m' = ownAll := by simpa [ownEnd, effs2] using hm
        subst this; exact st s)
      (fun j hj x y ef k => by
        have hj : j = (.opt, lateLoadJ.eff, ownAll) := by simpa [ownEnd, effs2] using hj
        subst hj; exact ld ef k) t' Q0
  | fit l e => cases e

/-- **From behind the sixth turn to the end of the handler.** -/
theorem tail_hit (z : r0 0x0E = 8) (z' : r0 0x70B = 0) (g : With (After r0) 0xAF08 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r c) :
    Thru late.spec V c (late.Ran (fun _ r' => Herd n0 n1 r' ∧ After r0 r') r) := by
  refine (g.piece tail_floatey g.tl).bind fun c1 g1 => ?_
  refine (g1.draw z').bind fun c2 g2 => ?_
  refine (g2.piece tail_blocks g2.tl).bind fun c3 g3 => ?_
  refine (g3.misc z).bind fun c4 g4 => ?_
  refine (g4.piece tail_whirl g4.tl).bind fun c5 g5 => ?_
  refine (g5.flag z).bind fun c6 g6 => ?_
  refine (g6.timer z).bind fun c7 g7 => ?_
  exact (g7.piece tail_colour g7.tl).bind fun c8 g8 => g8.finish

#print axioms tail_hit
end Smb.Level.Surface.Hits
