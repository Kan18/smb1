import Smb.Level.Play.BounceTails
import Smb.Level.Surface.StrikeKit
import Smb.Level.Surface.LastFrame
import Smb.Level.Surface.LastLeg
import Smb.Level.Play.PerchFront
import Smb.Level.Play.ShrinkEnds

/-!
# A frame with or without a strike

`Kit.Checks.body`: a frame from normal control or while he is hurt. It is paused and leaves the blocks alone; or nothing was struck, and it does a `Turn` (`BounceDue`); or a block was struck, and both slots
have `Life` behind it (`Went`). The first half is checked in the kit's area; at `$AEF6` its memory condition and the timer's cells give that of `passing`, whose second half is `passing_tail`.
-/
namespace Smb.Level.Surface.Strike
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Bed
open Bounce (Two Life maxRuns slotL slotLs steadyL Struck quietC Loud Tail Turn Cool Stand)

variable {S : Prop} {r s x y : Ram}

/-- Where he is, the picture's count and his own: a paused frame leaves them alone. -/
def restL : List UInt16 := [0x71A, 0x71C, 0x6D, 0x86, 0x400, 9, 0x747]

/-- **What a frame does to the blocks.** `S` is what is known where a block can be struck. The frame behind the hit counts `$747` down. -/
inductive Went (S : Prop) (r r' : Ram) : Prop
  | paused (same : ∀ k, ∀ a ∈ slotL, r' (Bounce.nth a k) = r (Bounce.nth a k)) (sent : r' 0x773 = 0) (rest : ∀ a ∈ restL, r' a = r a)
  | turn (t : Turn (¬ Loud r r') r r') (ran : r 0x747 = 0xFF → r' 0x747 ≠ 0xFF)
  | struck (at_ : S) (life : ∀ k, Life k maxRuns r')

/-! ## Up to the enemies -/

/-- Nothing was struck; or a block was. `s` is the RAM behind the uploads. -/
inductive Here (S : Prop) (s a : Ram) : Prop
  | quiet (same : ∀ i ∈ moreL ++ bufL, a i = s i)
  | blow (at_ : S) (life : ∀ k, Life k maxRuns a) (steady : ∀ i ∈ steadyL, a i = s i) (clear : ∀ d ∈ quietC, d.2.mem (a d.1) = true)

theorem slot_more {k : Two} {i : UInt16} (h : i ∈ slotLs) : Bounce.nth i k ∈ moreL :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨k, Bounce.two_mem k, List.mem_map.2 ⟨i, h, rfl⟩⟩))
theorem steady_more {i : UInt16} (h : i ∈ steadyL) : i ∈ moreL := List.mem_append_left _ (List.mem_append_right _ h)
theorem clear_more {d : UInt16 × VS} (h : d ∈ quietC) : d.1 ∈ moreL := by
  refine List.mem_append_right _ ?_
  rcases List.mem_append.1 h with h | h
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h; exact List.mem_append_left _ ha
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h; exact List.mem_append_right _ ha

theorem Here.life {a : Ram} (h : Here S s a) (l : ∀ k, Life k maxRuns s) : ∀ k, Life k maxRuns a := by
  cases h with
  | quiet same => exact fun k => (l k).congr fun i hi => same _ (List.mem_append_left _ (slot_more (by revert i; decide)))
  | blow _ life _ _ => exact life
theorem Here.steady {a : Ram} (h : Here S s a) : ∀ i ∈ steadyL, a i = s i := by
  cases h with
  | quiet same => exact fun i hi => same i (List.mem_append_left _ (steady_more hi))
  | blow _ _ st _ => exact st
theorem Here.clear {a : Ram} (h : Here S s a) (c : ∀ d ∈ quietC, d.2.mem (s d.1) = true) : ∀ d ∈ quietC, d.2.mem (a d.1) = true := by
  cases h with
  | quiet same => exact fun d hd => by rw [same _ (List.mem_append_left _ (clear_more hd))]; exact c d hd
  | blow _ _ _ c => exact c

/-- Cells that stay keep it. -/
theorem Here.same (h : Here S s x) (e : ∀ i ∈ moreL ++ bufL, y i = x i) : Here S s y := by
  have e' : ∀ i ∈ moreL, y i = x i := fun i hi => e i (List.mem_append_left _ hi)
  cases h with
  | quiet same => exact .quiet fun i hi => (e i hi).trans (same i hi)
  | blow q life st c =>
    refine .blow q (fun k => (life k).congr fun i hi => e' _ (slot_more (by revert i; decide))) (fun i hi => (e' i (steady_more hi)).trans (st i hi)) fun d hd => ?_
    rw [e' _ (clear_more hd)]; exact c d hd
theorem Here.hit (h : Here S s x) (q : S) (l : ∀ k, Life k maxRuns s) (t : Struck x y) (e : ∀ i ∈ moreL, r i = y i) : Here S s r := by
  refine .blow q (fun k => (t.life (h.life l) k).congr fun i hi => e _ (slot_more (by revert i; decide))) (fun i hi => (e i (steady_more hi)).trans ((t.same i hi).trans (h.steady i hi)))
    fun d hd => by rw [e _ (clear_more hd)]; exact t.quiet d hd

theorem more_low : ∀ i ∈ moreL ++ bufL, i < 0x800 ∧ inRanges moveRanges i = false ∧ i ≠ 9 ∧ i ≠ 0x747 := by decide
theorem more_held {m : Follow} {i : UInt16} (h : i ∈ moreL ++ bufL) : i ∈ (more m).held := List.mem_append_right _ h

variable {A : Area} {K : Kit A}

theorem strikes_here (hS : K.blow ≠ [] → S) {m : Follow} (hm : ∀ i ∈ moreL ++ bufL, i ∈ m.held) (h : Here S s x) (l : ∀ k, Life k maxRuns s) (t : Trip false true m (effs2 K.strikes) x y) : Here S s y := by
  refine Trip.run (Q := Here S s) (fun y st => h.same fun i hi => st.1 i (hm i hi)) (fun e he x y z q ef st => ?_) t
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hj
  exact q.hit (hS fun z => by rw [z] at hu; cases hu) l ((K.blows u hu).2 x y ef) st.1

/-- The first three stations leave all of it alone. -/
theorem three_here (hS : K.blow ≠ [] → S) {m : Follow} {J1 J2 : Joint A} (h1 : ∀ x y, J1.eff x y → ∀ i ∈ moreL ++ bufL, y i = x i) (h2 : ∀ x y, J2.eff x y → ∀ i ∈ moreL ++ bufL, y i = x i) (l : ∀ k, Life k maxRuns s)
    (t : Trip false true (more poised) (effs2 ((.must, pauseJoint A K.lim, more poised) :: (.gate, J1, more poised) :: (.each, J2, more m) :: K.strikes)) s y) : Here S s y := by
  obtain ⟨a, b, k1, k2, t⟩ := t.must
  have k2 : b = a := k2
  subst k2
  obtain ⟨a', b', k3, k4, t⟩ := t.goes
  obtain ⟨u, v, k5, k6, t⟩ := t.each
  refine strikes_here hS (m := more m) (fun i => more_held) (.quiet fun i hi => ?_) l t
  exact (h2 _ _ k6 i hi).trans ((k5.1 i (more_held hi)).trans ((h1 _ _ k4 i hi).trans ((k3.1 i (more_held hi)).trans (k1.1 i (more_held hi)))))
theorem lies_here (t : Trip false true (more waiting) (effs2 K.lies) s y) : Here S s y := by
  obtain ⟨a, b, k1, k2, t⟩ := t.must
  have k2 : b = a := k2
  subst k2
  obtain ⟨a', b', k3, k4, t⟩ := t.goes
  have k4 : Tocked a' b' := k4
  exact .quiet fun i hi => (t.2.1 i (more_held hi)).trans ((k4.2.2.2 i (more_low i hi).2.2.2 (more_low i hi).2.2.1).trans ((k3.1 i (more_held hi)).trans (k1.1 i (more_held hi))))

/-! ## The seam -/

theorem timed_of {a : Ram} (T : Timed r) (st : ∀ i ∈ steadyL, a i = r i) (c : ∀ d ∈ quietC, d.2.mem (a d.1) = true) (go : a 0x0E ≠ 0) : Timed a := by
  refine ⟨⟨?_, ?_, ?_⟩, fun i hi => ?_, fun i hi => ?_, go⟩
  · rw [st _ (by decide)]; exact T.digits.hundreds
  · rw [st _ (by decide)]; exact T.digits.tens
  · rw [st _ (by decide)]; exact T.digits.ones
  · simpa [VS.mem] using c (i, .set [0]) (List.mem_append_left _ (List.mem_map.2 ⟨i, hi, rfl⟩))
  · exact slotBound_mem.1 (c (i, slotBound) (List.mem_append_right _ (List.mem_map.2 ⟨i, hi, rfl⟩)))
theorem clear_of (T : Timed r) : ∀ d ∈ quietC, d.2.mem (r d.1) = true := fun d hd => by
  rcases List.mem_append.1 hd with hd | hd
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hd; simp [VS.mem, T.clear i hi]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hd; exact slotBound_mem.2 (T.slots i hi)

theorem to_passing {a : Ram} (m : last.Mem a) (T : Timed a) : passing.Mem a := passing_mem.2 (Area.clock_of last_fits m T)

theorem roam_boxes : (lastRoam.all fun b => (bodyC.all fun d => b.cells.any fun e => e.1 == d.1 && e.2.sub d.2) && b.cells.any (fun e => e.1 == 0x0E && !e.2.mem 0) && b.pc == 0xAEF6 && b.s == 0xF9) = true := by native_decide

/-- What the head's boxes say at the enemies. -/
theorem at_enemies {c : Plan.Core} {b : Box} (hb : b ∈ lastRoam) (f : A.Fit b c) (m : passing.Mem c.p.ram) (z : c.p.ram 0x746 = 0) : Stand 0xAEF6 .top c := by
  have k := List.all_eq_true.1 roam_boxes b hb
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at k
  refine ⟨⟨f.hold.pc.trans k.1.2, f.code, f.hold.bad, f.hold.i, f.ctrl, f.hold.sp.trans k.2⟩, ?_, m, rfl, fun d hd => ?_⟩
  · have p : (lastRoam.all fun b => b.p.sub (.set flags)) = true := by native_decide
    exact mem_flags _ (VS.sub_sound (List.all_eq_true.1 p b hb) f.hold.p)
  · rcases List.mem_cons.1 hd with rfl | hd
    · simp [Idle.early, VS.mem, z]
    · obtain ⟨e, he, e1, e2⟩ := k.1.1.1 d hd
      rw [← e1]; exact VS.sub_sound e2 (f.hold.cells e he)
theorem going_at {c : Plan.Core} {b : Box} (hb : b ∈ lastRoam) (f : A.Fit b c) : c.p.ram 0x0E ≠ 0 := fun h => by
  have k := List.all_eq_true.1 roam_boxes b hb
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq, Bool.not_eq_true'] at k
  obtain ⟨e, he, e1, e2⟩ := k.1.1.2
  have := f.hold.cells e he
  rw [e1, h, e2] at this; cases this

/-! ## The frame -/

/-- What is asked for in front of a frame. -/
structure Front (r : Ram) : Prop where
  timed : Timed r
  task : r 0x746 = 0
  /-- No fireworks: they come behind the end of the level. -/
  cool : ∀ k : Foe, r k.kind ≠ 0x16
  hundred : Idle.hundreds.2.mem (r 0x7F8) = true
  life : ∀ k, Life k maxRuns r

variable {m : Follow} {js : List (Station A)} {st : Cells} {c : Plan.Core}

/-- **From the enemies on**, with `$747` where it has just been counted down. -/
theorem tail_ran {c : Plan.Core} {p : Prop} (h : Stand 0xAEF6 .top c) (cool : Cool 0 c.p.ram) (h1 : Idle.hundreds.2.mem (c.p.ram 0x7F8) = true) (l : ∀ k, Life k maxRuns c.p.ram) (sl : p → Shrink.Sleeps c.p.ram) :
    Thru passing.spec [] c (passing.Ran (fun r r' => Smb.Level.Play.Bounce.Tail r r' ∧ (p → r' 0x747 ≠ 0xFF)) c.p.ram) := by
  have x := Bounce.passing_tail h cool h1 l
  by_cases f : p
  · have m : Shrink.Mid 0xAEF6 0xF9 [] c := ⟨h.here, h.flags, h.mem, fun d hd => h.body d (List.mem_cons_of_mem _ hd)⟩
    refine (Thru.both_ends x (Shrink.ends m (sl f)) (fun _ q => q.here.pc) (fun _ q => q.here.pc)).mono fun c' ⟨q, e⟩ => ⟨q.here, q.flags, q.mem, q.two, q.same, q.rel, fun _ z => ?_⟩
    have k : c'.p.ram 0x747 = c.p.ram 0x747 := e.rel.same 0x747 (by decide)
    have := (sl f).high
    rw [← k, z] at this; exact absurd this (by decide)
  · exact x.mono fun c' q => ⟨q.here, q.flags, q.mem, q.two, q.same, q.rel, fun k => absurd k f⟩

theorem body (C : A.Heads (cells ++ bufL) st (0xAEF6, lastRoam) (more m) js) (start : A.startOk cells = true) (sp : A.spec = oneOne) (toL : ∀ {r}, A.Mem r → last.Mem r) (h : At 0x808F 0xFC c)
    (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (mm : A.Mem c.p.ram) (F : Front c.p.ram) (hst : ∀ d ∈ st, d.1 ∈ cells ∧ d.2.mem (c.p.ram d.1) = true)
    (n : ∀ s, (∀ i ∈ cells, s i = c.p.ram i) → Needs2 (more m) js s) (here : ∀ {s a}, (∀ k, Life k maxRuns s) → Trip false true (more m) (effs2 js) s a → Here S s a)
    (stop : ∀ {s a}, Trip true false (more m) (effs2 js) s a → (more m).Still s a) (rests : ∀ i ∈ restL, i ∈ m.held)
    (sl : c.p.ram 0x747 = 0xFF → ∀ {s a}, (∀ i ∈ cells, s i = c.p.ram i) → Trip false true (more m) (effs2 js) s a → Shrink.Sleeps a) :
    Thru passing.spec [] c (passing.Ran (Went S) c.p.ram) := by
  rw [passing_oneOne]
  have s1 := A.start_empty start h hf h2 mm
  rw [sp] at s1
  refine s1.bind fun c1 ⟨R, free⟩ => ?_
  have w1 {a : UInt16} (ha : a ∈ cells) : c1.p.ram a = c.p.ram a := R.same a (List.mem_append_right _ ha)
  have w0 {a : UInt16} (ha : a ∈ saved) : c1.p.ram a = c.p.ram a := R.same a (List.mem_append_left _ ha)
  have w2 {a : UInt16} (ha : a ∈ moreL) : c1.p.ram a = c.p.ram a := w1 (List.mem_append_right _ ha)
  have l1 : ∀ k, Life k maxRuns c1.p.ram := fun k => (F.life k).congr fun i hi => w2 (slot_more (by revert i; decide))
  have T1 : ∀ d ∈ quietC, d.2.mem (c1.p.ram d.1) = true := fun d hd => by rw [w2 (clear_more hd)]; exact clear_of F.timed d hd
  have s2 := C.run R.here R.flags R.mem R.empty R.first (fun d hd => by rw [w1 (hst d hd).1]; exact (hst d hd).2) (n _ fun i => w1)
  rw [sp] at s2
  refine s2.bind fun c2 H => ?_
  cases H with
  | halted t =>
    have k := (stop t.rel).1
    have e {i : UInt16} (hi : i ∈ moreL) : c2.p.ram i = c.p.ram i := (k i (more_held (List.mem_append_left _ hi))).trans (w2 hi)
    have H : Here S c1.p.ram c2.p.ram := .quiet fun i hi => k i (more_held hi)
    have go : c2.p.ram 0x0E ≠ 0 := by
      have : last.Mem c2.p.ram := toL t.mem
      intro z
      have g := this.glob 0x0E
      rw [z] at g
      have no : (gAt last.G 0x0E).mem 0 = false := by native_decide
      rw [no] at g; cases g
    have M := to_passing (toL t.mem) (timed_of F.timed (fun i hi => e (steady_more hi)) (H.clear T1) go)
    exact Thru.here t.here.bad (by have := t.mem.quiet C.limits; rwa [sp] at this) ⟨t.here, t.flags, M, t.two, fun a ha => (t.same a ha).trans (w0 ha),
      .paused (fun k a ha => e (slot_more (by revert a; decide))) ((k _ (more_held (by decide))).trans R.first)
        fun i hi => (k i (List.mem_append_left _ (rests i hi))).trans (w1 ((by decide : ∀ i ∈ restL, i ∈ cells) i hi))⟩
  | there box same t =>
    obtain ⟨y, hy, f⟩ := box
    have H : Here S c1.p.ram c2.p.ram := here l1 t
    have st' : ∀ i ∈ steadyL, c2.p.ram i = c.p.ram i := fun i hi => (H.steady i hi).trans (w2 (steady_more hi))
    have L := toL f.mem
    have M := to_passing L (timed_of F.timed st' (H.clear T1) (going_at hy f))
    have z : c2.p.ram 0x746 = 0 := (st' _ (by decide)).trans F.task
    have cool : Cool 0 c2.p.ram := Bounce.cool_of M fun k e => F.cool k ((st' k.kind (List.all_eq_true.1 (by decide : (foeSlots.all fun k : Foe => steadyL.contains k.kind) = true) k (mem_foeSlots k) |> List.contains_iff_mem.1)).symm.trans e)
    have x := tail_ran (p := c.p.ram 0x747 = 0xFF) (at_enemies hy f M z) cool (by rw [st' _ (by decide)]; exact F.hundred) (H.life l1) fun e => sl e (fun i => w1) t
    rw [passing_oneOne] at x
    refine x.mono fun c' E => ⟨E.here, E.flags, E.mem, E.two, fun a ha => (E.same a ha).trans ((same a ha).trans (w0 ha)), ?_⟩
    cases H with
    | blow q life _ _ => exact .struck q fun k => (E.rel.1.life k _ (life k)).mono (Nat.sub_le _ _)
    | quiet q =>
      have e {i : UInt16} (hi : i ∈ moreL) : c2.p.ram i = c.p.ram i := (q i (List.mem_append_left _ hi)).trans (w2 hi)
      have T := E.rel.1.turn_of (r := c.p.ram) (fun k i hi => e (slot_more (by revert i; decide))) (e (steady_more (by decide))) ((q _ (by decide)).trans R.first)
        fun ne => ⟨(q _ (by decide)).trans (free ne).1, (q _ (by decide)).trans (free ne).2⟩
      have lo : Loud c2.p.ram c'.p.ram ↔ Loud c.p.ram c'.p.ram := by
        have k : ∀ k : Foe, c2.p.ram (Bounce.numT k) = c.p.ram (Bounce.numT k) := fun k => st' _ (by revert k; decide)
        unfold Loud; simp only [k]
      rw [lo] at T
      exact .turn T E.rel.2

#print axioms body
end Smb.Level.Surface.Strike
