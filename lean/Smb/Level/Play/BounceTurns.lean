import Smb.Level.Play.BounceFoes
import Smb.Level.Play.ShrinkRead

/-!
# The six turns, one after the other

`foes_pass`: from `$AEF6` to `$AF10` the struck blocks stay as they are, and the first picture buffer too unless the frame is `Loud`. The checks are the fields of `FoesOk` (see `BounceFoes`).
-/
namespace Smb.Level.Play.Bounce
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play.Idle Smb.Level.Play.Shrink

/-- One piece of a frame, from a box to the boxes `last`. -/
theorem go {hints : String} {last : UInt16 × List Box} {m : Follow} {js : List (Station passing)} {b : Box}
    (ok : passing.tripOk hints (some last) none m (cuts2 js) [b] [] = true) (no : ∀ e ∈ effs2 js, e.1 ≠ .gate) (free : ∀ j ∈ js, ∀ r, j.2.1.need r)
    {c : Plan.Core} (f : passing.Fit b c) :
    Thru passing.spec [] c fun c' => (∃ y ∈ last.2, passing.Fit y c') ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧ Trip false true m (effs2 js) c.p.ram c'.p.ram := by
  refine (Thru.drop (Area.trip passing_limits (Area.routine passing_loader) js _ _ _ _ ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f (Needs2.trivial free _))).mono fun c' T => ?_
  cases T with
  | done _ _ _ _ _ t => exact (Trip.not_whole t no).elim
  | fit l e box same t => obtain rfl := Option.some.inj e; exact ⟨box, same, t⟩

/-- Between two pieces: `$746` is 0, and what `bodyC` says. -/
structure Stand (pc : UInt16) (x : VS) (c : Plan.Core) : Prop where
  here : At pc 0xF9 c
  flags : c.p.regs.p &&& 0x3C = 0x24
  mem : passing.Mem c.p.ram
  x : x.mem c.p.regs.x = true
  body : ∀ d ∈ standC, d.2.mem (c.p.ram d.1) = true

theorem Stand.fit {pc : UInt16} {x : VS} {l : Cells} {c : Plan.Core} (h : Stand pc x c) (k : ∀ d ∈ l, d.2.mem (c.p.ram d.1) = true) : passing.Fit (slotBox pc x l) c :=
  ⟨h.here.code, h.here.nmiOff, ⟨h.here.pc, h.here.sp, rfl, h.x, rfl, flags_mem _ h.flags, h.here.i, h.here.bad, fun d hd => by
    have hd := mem_sorted hd
    exact (List.mem_append.1 hd).elim (k d) (h.body d), h.mem.glob, fun _ _ => rfl⟩, h.mem⟩

/-- `sorted` drops nothing. -/
def whole (l : Cells) : Bool := (l ++ standC).all fun d => (sorted (l ++ standC)).any fun e => e.1 == d.1 && e.2.sub d.2

theorem Stand.of_fit {pc : UInt16} {x : VS} {l : Cells} {c : Plan.Core} (hp : whole l = true) (f : passing.Fit (slotBox pc x l) c) :
    Stand pc x c ∧ ∀ d ∈ l, d.2.mem (c.p.ram d.1) = true := by
  have k : ∀ d ∈ l ++ standC, d.2.mem (c.p.ram d.1) = true := fun d hd => by
    obtain ⟨e, he, k⟩ := List.any_eq_true.1 (List.all_eq_true.1 hp d hd)
    simp only [Bool.and_eq_true, beq_iff_eq] at k
    rw [← k.1]; exact VS.sub_sound k.2 (f.hold.cells e he)
  exact ⟨⟨⟨f.hold.pc, f.code, f.hold.bad, f.hold.i, f.ctrl, f.hold.sp⟩, mem_flags _ f.hold.p, f.mem, f.hold.x, fun d hd => k d (List.mem_append_right _ hd)⟩,
    fun d hd => k d (List.mem_append_left _ hd)⟩

/-- Behind a stretch that writes none of the cells of `body`. -/
theorem Stand.of_cross {pc pc' : UInt16} {x x' : VS} {w : List (UInt16 × UInt16)} {c c' : Plan.Core} (h : Stand pc x c) (a : passing.Across pc' 0xF9 w c.p.ram c')
    (hx : x'.mem c'.p.regs.x = true) (hw : (standC.all fun d => decide (d.1 < 0x800) && !inRanges w d.1) = true) : Stand pc' x' c' :=
  ⟨a.here, a.flags, a.mem, hx, fun d hd => by
    have := List.all_eq_true.1 hw d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    rw [a.same _ this.1 this.2]; exact h.body d hd⟩

/-! ## Loud frames -/

/-- Something may have written to the first picture buffer: a score, whose number has gone on from `$2B`, or a change of his colours. -/
def Loud (r r' : Ram) : Prop := (∃ k, r (numT k) = 0x2B ∧ r' (numT k) ≠ 0x2B) ∨ r' 0x747 = 0xFF

/-- In front of turn `k`, from the state `r` at `$AEF6`. -/
structure Passed (k : Nat) (r r' : Ram) : Prop where
  keep : ∀ a ∈ keptL, r' a = r a
  time : ∀ j : Foe, k ≤ j.val → r' (numT j) = r (numT j) ∨ r' (numT j) = 0x30
  buf : r' 0x300 = r 0x300 ∧ r' 0x301 = r 0x301 ∨ Loud r r'

theorem still_747 {m : Follow} (h : (0x747, .set [0xFF]) ∈ m.loose) {x y : Ram} (s : m.Still x y) (e : x 0x747 = 0xFF) : y 0x747 = 0xFF :=
  (s.2 _ h).elim (fun k => k.trans e) one_mem.1
theorem loose_time (j : Foe) : (numT j, VS.set [0x30]) ∈ looseC := List.mem_append_left _ (List.mem_map.2 ⟨j, mem_foeSlots j, rfl⟩)

theorem Passed.still {m : Follow} (hh : ∀ a ∈ keptL, a ∈ m.held) (hl : m.loose = looseC) {k : Nat} {r x y : Ram} (p : Passed k r x) (s : m.Still x y)
    (b : y 0x300 = x 0x300 ∧ y 0x301 = x 0x301 ∨ y 0x747 = 0xFF) : Passed k r y := by
  refine ⟨fun a ha => (s.1 a (hh a ha)).trans (p.keep a ha), fun j hj => ?_, ?_⟩
  · rcases s.2 _ (hl ▸ loose_time j) with e | e
    · exact (p.time j hj).imp e.trans e.trans
    · exact .inr (one_mem.1 e)
  · rcases b with b | b
    · rcases p.buf with q | q
      · exact .inl ⟨b.1.trans q.1, b.2.trans q.2⟩
      · exact .inr (q.imp (fun ⟨j, a, n⟩ => ⟨j, a, (s.2 _ (hl ▸ loose_time j)).elim (fun e => by rw [e]; exact n) fun e => by rw [one_mem.1 e]; decide⟩) (still_747 (hl ▸ List.mem_append_right _ (List.mem_singleton.2 rfl)) s))
    · exact .inr (.inr b)

theorem Passed.quiet {k : Nat} {r x y : Ram} (p : Passed k r x) (s : quietM.Still x y) : Passed k r y :=
  p.still (m := quietM) (fun _ h => List.mem_append_left _ h) rfl s (.inl ⟨s.1 _ (List.mem_append_right _ (by simp)), s.1 _ (List.mem_append_right _ (by simp))⟩)

theorem colour_out : (keptL ++ foeSlots.map numT).all (fun a => decide (a < 0x800) && !inRanges colourW a) = true := by decide

theorem colour_eff {k : Foe} {x y : Ram} (e : Crossed colourW (colourCase k) x y) : y 0x747 = 0xFF ∧ ∀ a ∈ keptL ++ foeSlots.map numT, y a = x a := by
  obtain ⟨⟨l, hl, post⟩, same⟩ := e
  obtain rfl := List.mem_singleton.1 hl
  refine ⟨one_mem.1 (post (0x747, .set [0xFF]) (List.mem_singleton.2 rfl)), fun a ha => ?_⟩
  have := List.all_eq_true.1 colour_out a ha
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
  exact same a this.1 this.2

theorem Passed.colours {k : Nat} {i : Foe} {r x y : Ram} (p : Passed k r x) (t : Trip false true quietM (effs2 (colourJs i)) x y) : Passed k r y := by
  refine Trip.run (Q := Passed k r) (fun y s => p.quiet s) (fun s hs x y z p e t => ?_) t
  have : s.2.1 = Crossed colourW (colourCase i) ∧ s.2.2 = loudM := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs
    unfold colourJs at hj
    split at hj
    · rename_i five
      subst five
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hj
      subst hj; exact ⟨rfl, rfl⟩
  rw [this.1] at e; rw [this.2] at t
  obtain ⟨e7, o⟩ := colour_eff e
  have q : Passed k r y := ⟨fun a ha => (o a (List.mem_append_left _ ha)).trans (p.keep a ha), fun j hj => by
    rw [o _ (List.mem_append_right _ (List.mem_map.2 ⟨j, mem_foeSlots j, rfl⟩))]; exact p.time j hj, .inr (.inr e7)⟩
  exact q.still (m := loudM) (fun _ h => h) rfl t (.inr (still_747 (m := loudM) (List.mem_append_right _ (List.mem_singleton.2 rfl)) t e7))

/-! ## One turn -/

structure FoesOk : Prop where
  first : ∃ h, passing.tripOk h (some (0xAF05, [foeBox 0 0xAF05 0])) none quietM [] [slotBox 0xAEF6 .top (coolC 0)] [] = true
  foe : ∀ k, foeOk k = true
  num : ∀ k, ∃ h, numOk h k (numCases k) = true
  score : ∀ k, ∃ h, numOk h k (scoreCases k) = true

theorem foot_whole : (foeSlots.all fun k => whole (footC k ++ coolC (k.val + 1))) = true := by native_decide
theorem zero_whole : whole (footC 0 ++ coolC 0) = true := by native_decide
theorem num_cool : (foeSlots.all fun k => (coolC (k.val + 1)).all fun d => decide (d.1 < 0x800) && !inRanges (scoreW k) d.1) = true := by native_decide
theorem num_body : (foeSlots.all fun k => standC.all fun d => decide (d.1 < 0x800) && !inRanges (scoreW k) d.1) = true := by native_decide
theorem num_kept : (foeSlots.all fun k => (0x747 :: keptL ++ (foeSlots.filter (· != k)).map numT).all fun a => decide (a < 0x800) && !inRanges (scoreW k) a) = true := by native_decide
theorem num_buf : (foeSlots.all fun k => !inRanges (numW k) 0x300 && !inRanges (numW k) 0x301) = true := by native_decide
theorem saved_out : (foeSlots.all fun k => saved.all fun a => decide (a < 0x800) && !inRanges (scoreW k) a) = true := by native_decide

theorem num_wide {k : Foe} {a : UInt16} (h : inRanges (scoreW k) a = false) : inRanges (numW k) a = false := by
  simp only [scoreW, inRanges, List.any_append, Bool.or_eq_false_iff] at h ⊢; exact h.1

theorem free_colours (k : Foe) : ∀ j ∈ colourJs k, ∀ r, j.2.1.need r := by
  intro j hj r
  unfold colourJs at hj
  split at hj
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> exact True.intro
  · simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hj
    subst hj; exact True.intro
theorem opt_colours (k : Foe) : ∀ e ∈ effs2 (colourJs k), e.1 ≠ .gate := by
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
  unfold colourJs at hj
  split at hj
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> exact Kind.noConfusion
  · simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hj
    subst hj; exact Kind.noConfusion

/-- There are no fireworks in the slots from `n` on. -/
def Cool (n : Nat) (r : Ram) : Prop := ∀ d ∈ coolC n, d.2.mem (r d.1) = true

/-- **The turn of slot `k`.** -/
theorem foe_turn (F : FoesOk) (k : Foe) {r : Ram} {c : Plan.Core} (h : Stand 0xAF05 (.set [k.x]) c) (h8 : c.p.ram 8 = k.x) (cool : Cool k.val c.p.ram) (p : Passed k.val r c.p.ram) :
    Thru passing.spec [] c fun c' => Stand (numNext k) (.set [k.x + 1]) c' ∧ (k ≠ 5 → c'.p.ram 8 = k.x + 1) ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧ Cool (k.val + 1) c'.p.ram ∧ Passed (k.val + 1) r c'.p.ram := by
  refine (go (F.foe k) (opt_colours k) (free_colours k) (h.fit (l := footC k ++ coolC k.val) fun d hd => (List.mem_append.1 hd).elim (fun hd => by rw [List.mem_singleton.1 hd]; exact one_mem.2 h8) (cool d))).bind fun c1 ⟨⟨y, hy, f⟩, s1, t⟩ => ?_
  obtain rfl := List.mem_singleton.1 hy
  obtain ⟨h1, l1⟩ := Stand.of_fit (List.all_eq_true.1 foot_whole k (mem_foeSlots k)) f
  have p1 := p.colours t
  have e8 : c1.p.ram 8 = k.x := one_mem.1 (l1 (8, .set [k.x]) (List.mem_append_left _ (List.mem_singleton.2 rfl)))
  obtain ⟨hh, ok⟩ := F.num k
  obtain ⟨hs, oks⟩ := F.score k
  have kept := List.all_eq_true.1 num_kept k (mem_foeSlots k)
  have out {a : UInt16} (ha : a ∈ 0x747 :: keptL ++ (foeSlots.filter (· != k)).map numT) : a < 0x800 ∧ inRanges (scoreW k) a = false := by
    have := List.all_eq_true.1 kept a ha
    simpa only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] using this
  have svd : ∀ a ∈ saved, a < 0x800 ∧ inRanges (scoreW k) a = false := fun a ha => by
    have := List.all_eq_true.1 (List.all_eq_true.1 saved_out k (mem_foeSlots k)) a ha
    simpa only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] using this
  -- what every case gives
  have fin {w : List (UInt16 × UInt16)} {c' : Plan.Core} (a : passing.Across (numNext k) 0xF9 w c1.p.ram c') (hw : ∀ i, inRanges (scoreW k) i = false → inRanges w i = false)
      (hx : (VS.set [k.x + 1]).mem c'.p.regs.x = true) (post : ∀ d ∈ thenC k, d.2.mem (c'.p.ram d.1) = true)
      (b : c'.p.ram 0x300 = c1.p.ram 0x300 ∧ c'.p.ram 0x301 = c1.p.ram 0x301 ∨ c1.p.ram (numT k) = 0x2B ∧ c'.p.ram (numT k) ≠ 0x2B)
      (new : c1.p.ram (numT k) = 0x30 → c'.p.ram (numT k) ≠ 0x2B) :
      Stand (numNext k) (.set [k.x + 1]) c' ∧ (k ≠ 5 → c'.p.ram 8 = k.x + 1) ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧ Cool (k.val + 1) c'.p.ram ∧ Passed (k.val + 1) r c'.p.ram := by
    have same {i : UInt16} (hi : i ∈ 0x747 :: keptL ++ (foeSlots.filter (· != k)).map numT) : c'.p.ram i = c1.p.ram i := a.same i (out hi).1 (hw i (out hi).2)
    refine ⟨h1.of_cross a hx ?_, fun n => ?_, fun i hi => (a.same i (svd i hi).1 (hw i (svd i hi).2)).trans (s1 i hi), fun d hd => ?_, ⟨fun i hi => ?_, fun j hj => ?_, ?_⟩⟩
    · refine List.all_eq_true.2 fun d hd => ?_
      have := List.all_eq_true.1 (List.all_eq_true.1 num_body k (mem_foeSlots k)) d hd
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this ⊢
      exact ⟨this.1, hw _ this.2⟩
    · unfold thenC at post
      rw [ite_eq_right n] at post
      exact one_mem.1 (post _ (List.mem_singleton.2 rfl))
    · have := List.all_eq_true.1 (List.all_eq_true.1 num_cool k (mem_foeSlots k)) d hd
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
      rw [a.same _ this.1 (hw _ this.2)]; exact l1 d (List.mem_append_right _ hd)
    · rw [same (List.mem_append_left _ (List.mem_cons_of_mem _ hi))]; exact p1.keep i hi
    · rw [same (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_filter.2 ⟨mem_foeSlots j, by simp only [bne_iff_ne, ne_eq]; intro e; subst e; omega⟩, rfl⟩))]
      exact p1.time j (by omega)
    · rcases b with b | b
      · rcases p1.buf with q | q
        · exact .inl ⟨b.1.trans q.1, b.2.trans q.2⟩
        · rcases q with ⟨j, two, n⟩ | e
          · refine .inr (.inl ⟨j, two, ?_⟩)
            by_cases ej : j = k
            · subst ej
              exact new ((p1.time j (Nat.le_refl _)).resolve_left fun e => n (e.trans two))
            · rw [same (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_filter.2 ⟨mem_foeSlots j, by simpa using ej⟩, rfl⟩))]; exact n
          · exact .inr (.inr ((same (List.mem_append_left _ List.mem_cons_self)).trans e))
      · refine .inr (.inl ⟨k, ?_, b.2⟩)
        have b := b.1
        rcases p1.time k (Nat.le_refl _) with e | e
        · exact e ▸ b
        · rw [e] at b; exact absurd b (by decide)
  have pre {l : Cells} (hl : ∀ d ∈ l, d.2.mem (c1.p.ram d.1) = true) : ∀ d ∈ footC k ++ l, d.2.mem (c1.p.ram d.1) = true := fun d hd =>
    (List.mem_append.1 hd).elim (fun hd => l1 d (List.mem_append_left _ hd)) (hl d)
  have one {a : UInt16} {v : VS} (h : v.mem (c1.p.ram a) = true) : ∀ d ∈ ([(a, v)] : Cells), d.2.mem (c1.p.ram d.1) = true := fun d hd => by rw [List.mem_singleton.1 hd]; exact h
  have bufs := List.all_eq_true.1 num_buf k (mem_foeSlots k)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at bufs
  have quiet {l : Cells} (hl : ∀ d ∈ l, d.2.mem (c1.p.ram d.1) = true) (hq : (numW k, numCase k l) ∈ numCases k) (n30 : c1.p.ram (numT k) ≠ 0x30) := Thru.drop
    ((Area.cross ok hq h1.here h1.flags h1.x (pre hl) h1.mem).mono fun c' ⟨a, x, l', hl', post⟩ => fin a (fun _ => num_wide) x (List.mem_singleton.1 hl' ▸ post)
      (.inl ⟨a.same _ (by decide) bufs.1, a.same _ (by decide) bufs.2⟩) (fun e => absurd e n30))
  rcases Nat.lt_trichotomy (c1.p.ram (numT k)).toNat 0x2B with e | e | e
  · exact quiet (l := [(numT k, bytes (· < 0x2B))]) (one (mem_bytes.2 (decide_eq_true (UInt8.lt_iff_toNat_lt.2 e)))) (by simp [numCases]) fun h => by rw [h] at e; exact absurd e (by decide)
  · have e : c1.p.ram (numT k) = 0x2B := UInt8.toNat_inj.1 e
    have n30 : c1.p.ram (numT k) ≠ 0x30 := by rw [e]; decide
    by_cases z : c1.p.ram (numAt k) = 0
    · exact quiet (l := haltC k) (fun d hd => by
        simp only [haltC, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact one_mem.2 e
        · exact one_mem.2 z) (by simp [numCases]) n30
    · refine Thru.drop ((Area.cross oks (w := scoreW k) (q := ⟨footC k ++ movesC k, [(numT k, .set [0x2A]) :: thenC k]⟩) (by simp [scoreCases]) h1.here h1.flags h1.x
        (pre fun d hd => ?_) h1.mem).mono fun c' ⟨a, x, l', hl', post⟩ => ?_)
      · simp only [movesC, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact one_mem.2 e
        · exact mem_bytes.2 (by simpa using z)
      · obtain rfl := List.mem_singleton.1 hl'
        have m := one_mem.1 (post (numT k, .set [0x2A]) List.mem_cons_self)
        exact fin a (fun _ h => h) x (fun d hd => post d (List.mem_cons_of_mem _ hd)) (.inr ⟨e, by rw [m]; decide⟩) fun h => absurd h n30
  · by_cases n30 : c1.p.ram (numT k) = 0x30
    · refine Thru.drop ((Area.cross ok (w := numW k) (q := ⟨footC k ++ [(numT k, .set [0x30])], [(numT k, .set [0x2F, 0x30]) :: thenC k]⟩) (by simp [numCases]) h1.here h1.flags h1.x
        (pre (one (one_mem.2 n30))) h1.mem).mono fun c' ⟨a, x, l', hl', post⟩ => ?_)
      obtain rfl := List.mem_singleton.1 hl'
      have m := post (numT k, .set [0x2F, 0x30]) List.mem_cons_self
      exact fin a (fun _ => num_wide) x (fun d hd => post d (List.mem_cons_of_mem _ hd)) (.inl ⟨a.same _ (by decide) bufs.1, a.same _ (by decide) bufs.2⟩) fun _ h => by
        have m : (VS.set [0x2F, 0x30]).mem (c'.p.ram (numT k)) = true := m
        rw [h] at m; revert m; decide
    · exact quiet (l := [(numT k, bytes fun n => 0x2B < n && n != 0x30)]) (one (mem_bytes.2 (by simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]; exact ⟨UInt8.lt_iff_toNat_lt.2 e, n30⟩)))
        (by simp [numCases]) n30

/-- **All six.** -/
theorem foes_pass (F : FoesOk) {c : Plan.Core} (h : Stand 0xAEF6 .top c) (cool : Cool 0 c.p.ram) :
    Thru passing.spec [] c fun c' => Stand 0xAF10 .top c' ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧ Passed 6 c.p.ram c'.p.ram := by
  obtain ⟨hh, ok⟩ := F.first
  refine (go (js := []) ok (by simp [effs2]) (by simp) (h.fit (l := coolC 0) cool)).bind fun c0 ⟨⟨y, hy, f⟩, s0, t⟩ => ?_
  obtain rfl := List.mem_singleton.1 hy
  obtain ⟨h0, l0⟩ := Stand.of_fit zero_whole f
  have p0 : Passed 0 c.p.ram c0.p.ram := Passed.quiet ⟨fun _ _ => rfl, fun _ _ => .inl rfl, .inl ⟨rfl, rfl⟩⟩ t.2
  have e0 : c0.p.ram 8 = Foe.x 0 := one_mem.1 (l0 (8, .set [Foe.x 0]) (List.mem_append_left _ (List.mem_singleton.2 rfl)))
  have k0 : Cool 0 c0.p.ram := fun d hd => l0 d (List.mem_append_right _ hd)
  refine (foe_turn F 0 h0 e0 k0 p0).bind fun c1 ⟨h1, e1, s1, k1, p1⟩ => ?_
  refine (foe_turn F 1 h1 (e1 (by decide)) k1 p1).bind fun c2 ⟨h2, e2, s2, k2, p2⟩ => ?_
  refine (foe_turn F 2 h2 (e2 (by decide)) k2 p2).bind fun c3 ⟨h3, e3, s3, k3, p3⟩ => ?_
  refine (foe_turn F 3 h3 (e3 (by decide)) k3 p3).bind fun c4 ⟨h4, e4, s4, k4, p4⟩ => ?_
  refine (foe_turn F 4 h4 (e4 (by decide)) k4 p4).bind fun c5 ⟨h5, e5, s5, k5, p5⟩ => ?_
  exact (foe_turn F 5 h5 (e5 (by decide)) k5 p5).mono fun c6 ⟨h6, _, s6, _, p6⟩ => ⟨⟨h6.here, h6.flags, h6.mem, rfl, h6.body⟩,
    fun a ha => (((((((s6 a ha).trans (s5 a ha)).trans (s4 a ha)).trans (s3 a ha)).trans (s2 a ha)).trans (s1 a ha)).trans (s0 a ha)), p6⟩

#print axioms foes_pass
end Smb.Level.Play.Bounce
