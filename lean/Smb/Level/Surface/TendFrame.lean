import Smb.Level.Surface.TendKit
import Smb.Level.Surface.SplitRoute

/-!
# What stays of the pole's flag, `$723`, `$783` and the loader's place in any frame

`Tended r`: `$783` is at most `$18`; `$723` is 0 while he is on the screen or over it; no block has a gift; the loader's place is known; and once call `poleCall` is behind it, the pole's flag is in the sixth slot,
at the top (`flagged`). `Tended.next`: a frame from `$0E` = 8 or `$A` keeps it, wherever he is, whatever his size, whether he moves or not, unless he has taken the pole or is dying.
`Checks` are the native checks (TendHead*, TendTail*).
-/
namespace Smb.Level.Surface.Tend
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Grab
open Map (Known)
open Home (loaderCells)

variable {r s r' x y : Ram} {c : Plan.Core} {i : Nat}

/-- The values of `$0E` in front, as they are checked. Behind the exit pipe nothing grows him, so 9 and `$C` do not occur. -/
def groups : List (List UInt8) := [[8], [0xA]]
def phases : List Phase := [before, between, behind]
structure Checks : Prop where
  heads : ∀ vs ∈ groups, headOk vs = true
  tails : ∀ P ∈ phases, P.tailOk = true
  grip : gripOk = true

/-! ## The class -/

/-- The loader's place, and what is in the slots by then. -/
structure Placed (i : Nat) (r : Ram) : Prop where
  upTo : i ≤ lastCall
  own : Known (Map.own i) r
  /-- The fifth slot stays free for the star flag. -/
  five : i ≤ starCall → r 0x13 = 0
  /-- **Behind the pole's call its flag is in the sixth slot.** -/
  flag : poleCall < i → Known flagged r

structure Tended (r : Ram) : Prop where
  run : r 0x783 ≤ 0x18
  lock : r 0xB5 ≤ 1 → r 0x723 = 0
  plots : Known tendSheet.extra r
  place : ∃ i, Placed i r

/-! ## The sheet -/

theorem rows_own : ((List.range (lastCall + 1)).all fun i => ((tendSheet.stateOf i).all (Map.tells (Map.own i))) && (Map.own i).all (Map.tells (tendSheet.stateOf i))) = true := by native_decide
theorem row_of (h : i ≤ lastCall) : Known (tendSheet.stateOf i) r ↔ Known (Map.own i) r := by
  have t := List.all_eq_true.1 rows_own i (List.mem_range.2 (Nat.lt_succ_of_le h))
  simp only [Bool.and_eq_true, List.all_eq_true] at t
  exact ⟨fun k d hd => Map.tells_mem (t.2 d hd) k, fun k d hd => Map.tells_mem (t.1 d hd) k⟩
theorem Tended.holds (h : Tended r) : tendSheet.Holds r := by
  obtain ⟨i, p⟩ := h.place
  exact ⟨h.plots, i, Sheet.mem_calls.2 ⟨Nat.zero_le _, p.upTo⟩, (row_of p.upTo).2 p.own⟩

/-- The last call's column is out of the loader's reach while the screen is before the castle's end. -/
theorem last_far : (((Map.own lastCall).any fun d => d.1 == 0x725 && d.2.sub (.set [13])) && ((Map.own lastCall).any fun d => d.1 == 0x726 && d.2.sub (.set [15]))) = true := by native_decide
theorem Placed.before (p : Placed i r) (t : Bed.Tail r) : i < lastCall := by
  rcases Nat.lt_or_eq_of_le p.upTo with h | rfl
  · exact h
  · have k := last_far
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at k
    obtain ⟨⟨d, hd, e1, s1⟩, d', hd', e2, s2⟩ := k
    have a := p.own d hd; rw [e1] at a
    have b := p.own d' hd'; rw [e2] at b
    have a : r 0x725 = 13 := by simpa [VS.mem] using VS.sub_sound s1 a
    have b : r 0x726 = 15 := by simpa [VS.mem] using VS.sub_sound s2 b
    rcases t with t | ⟨_, t⟩
    · rw [a] at t; exact absurd t (by decide)
    · rw [b] at t; exact absurd t (by decide)

/-! ## The first half -/

theorem mem_low783 {v : UInt8} : low783.mem v = true ↔ v ≤ 0x18 := by
  have : ∀ v ∈ allBytes, low783.mem v = decide (v ≤ 0x18) := by native_decide
  rw [this v (Play.mem_allBytes _), decide_eq_true_eq]

/-- What stays to the letter. -/
def firm : List UInt16 := sixth ++ loaderCells
theorem firm_slots {a : UInt16} (h : a ∈ firm) : a ∈ slots := List.mem_cons_of_mem _ h
/-- Up to the enemies, but for `$723`. -/
structure Kept (r x : Ram) : Prop where
  cells : ∀ a ∈ firm, x a = r a
  five : r 0x13 = 0 → x 0x13 = 0
  low : low783.mem (x 0x783) = true

theorem Kept.of (h : Kept r x) {m : Follow} (hs : ∀ a ∈ slots, a ∈ m.held) (hl : (0x783, low783) ∈ m.loose) (k : m.Still x y) : Kept r y := by
  refine ⟨fun a ha => (k.1 a (hs a (firm_slots ha))).trans (h.cells a ha), fun z => (k.1 _ (hs _ List.mem_cons_self)).trans (h.five z), ?_⟩
  rcases k.2 _ hl with e | e
  · have e : y 0x783 = x 0x783 := e
    rw [e]; exact h.low
  · exact e
theorem Kept.eq (h : Kept r x) (e : ∀ a ∈ firm, y a = x a) (f : x 0x13 = 0 → y 0x13 = 0) (l : y 0x783 = x 0x783) : Kept r y :=
  ⟨fun a ha => (e a ha).trans (h.cells a ha), fun z => f (h.five z), by rw [l]; exact h.low⟩

theorem opt_step {W : Ram → Prop} {m : Follow} {R : Ram → Ram → Prop} {es : List (Play.Kind × (Ram → Ram → Prop) × Follow)} {g e : Bool} (hs : ∀ {x y}, m.Still x y → W x → W y)
    (he : ∀ {x y}, R x y → W x → W y) (t : Trip g e m ((.opt, R, m) :: es) x s) (w : W x) : ∃ y, W y ∧ Trip g e m es y s := by
  rcases t.opt with t | ⟨a, b, h1, h2, t⟩
  · exact ⟨x, w, t⟩
  · exact ⟨b, he h2 (hs h1 w), t⟩

theorem slots_out : ((0x783 :: firm).all fun a => decide (a < 0x800) && !inRanges takeW a) = true := by native_decide
theorem slots_scroll : ∀ a ∈ 0x783 :: 0x723 :: slots, a ∉ Scroll.moved := by native_decide
theorem slots_sink : ∀ a ∈ 0x783 :: 0x723 :: slots, a ≠ 0x0E ∧ a ≠ 0x6DE := by native_decide

/-- **What the first half leaves**: he holds the pole, or `$723` is as it was, or he is below the screen. -/
theorem head_reads (t : Trip false true walks (effs2 head) r s) (lo : low783.mem (r 0x783) = true) :
    Kept r s ∧ (s 0x0E = 4 ∨ s 0x723 = r 0x723 ∨ 2 ≤ s 0xB5) := by
  let W : Ram → Prop := fun x => Kept r x ∧ x 0x723 = r 0x723
  have ws : ∀ {x y}, walks.Still x y → W x → W y := fun k w =>
    ⟨w.1.of (fun a ha => List.mem_cons_of_mem _ ha) (by simp [walks]) k, (k.1 _ List.mem_cons_self).trans w.2⟩
  have same : ∀ {x y : Ram}, y = x → W x → W y := fun e w => e ▸ w
  have w0 : W r := ⟨⟨fun _ _ => rfl, id, lo⟩, rfl⟩
  obtain ⟨a, b, h1, h2, t⟩ := t.must
  have w1 : W b := same h2 (ws h1 w0)
  obtain ⟨a, b', h1, h2, t⟩ := t.goes
  have w2 : W b' := same h2 (ws h1 w1)
  have off {x y : Ram} (o : ∀ a ∈ 0x783 :: 0x723 :: slots, y a = x a) (w : W x) : W y :=
    ⟨w.1.eq (fun a ha => o a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (firm_slots ha)))) (fun z => (o _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).trans z)
      (o _ List.mem_cons_self), (o _ (List.mem_cons_of_mem _ List.mem_cons_self)).trans w.2⟩
  obtain ⟨x1, w3, t⟩ := opt_step ws (fun {x y} (h : Scroll.Scrolled x y) w => by
    obtain ⟨_, _, _, _, o⟩ := h
    exact off (fun a ha => o a (slots_scroll a ha)) w) t w2
  obtain ⟨x2, w4, t⟩ := opt_step ws (fun {x y} (h : y = x) w => same h w) t w3
  obtain ⟨x3, w5, t⟩ := opt_step ws (fun {x y} (h : Play.Sunk x y) w => by
    obtain ⟨_, _, o⟩ := h
    exact off (fun a ha => o a (slots_sink a ha).1 (slots_sink a ha).2) w) t w4
  -- below the screen
  have hole {m : Follow} {x : Ram} (hs : ∀ a ∈ slots, a ∈ m.held) (hl : (0x783, low783) ∈ m.loose) (k : Kept r x) (q : m.Still x s → s 0x0E = 4 ∨ s 0x723 = r 0x723 ∨ 2 ≤ s 0xB5)
      (t : Trip false true m [(.opt, (factJoint tended tended_limits 0xB181 deep).eff, sinks)] x s) : Kept r s ∧ (s 0x0E = 4 ∨ s 0x723 = r 0x723 ∨ 2 ≤ s 0xB5) := by
    rcases t.opt with t | ⟨a, b, h1, ⟨h2, l, hl', h3⟩, t⟩
    · exact ⟨k.of hs hl t.2, q t.2⟩
    · have k' : Kept r b := h2 ▸ k.of hs hl h1
      have h4 : sinks.Still b s := t.2
      refine ⟨k'.of (fun a ha => List.mem_cons_of_mem _ ha) (by simp [sinks]) h4, .inr (.inr ?_)⟩
      have two : ∀ l ∈ deep, l.any (fun d => d.1 == 0xB5 && allBytes.all fun v => !d.2.mem v || decide (2 ≤ v)) = true := by native_decide
      obtain ⟨d, hd, e⟩ := List.any_eq_true.1 (two l hl')
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at e
      have m := h3 d hd
      rw [e.1] at m
      rw [h4.1 0xB5 List.mem_cons_self, h2]
      exact (e.2 _ (Play.mem_allBytes _)).resolve_left (by rw [m]; decide)
  rcases t.opt with t | ⟨a, b, h1, ⟨h2, five, o⟩, t⟩
  · exact hole (fun a ha => List.mem_cons_of_mem _ ha) (by simp [walks]) w5.1 (fun k => .inr (.inl ((k.1 _ List.mem_cons_self).trans w5.2))) t
  · have o' : ∀ a' ∈ 0x783 :: firm, b a' = a a' := fun a' ha => by
      have := List.all_eq_true.1 slots_out a' ha
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
      exact o a' this.1 this.2
    have k : Kept r b := (ws h1 w5).1.eq (fun a' ha => o' a' (List.mem_cons_of_mem _ ha)) five (o' _ List.mem_cons_self)
    exact hole (m := grips) (fun a ha => List.mem_cons_of_mem _ ha) (by simp [grips]) k (fun j => .inl ((j.1 _ List.mem_cons_self).trans h2)) t

/-! ## The second half -/

def tailOf (P : Phase) : Grab.Tail tended := ⟨P.cells, P.to, P.tailJ⟩
def poleTail : Grab.Tail tended := ⟨(midBox gripE []).cells, onPole, poleJ⟩

/-- The phase of a loader's place. -/
def phaseOf (i : Nat) : Phase := if i ≤ poleCall then before else if i ≤ starCall then between else behind
theorem phase_mem : phaseOf i ∈ phases := by unfold phaseOf phases; split; · simp
                                             split <;> simp
theorem Placed.st (p : Placed i r) : Known (phaseOf i).st r := by
  have k (h : poleCall < i) (d) (hd : d ∈ ([(0x14, .set [1, 2]), (0x1B, .set [0x30])] : Cells)) : d.2.mem (r d.1) = true := p.flag h d (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [flagged])
  unfold phaseOf
  split
  · intro d hd; obtain rfl := List.mem_singleton.1 hd; simp [VS.mem, p.five (by have : poleCall = 56 := rfl; have : starCall = 80 := rfl; omega)]
  · split
    · intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · simp [VS.mem, p.five (by assumption)]
      · exact k (by omega) d hd
    · exact fun d hd => k (by omega) d hd
theorem phase_slots : ∀ d ∈ (phaseOf i).st, d.1 ∈ slots := by
  have : ∀ P ∈ phases, ∀ d ∈ P.st, d.1 ∈ slots := by native_decide
  exact this _ phase_mem

/-- What the loader's turn makes of the place. -/
theorem Placed.called (p : Placed i x) (h : Called x y) : ∃ j, Placed j y := by
  obtain ⟨j, lt, o, st, five⟩ := h.step
  obtain rfl : i = j := Map.own_eq (Nat.lt_of_le_of_lt p.upTo (by decide)) (Nat.lt_trans lt (by decide)) p.own o
  have six (e : i ≠ poleCall → ∀ a ∈ sixth, y a = x a) (n : poleCall < i) : Known flagged y := fun d hd => by
    rw [e (by omega) d.1 (by revert d; decide)]; exact p.flag n d hd
  rcases st with ⟨o', e, star⟩ | ⟨o', e1, e2⟩
  · exact ⟨i, p.upTo, o', fun n => by
      by_cases st : i = starCall
      · exact star st
      · rw [five st]; exact p.five n, six e⟩
  · refine ⟨i + 1, lt, o', fun n => ?_, fun n => ?_⟩
    · rw [five (by omega)]; exact p.five (by omega)
    · by_cases ep : i = poleCall
      · exact e1 ep
      · exact six e2 (by omega)

theorem own_slots {a : UInt16} (h : a ∈ loaderCells) : a ∈ slots := List.mem_append_right _ h
theorem own_cells (h : i ≤ lastCall) : ∀ d ∈ Map.own i, d.1 ∈ loaderCells := by
  have t : ((List.range (lastCall + 1)).all fun i => (Map.own i).all fun d => loaderCells.contains d.1) = true := by native_decide
  intro d hd
  have := List.all_eq_true.1 (List.all_eq_true.1 t i (List.mem_range.2 (Nat.lt_succ_of_le h))) d hd
  simpa using this
theorem Placed.kept (p : Placed i r) (k : Kept r x) : Placed i x :=
  ⟨p.upTo, fun d hd => by rw [k.cells _ (List.mem_append_right _ (own_cells p.upTo d hd))]; exact p.own d hd, fun n => k.five (p.five n),
    fun n d hd => by rw [k.cells d.1 (List.mem_append_left _ (by revert d; decide))]; exact p.flag n d hd⟩
theorem Placed.same (p : Placed i x) (e : ∀ a ∈ slots, y a = x a) : Placed i y :=
  ⟨p.upTo, fun d hd => by rw [e _ (own_slots (own_cells p.upTo d hd))]; exact p.own d hd, fun n => (e _ List.mem_cons_self).trans (p.five n),
    fun n d hd => by rw [e d.1 (firm_slots (List.mem_append_left _ (by revert d; decide)))]; exact p.flag n d hd⟩

/-- What the tail of its phase holds is enough. -/
theorem Placed.phase (p : Placed i x) (e : ∀ a ∈ (phaseOf i).held ++ loaderCells, y a = x a) : Placed i y := by
  have f : (i ≤ starCall → (0x13 : UInt16) ∈ (phaseOf i).held) ∧ (poleCall < i → ∀ a ∈ sixth, a ∈ (phaseOf i).held) := by
    have a : poleCall = 56 := rfl
    have b : starCall = 80 := rfl
    unfold phaseOf
    split
    · exact ⟨fun _ => List.mem_cons_self, fun h => absurd h (by omega)⟩
    · split
      · exact ⟨fun _ => List.mem_cons_self, fun _ a h => List.mem_cons_of_mem _ h⟩
      · exact ⟨fun h => absurd h (by omega), fun _ a h => h⟩
  exact ⟨p.upTo, fun d hd => by rw [e _ (List.mem_append_right _ (own_cells p.upTo d hd))]; exact p.own d hd, fun n => (e _ (List.mem_append_left _ (f.1 n))).trans (p.five n),
    fun n d hd => by rw [e d.1 (List.mem_append_left _ (f.2 n _ (by revert d; decide)))]; exact p.flag n d hd⟩

theorem Placed.calls (p : Placed i x) (l : i < lastCall) : Calling x := ⟨i, l, p.own, p.five⟩

/-- **Whoever does not hold the pole.** -/
theorem free_reads (p : Placed i s) (lo : low783.mem (s 0x783) = true) (t : Trip true true (phaseOf i).to (effs2 (phaseOf i).tailJ) s r') :
    (∃ j, Placed j r') ∧ low783.mem (r' 0x783) = true ∧ r' 0x723 = s 0x723 ∧ r' 0xB5 = s 0xB5 := by
  let W : Ram → Prop := fun x => Placed i x ∧ low783.mem (x 0x783) = true ∧ x 0x723 = s 0x723 ∧ x 0xB5 = s 0xB5
  have low {m : Follow} (hl : (0x783, low783) ∈ m.loose) {x y : Ram} (k : m.Still x y) (h : low783.mem (x 0x783) = true) : low783.mem (y 0x783) = true := by
    rcases k.2 _ hl with e | e
    · have e : y 0x783 = x 0x783 := e
      rw [e]; exact h
    · exact e
  have ws : ∀ {x y}, (phaseOf i).to.Still x y → W x → W y := fun {x y} k w =>
    ⟨w.1.phase fun a ha => k.1 a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)), low (by simp [Phase.to, freeE]) k w.2.1, (k.1 _ List.mem_cons_self).trans w.2.2.1,
      (k.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)).trans w.2.2.2⟩
  obtain ⟨x1, x2, g1, g2, t⟩ := t.must
  have w1 := ws g1 ⟨p, lo, rfl, rfl⟩
  have g2 : x2 = x1 := g2
  subst g2
  obtain ⟨a, b, h1, h2, t⟩ := t.must
  have w3 := ws h1 w1
  have h2 : Called a b := h2
  have h3 : Phase.rest.Still b r' := t.2
  obtain ⟨j, q⟩ := w3.1.called h2
  have o {a' : UInt16} (n : a' < 0x800 ∧ inRanges callRanges a' = false) : b a' = a a' := h2.same a' n.1 n.2
  refine ⟨⟨j, q.same fun a ha => h3.1 a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))⟩, low (by simp [Phase.rest, freeE]) h3 (by rw [o (by decide)]; exact w3.2.1), ?_, ?_⟩
  · exact (h3.1 _ List.mem_cons_self).trans ((o (by decide)).trans w3.2.2.1)
  · exact (h3.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)).trans ((o (by decide)).trans w3.2.2.2)

theorem free_needs (p : Placed i s) (l : i < lastCall) (e : freeV.mem (s 0x0E) = true) : Needs2 (phaseOf i).to (phaseOf i).tailJ s := by
  have ws {x y : Ram} (k : (phaseOf i).to.Still x y) (w : Placed i x) : Placed i y := w.phase fun a ha => k.1 a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
  refine Needs2.cons (fun h => nomatch h) fun a h => ⟨⟨trivial, fun r' _ q => ⟨_, List.mem_singleton.2 rfl, fun d hd => ?_⟩⟩, fun b q => ?_⟩
  · obtain rfl := List.mem_singleton.1 hd
    have q : r' = a := q
    rw [q]
    rcases h.2 (0x0E, freeV) (by simp [Phase.to, freeE]) with k | k
    · have k : a 0x0E = s 0x0E := k
      show freeV.mem (a 0x0E) = true
      rw [k]; exact e
    · exact k
  · have q : b = a := q
    subst q
    exact Needs2.cons (fun h => nomatch h) fun a' h' => ⟨(ws h' (ws h p)).calls l, fun _ _ => trivial⟩

/-- **Whoever holds the pole** goes on holding it, or is dead. -/
theorem pole_reads (h4 : s 0x0E = 4) (t : Trip true true onPole (effs2 poleJ) s r') : r' 0x0E = 4 ∨ r' 0x0E = 5 ∨ r' 0x0E = 0xB := by
  let W : Ram → Prop := fun x => x 0x0E = 4 ∨ x 0x0E = 5 ∨ x 0x0E = 0xB
  have ws {x y : Ram} (k : onPole.Still x y) (w : W x) : W y := by
    rcases k.2 (0x0E, .set [5, 0xB]) (by simp [onPole]) with e | e
    · have e : y 0x0E = x 0x0E := e
      show _ ∨ _; rw [e]; exact w
    · exact .inr (by simpa [VS.mem] using e)
  obtain ⟨a, b, h1, h2, t⟩ := t.must
  have h2 : ∀ a' ∈ [(0x0E : UInt16)], b a' = a a' := h2.2
  have w : W b := by show _ ∨ _; rw [h2 _ List.mem_cons_self]; exact ws h1 (.inl h4)
  exact ws t.2 w

theorem tail_same {r x : Ram} (h : Bed.Tail r) (k : ∀ a ∈ loaderCells, x a = r a) : Bed.Tail x := by
  have m : (0x725 : UInt16) ∈ loaderCells ∧ (0x726 : UInt16) ∈ loaderCells := by native_decide
  unfold Bed.Tail at *; rw [k _ m.1, k _ m.2]; exact h

/-! ## The frame -/

theorem phase_free : (phases.all fun P => (midBox (sorted (freeE ++ P.st)) []).cells.any fun d => d.1 == 0x0E && d.2.sub freeV) = true := by native_decide
theorem free_at (h : ∀ d ∈ (phaseOf i).cells, d.2.mem (s d.1) = true) : freeV.mem (s 0x0E) = true := by
  obtain ⟨d, hd, k⟩ := List.any_eq_true.1 (List.all_eq_true.1 phase_free _ (phase_mem (i := i)))
  simp only [Bool.and_eq_true, beq_iff_eq] at k
  have := h d hd
  rw [k.1] at this
  exact VS.sub_sound k.2 this

theorem mid_cells {l : Cells} (h : ∀ d ∈ (midBox l []).cells, d.2.mem (s d.1) = true) {l' : Cells} (k : Known l' s) : ∀ d ∈ (midBox (sorted l') []).cells, d.2.mem (s d.1) = true := by
  intro d hd
  simp only [midBox, List.mem_append] at hd h
  rcases hd with ((hd | hd) | hd) | hd
  · exact k d (mem_sorted hd)
  · exact h d (.inl (.inl (.inr hd)))
  · cases hd
  · exact h d (.inr hd)

theorem group_of (m : r 0x0E ∈ ([8, 0xA] : List UInt8)) : ∃ vs ∈ groups, (VS.set vs).mem (r 0x0E) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with e | e <;> rw [e] <;> decide

theorem watch_in : ∀ vs ∈ groups, (walks.cells ++ (start vs).map (·.1)).all watch.contains = true := by native_decide
theorem watch_start : tended.startOk watch = true := by native_decide
theorem watch_gate : tended.gateOk headHints watch = true := by native_decide

theorem Checks.splits (K : Checks) (p : Placed i r) {vs : List UInt8} (hv : vs ∈ groups) (lo : low783.mem (r 0x783) = true) :
    Splits tended watch (start vs) (0xAEF6, ends) walks head [tailOf (phaseOf i), poleTail] r where
  start := watch_start
  gate := ⟨_, watch_gate⟩
  head := ⟨_, K.heads vs hv⟩
  tails := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact ⟨_, K.tails _ phase_mem⟩
    · exact ⟨_, K.grip⟩
  pc := by
    intro y hy
    simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> rfl
  pick := by
    intro s kn t
    obtain ⟨k, _⟩ := head_reads t lo
    obtain ⟨y, hy, h⟩ := kn
    simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · refine ⟨_, List.mem_cons_self, mid_cells h fun d hd => ?_⟩
      rcases List.mem_append.1 hd with hd | hd
      · exact h d (by simp only [midBox, tailAt, List.mem_append]; exact .inl (.inl (.inl hd)))
      · exact (p.kept k).st d hd
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
  within := watch_in vs hv
  ext := Loads.spec tended_loads (by native_decide)
  low := tended_low

attribute [local irreducible] tended last in
/-- **One frame, whatever he is doing.** `far`: the loader has not come to the castle's end. -/
theorem Checks.next (K : Checks) {c c' : Plan.Core} {m : Nat} (E : Entry last.Between c) (h : Tended c.p.ram) (mode : c.p.ram 0x0E ∈ ([8, 0xA] : List UInt8)) (un : Untouched c.p.ram)
    (page : c.p.ram 0xB5 ≤ 1) (far : Bed.Tail c.p.ram) (t : Tick oneOne c m c') :
    Tended c'.p.ram ∨ c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5 ∨ c'.p.ram 0x0E = 0xB := by
  obtain ⟨i, p⟩ := h.place
  have lt := p.before far
  have lo : low783.mem (c.p.ram 0x783) = true := mem_low783.2 h.run
  obtain ⟨vs, hv, m0⟩ := group_of mode
  have coins : Known slotCells c.p.ram := fun d hd => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    exact slotBound_mem.2 ((clock_mem (passing_mem.1 (Area.ending_entry last_fits E un.timer.toTimed).ram.mem)).slots a ha)
  have x := (K.splits p hv lo).route (sheet_entry sheet_tended E h.holds) (fun d hd => by
      rcases List.mem_append.1 hd with hd | hd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · exact m0
        · simp [VS.mem, un.task]
        · exact lo
      · exact coins d hd)
    (Needs2.trivial (fun j hj r => by
      simp only [head, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact True.intro) _)
    fun k hk s t hs => by
      obtain ⟨q, _⟩ := head_reads t lo
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact free_needs (p.kept q) lt (free_at hs)
      · exact Needs2.cons (fun h => nomatch h) fun a h => ⟨tail_same (tail_same far fun a ha => q.cells a (List.mem_append_right _ ha)) h.1, fun _ _ => trivial⟩
  rw [tended_spec] at x
  obtain ⟨_, e⟩ := x.2 m c' t
  have M := (sheet_mem sheet_tended).1 e.ram.1.mem
  rcases e.ram.2 with t | ⟨s, k, hk, _, hs, t1, t2⟩
  · -- a paused frame
    have st := halted (es := effs2 (head.drop 2)) t (by simp [head, effs2])
    have q : Kept c.p.ram c'.p.ram := (⟨fun _ _ => rfl, id, lo⟩ : Kept c.p.ram c.p.ram).of (fun a ha => List.mem_cons_of_mem _ ha) (by simp [walks]) st
    by_cases one : c'.p.ram 0xB5 ≤ 1
    · exact .inl ⟨mem_low783.1 q.low, fun _ => (st.1 _ List.mem_cons_self).trans (h.lock page), M.2.1, i, p.kept q⟩
    · exact .inl ⟨mem_low783.1 q.low, fun k => absurd k one, M.2.1, i, p.kept q⟩
  · obtain ⟨q, l⟩ := head_reads t1 lo
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · obtain ⟨pl, lo', e7, eB⟩ := free_reads (p.kept q) q.low t2
      have not4 : s 0x0E ≠ 4 := fun e => by
        have := free_at (i := i) hs
        rw [e] at this
        exact absurd this (by decide)
      refine .inl ⟨mem_low783.1 lo', fun one => ?_, M.2.1, pl⟩
      rw [eB] at one
      rcases l with l | l | l
      · exact absurd l not4
      · rw [e7, l]; exact h.lock page
      · exact (u8_absurd (UInt8.lt_of_le_of_lt one (by decide)) l).elim
    · have h4 : s 0x0E = 4 := by
        have := hs (0x0E, .set [4]) (by show _ ∈ (midBox gripE []).cells; simp [midBox, gripE])
        simpa [VS.mem] using this
      exact .inr (pole_reads h4 t2)

/-! ## Out of the exit pipe -/

open Smb.Bound.Sweep (eqByte) in
theorem risen_cells : (([(0x783, 0), (0x723, 0), (0x13, 0)] : List (UInt16 × UInt8)).all fun d => eqByte Smb.Bound.Sweep.Rise.arrival.g d.1 d.2) = true := by native_decide

/-- **It holds when he comes out of the exit pipe.** -/
theorem _root_.Smb.Level.Room.Risen.tended (h : Smb.Level.Room.Risen c) : Tended c.p.ram := by
  have k (d) (hd : d ∈ tendSheet.stateOf 0 ++ tendSheet.extra) : d.2.mem (c.p.ram d.1) = true := VS.sub_sound (List.all_eq_true.1 risen_tended d hd) (h.fits.glob _)
  have b {a : UInt16} {v : UInt8} (m : (a, v) ∈ ([(0x783, 0), (0x723, 0), (0x13, 0)] : List (UInt16 × UInt8))) : c.p.ram a = v := h.fits.byte (List.all_eq_true.1 risen_cells (a, v) m)
  exact ⟨by rw [b (a := 0x783) (v := 0) (by simp)]; decide, fun _ => b (by simp), fun d hd => k d (List.mem_append_right _ hd), 0, Nat.zero_le _,
    (row_of (Nat.zero_le _)).1 fun d hd => k d (List.mem_append_left _ hd), fun _ => b (by simp), fun n => absurd n (by decide)⟩

#print axioms Checks.next
#print axioms Smb.Level.Room.Risen.tended
end Smb.Level.Surface.Tend
