import Smb.Level.Surface.LateTail
import Smb.Level.Surface.LateHead
import Smb.Level.Play.Sinks

/-!
# A frame keeps the enemies behind the exit pipe where `Herd` says

`late_frame`: from a state between two frames in the area `late`, with `$0E` not 3, 5 or 6 (`stRoam`) and the slots as `Herd n n` says, the
frame ends in the area with the slots as `Herd (n + 1) (n + 1)` says; a paused frame changes nothing of the slots. The body is
`Area.Kinds.body` with the slots' stretches (`slots_run`) between its two halves.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

theorem Strolled.mono {n m : Nat} {r : Ram} {k : Foe} (h : Strolled n r k) (e : n ≤ m) : Strolled m r k :=
  ⟨by have := h.low; omega, by have := h.high; omega⟩
theorem Walker.mono {n m : Nat} {r : Ram} {k : Foe} (h : Walker n r k) (e : n ≤ m) : Walker m r k := by
  cases h with
  | off h => exact .off h
  | flag h => exact .flag h
  | dead h => exact .dead h
  | live h p => exact .live h (p.mono e)
theorem Herd.mono {n m : Nat} {r : Ram} (h : Herd n n r) (e : n ≤ m) : Herd m m r := ⟨h.zero.mono e, h.one.mono e, h.rest, h.six⟩

/-- The cuts before the slots do nothing to them, but that a power-up takes the sixth. -/
theorem Herd.head {n0 n1 : Nat} {g e : Bool} {r r' : Ram} (t : Trip g e headKept (effs2 lateHead) r r') (H : Herd n0 n1 r) : Herd n0 n1 r' := by
  have kept {x y : Ram} (s : headKept.Still x y) (q : Herd n0 n1 x) : Herd n0 n1 y :=
    q.same fun a ha => s.1 a (by
      have := List.all_eq_true.1 (by native_decide : (allKept.held.all fun a => headKept.held.contains a) = true) a ha
      simpa using this)
  refine Trip.inv (Herd n0 n1) (fun m' hm x y st q => ?_) (fun j hj x y ef q => ?_) t H
  · have hm : m' = headKept := by simpa [lateHead, effs2] using hm
    subst hm; exact kept st q
  · simp only [lateHead, effs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · have ef : y = x := ef
      subst ef; exact q
    · have ef : y = x := ef
      subst ef; exact q
    · obtain ⟨_, _, _, _, o⟩ : Scroll.Scrolled x y := ef
      refine q.same fun a ha => o a ?_
      have := List.all_eq_true.1 (by native_decide : (allKept.held.all fun a => !Scroll.moved.contains a) = true) a ha
      simpa using this
    · obtain ⟨F, hF, c, hc, _, ⟨l, hl, post⟩, same⟩ : Did latePower x y := ef
      obtain rfl := List.mem_singleton.1 hF
      obtain ⟨row, _, rfl⟩ := List.mem_map.1 hc
      obtain rfl := List.mem_singleton.1 hl
      refine ⟨q.zero.same (clear_of same (by native_decide)), q.one.same (clear_of same (by native_decide)), fun k hk => ?_, .inr fun d hd => ?_⟩
      · have e := clear_of (l := lookOf k) same (List.all_eq_true.1 (by native_decide : ([2, 3, 4] : List Foe).all (fun k => (lookOf k).all fun a =>
          decide (a < 0x800) && !inRanges powerWrites a) = true) k hk)
        exact (q.rest k hk).imp (fun h => h.same fun d hd => e _ (by rw [List.mem_singleton.1 hd]; simp [lookOf]))
          (fun h => h.same fun d hd => e _ (by simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [lookOf]))
      · rw [List.mem_singleton.1 hd]
        have : y 0x1B = 0x2E := by simpa [VS.mem] using post (0x1B, .set [0x2E]) (by simp [powerNew])
        show (VS.set [0x2E, 0x30, 0x31]).mem (y 0x1B) = true
        rw [this]; rfl
    · obtain ⟨_, _, o⟩ : Sunk x y := ef
      exact q.same fun a ha => o a (by revert a; decide) (by revert a; decide)

/-- The cells that must come through from `$808F` to the pause test. -/
def lateCells : List UInt16 := headKept.cells ++ stRoam.map (·.1)
theorem late_startCells : late.startOk lateCells = true := by native_decide
theorem late_gateCells : late.gateOk headHints lateCells = true := by native_decide
theorem body_plain : plain bodyC = true := by native_decide
theorem late_within : (headKept.cells ++ stRoam.map (·.1)).all (lateCells.contains ·) = true := by native_decide

/-- What the body of the frame does to the slots: nothing in a pause, and else at most one movement of each. -/
def Stepped (n : Nat) (r r' : Ram) : Prop := (∀ a ∈ headKept.held, r' a = r a) ∨ Herd (n + 1) (n + 1) r'

/-- A half that ends at `$8178` before the enemies ends at the pause test (as `halted` in `LastFrame`). -/
theorem paused {m : Follow} {R : Ram → Ram → Prop} {es : List (Play.Kind × (Ram → Ram → Prop) × Follow)} {r r' : Ram}
    (t : Trip true false m ((.must, fun r r' => r' = r, m) :: (.gate, R, m) :: es) r r') (h : ∀ s ∈ es, s.1 ≠ .gate) : m.Still r r' := by
  obtain ⟨a0, a, h1, h2, t⟩ := Trip.must t
  have h2 : a = a0 := h2
  subst h2
  rcases t.gate with t | ⟨_, _, _, _, t⟩
  · exact h1.trans t
  · exact (t.not_whole h).elim

/-- **The body of the handler**, from `$808F` to `$8178`. -/
theorem late_body {n : Nat} (hn : n ≤ 5000) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24)
    (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (hst : Has stRoam c.p.ram) (mm : late.Mem c.p.ram) (H : Herd n n c.p.ram) :
    Thru late.spec [] c (late.Ran (Stepped n) c.p.ram) := by
  have ext := Area.routine late_loader
  have hl := late_limits
  have wi := late_within
  simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at wi
  refine (late.start late_startCells h hf h2 mm).bind fun c1 R => ?_
  have w1 {a : UInt16} (ha : a ∈ lateCells) : c1.p.ram a = c.p.ram a := R.same a (List.mem_append_right _ ha)
  have f1 : late.Fit (startBox []) c1 := by
    refine ⟨R.here.code, R.here.nmiOff, ⟨R.here.pc, R.here.sp, rfl, rfl, rfl, flags_mem _ R.flags, R.here.i, R.here.bad, fun d hd => ?_, R.mem.glob, fun _ _ => rfl⟩, R.mem⟩
    simp only [startBox, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, R.empty]
    · simp [VS.mem, R.first]
  refine (Thru.drop (Area.trip (js := []) hl ext _ _ _ _ late_gateCells (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f1 trivial)).bind fun c2 T => ?_
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit l e box same t =>
  obtain rfl := Option.some.inj e
  obtain ⟨y, hy, f2⟩ := box
  obtain rfl := List.mem_singleton.1 hy
  have w2 {a : UInt16} (ha : a ∈ lateCells) : c2.p.ram a = c.p.ram a := (t.2.1 a ha).trans (w1 ha)
  have s2 : ∀ a ∈ saved, c2.p.ram a = c.p.ram a := fun a ha => (same a ha).trans (R.same a (List.mem_append_left _ ha))
  have still : headKept.Still c.p.ram c2.p.ram := .of_same fun a ha => w2 (wi a (List.mem_append_left _ ha))
  have f2' : late.Fit (gateBox stRoam) c2 := by
    refine ⟨f2.code, f2.ctrl, { f2.hold with cells := fun d hd => ?_ }, f2.mem⟩
    rcases List.mem_append.1 (mem_sorted hd) with hd | hd
    · exact f2.hold.cells d (show d ∈ sorted _ from (rfl : sorted ([(0x340, .set [0]), (0x773, .set [0])] ++ []) = _) ▸ hd)
    · rw [w2 (wi _ (List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩)))]; exact hst d hd
  refine (Thru.drop (Area.trip hl ext lateHead _ _ _ _ late_head (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f2' (Needs2.trivial (fun j hj r => by
      simp only [lateHead, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact True.intro) _))).bind fun c3 T => ?_
  replace T := T.after s2 still
  cases T with
  | done a b d e s t => exact Thru.here a.bad (d.quiet hl) ⟨a, b, d, e, s, .inl (paused (es := effs2 (lateHead.drop 2)) t (by decide)).1⟩
  | fit l e box s t =>
  obtain rfl := Option.some.inj e
  obtain ⟨y, hy, f3⟩ := box
  obtain rfl := List.mem_singleton.1 hy
  obtain ⟨g1, g2⟩ := Here.of_fit f3
  refine (Thru.drop (slots_run hn hn g1 (g2.unsort body_plain) (H.head t))).bind fun c4 G => ?_
  obtain ⟨cl, G'⟩ := G.herd.tailed
  have q {m' : Follow} (hm : m' = tailKept cl) {x y : Ram} (st : m'.Still x y) (q : Tailed cl (n + 1) (n + 1) x) : Tailed cl (n + 1) (n + 1) y := by
    subst hm; exact q.still st
  refine (Thru.drop (Area.trip hl ext (lateEnd cl) _ _ _ _ (tail_ok cl) (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (G.here.fit (l := sorted (cl.pre ++ turnC 5)) (Has.sort (G'.pre.app G.tl)))
    (Needs2.inv (Tailed cl (n + 1) (n + 1)) (fun m' hm x y st => q (by simpa [lateEnd] using hm) st)
      (fun j hj x y ef k => by rw [List.mem_singleton.1 hj] at ef; exact k.loaded ef)
      (fun j hj x k => by rw [List.mem_singleton.1 hj]; exact k.1.six) G'))).mono fun c5 T => ?_
  cases T with
  | done a b d e s' t' =>
    refine ⟨a, b, d, e, fun i hi => ((s' i hi).trans (G.same i hi)).trans (s i hi), .inr ?_⟩
    exact (Trip.inv (Tailed cl (n + 1) (n + 1)) (fun m' hm x y st => q (by simpa [lateEnd, effs2] using hm) st)
      (fun j hj x y ef k => by
        have hj : j = (.opt, lateLoadJ.eff, tailKept cl) := by simpa [lateEnd, effs2] using hj
        subst hj; exact k.loaded ef) t' G').1
  | fit l e => cases e

/-- **A frame.** -/
theorem late_frame {n : Nat} (hn : n ≤ 5000) {c : Plan.Core} (he : Entry late.Between c) (hst : Has stRoam c.p.ram) (H : Herd n n c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry (fun r => late.Between r ∧ Stepped n c.p.ram r) c' := by
  rw [← late_spec]
  have quiet : late.spec.out c.p.ram = false := he.ram.mem.quiet late_limits
  have hfl : c.p.regs.p &&& 0x3C = 0x24 := he.flags.trans (saved_flags _ he.frame.saved.1 he.ram.decimal)
  refine handler_of (r₀ := c.p.ram) quiet (fun {δ} _ t ht head => ?_) { he with ram := rfl }
  subst ht
  have pre := EntryPrologue.«prefix» (I := fun _ => True) (r := t.p.ram) t he.code he.pc he.sp he.bad he.i he.frame.ctrl
    (fun _ _ => rfl) trivial
  have q5 : Flags.Q (Mach.run 5 t) := prologue_flags t he.code pre hfl
  have ram5 : (Mach.run 5 t).core.p.ram = t.core.p.ram := pre.ram 5 (Nat.le_refl _)
  have body := late_body hn (c := (Mach.run 5 t).core) head.here q5
    (by rw [ram5]; exact he.ram.two) (by rw [ram5]; exact hst) (by rw [ram5]; exact he.ram.mem) (by rw [ram5]; exact H)
  rw [ram5] at body
  intro j hcl
  rcases body δ (Mach.run 5 t) rfl j hcl with stop | ⟨m, hm, s, d⟩
  · exact Or.inl stop
  · refine Or.inr ⟨m, hm, s, d.here, ⟨⟨d.mem, d.two, by rw [d.same _ (by decide)]; exact he.ram.decimal⟩, d.rel⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [d.same _ (by decide)]; exact he.frame.saved.1
    · rw [d.same _ (by decide)]; exact he.frame.saved.2.1
    · rw [d.same _ (by decide)]; exact he.frame.saved.2.2
    · have := VS.sub_sound late_low (d.mem.glob 0x778)
      simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at this
      obtain ⟨i, hi, e⟩ := this
      rw [← e, UInt8.lt_iff_toNat_lt]
      simp; omega

theorem headKept_all {a : UInt16} (h : a ∈ allKept.held) : a ∈ headKept.held := by
  have := List.all_eq_true.1 (by native_decide : (allKept.held.all fun a => headKept.held.contains a) = true) a h
  simpa using this

/-- Paused or not, `n + 1` bounds the movements after the frame. -/
theorem Stepped.herd {n : Nat} {r r' : Ram} (s : Stepped n r r') (H : Herd n n r) : Herd (n + 1) (n + 1) r' :=
  s.elim (fun e => (H.same fun a ha => e a (headKept_all ha)).mono (Nat.le_succ n)) id

/-- **For 663 frames nothing live gets to pixel 3124**, which a contact with the enemy at pixel 3140 needs. -/
theorem Herd.short {n : Nat} {r : Ram} (h : Herd n n r) (hn : n ≤ 663) (k : Foe) (on : r k.on ≠ 0) (bad : r k.kind ∉ harmless)
    (live : r k.state &&& 0x20 = 0) : foeSpot r k < 3124 := by
  have offN {k : Foe} (h : Has (offC k) r) : r k.on = 0 := by simpa [VS.mem] using h (k.on, .set [0]) (by simp [offC])
  have flagN {k : Foe} (h : Has (flagC k) r) : r k.kind ∈ harmless := by
    have : r k.kind = 0x31 := by simpa [VS.mem] using h (k.kind, .set [0x31]) (by simp [flagC])
    rw [this]; decide
  have walk {k : Foe} (w : Walker n r k) (on : r k.on ≠ 0) (bad : r k.kind ∉ harmless) (live : r k.state &&& 0x20 = 0) : foeSpot r k < 3124 := by
    cases w with
    | off h => exact absurd (offN h) on
    | flag h => exact absurd (flagN h) bad
    | dead h =>
      have : (VS.set [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27]).mem (r k.state) = true := h (k.state, _) (by simp [deadC])
      simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with e | e | e | e | e | e | e | e <;> rw [e] at live <;> exact absurd live (by decide)
    | live _ p => have := p.high; rw [foeSpot_fine]; omega
  have six : ∀ k : Foe, k = 0 ∨ k = 1 ∨ k ∈ ([2, 3, 4] : List Foe) ∨ k = 5 := by decide
  rcases six k with rfl | rfl | hk | rfl
  · exact walk h.zero on bad live
  · exact walk h.one on bad live
  · rcases h.rest k hk with h | h
    · exact absurd (offN h) on
    · exact absurd (flagN h) bad
  · rcases h.six with h | h
    · exact absurd (offN h) on
    · exact absurd (show r 0x1B ∈ harmless by simpa [VS.mem, harmless] using h (0x1B, .set [0x2E, 0x30, 0x31]) (by simp [itemK])) bad

#print axioms late_body
#print axioms late_frame
#print axioms Stepped.herd
#print axioms Herd.short
end Smb.Level.Surface
