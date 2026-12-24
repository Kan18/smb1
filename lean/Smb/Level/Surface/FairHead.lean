import Smb.Level.Surface.FairClass
import Smb.Level.Surface.FairLight
import Smb.Level.Surface.LateFrame

/-!
# The first half of a frame, for any of the checks

`way_to`: from `$808F` to `$8178` with his cells untouched (a pause) or to the call of the game (`$8175`). `run_to`: from there through his routine to the end of the collision
(`$B15D`), with what happens on the way as a `Trip`. `glide_to` and `still_to`: to the enemies (`$AEF6`), from there or, if his routine does not run, from the call of the game.
-/
namespace Smb.Level.Surface.Falling
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- What the ways a frame starts look at. -/
def lookedAt : List UInt16 := 0x1D :: clock
def fairCells : List UInt16 := vert ++ lookedAt ++ going ++ headKept.cells
theorem fair_startCells : late.startOk fairCells = true := by native_decide
theorem fair_gateCells : late.gateOk headHints fairCells = true := by native_decide

/-- A pause. -/
structure Pausing (r : Ram) (c : Plan.Core) : Prop where
  here : At 0x8178 0xFB c
  flags : c.p.regs.p &&& 0x3C = 0x24
  mem : late.Mem c.p.ram
  two : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6
  same : ∀ a ∈ saved, c.p.ram a = r a
  still : idle.Still r c.p.ram

theorem of_extFit {pc : UInt16} {s : UInt8} {l : Cells} (p : plain l = true) {c : Plan.Core} (f : late.Fit { extEntry pc s with cells := sorted l } c) :
    Here pc s .top c ∧ Has l c.p.ram := by
  obtain ⟨a, b⟩ := Here.of_fit (x := .top) f
  exact ⟨a, b.unsort p⟩
theorem to_extFit {pc : UInt16} {s : UInt8} {l : Cells} {c : Plan.Core} (h : Here pc s .top c) (k : Has l c.p.ram) : late.Fit { extEntry pc s with cells := sorted l } c :=
  h.fit k.sort

theorem gate_free : ∀ j ∈ gateJs, ∀ r, j.2.1.need r := by
  intro j hj r
  simp only [gateJs, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl <;> exact True.intro

/-- At the call of the game, in a frame that is not paused: the stomp timer has gone down. -/
structure Called (r : Ram) (c : Plan.Core) : Prop where
  here : Here 0x8175 0xFB .top c
  cells : Has midC c.p.ram
  saved : ∀ a ∈ saved, c.p.ram a = r a
  same : ∀ a ∈ idle.held, a ≠ 0x791 → c.p.ram a = r a
  stomps : c.p.ram 0x791 = Room.lower (r 0x791)

theorem idle_clock : (idle.held.all fun a => a == 0x791 || (decide (a < 0x800) && !inRanges clockRanges a)) = true := by native_decide

/-- **From `$808F` to the call of the game.** -/
theorem way_to {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24)
    (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (z : c.p.ram 0x747 = 0) (mm : late.Mem c.p.ram) :
    Thru late.spec [] c fun d => Pausing c.p.ram d ∨ Called c.p.ram d := by
  have ext := Area.routine late_loader
  have hl := late_limits
  have wi : ∀ a ∈ idle.cells, a ∈ fairCells := by
    have : (idle.cells.all (fairCells.contains ·)) = true := by native_decide
    simpa only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] using this
  refine (late.start fair_startCells h hf h2 mm).bind fun c1 R => ?_
  have w1 {a : UInt16} (ha : a ∈ fairCells) : c1.p.ram a = c.p.ram a := R.same a (List.mem_append_right _ ha)
  have f1 : late.Fit (startBox []) c1 := by
    refine ⟨R.here.code, R.here.nmiOff, ⟨R.here.pc, R.here.sp, rfl, rfl, rfl, flags_mem _ R.flags, R.here.i, R.here.bad, fun d hd => ?_, R.mem.glob, fun _ _ => rfl⟩, R.mem⟩
    simp only [startBox, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, R.empty]
    · simp [VS.mem, R.first]
  refine (Thru.drop (Area.trip (js := []) hl ext _ _ _ _ fair_gateCells (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f1 trivial)).bind fun c2 T => ?_
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit l' e box same t =>
  obtain rfl := Option.some.inj e
  obtain ⟨y, hy, f2⟩ := box
  obtain rfl := List.mem_singleton.1 hy
  have w2 {a : UInt16} (ha : a ∈ fairCells) : c2.p.ram a = c.p.ram a := (t.2.1 a ha).trans (w1 ha)
  have s2 : ∀ a ∈ saved, c2.p.ram a = c.p.ram a := fun a ha => (same a ha).trans (R.same a (List.mem_append_left _ ha))
  have still : idle.Still c.p.ram c2.p.ram := .of_same fun a ha => w2 (wi a ha)
  have f2' : late.Fit (gateBox [(0x747, .set [0])]) c2 := by
    refine ⟨f2.code, f2.ctrl, { f2.hold with cells := fun d hd => ?_ }, f2.mem⟩
    rcases List.mem_append.1 (mem_sorted hd) with hd | hd
    · exact f2.hold.cells d (show d ∈ sorted _ from (rfl : sorted ([(0x340, .set [0]), (0x773, .set [0])] ++ []) = _) ▸ hd)
    · rw [List.mem_singleton.1 hd, w2 (by native_decide)]; simpa [VS.mem] using z
  refine (Thru.drop (Area.trip hl ext gateJs _ _ _ _ way_ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f2' (Needs2.trivial gate_free _))).mono fun c3 T => ?_
  replace T := T.after s2 still
  cases T with
  | done a b d e s t =>
    refine .inl ⟨a, b, d, e, s, ?_⟩
    obtain ⟨x0, x, k1, k2, t⟩ := Trip.must t
    have k2 : x = x0 := k2
    subst k2
    rcases t.gate with t | ⟨_, _, _, _, t⟩
    · exact k1.trans t
    · exact absurd t.1 (by simp)
  | fit l' e box s t =>
    obtain rfl := Option.some.inj e
    obtain ⟨y, hy, f⟩ := box
    obtain rfl := List.mem_singleton.1 hy
    obtain ⟨a, b⟩ := of_extFit (l := ([(0x747, .set [0])] : Cells) ++ midC) (by native_decide) f
    obtain ⟨x0, x, k1, k2, t⟩ := Trip.must t
    have k2 : x = x0 := k2
    subst k2
    obtain ⟨y0, y, k3, k4, t⟩ := Trip.goes t
    have k4 : Steer.Ticked y0 y := k4
    have p := k1.trans k3
    refine .inr ⟨a, fun d hd => b d (List.mem_append_right _ hd), s, fun i hi ne => ?_, ?_⟩
    · have q := List.all_eq_true.1 idle_clock i hi
      simp only [Bool.or_eq_true, beq_iff_eq, ne, false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at q
      exact ((t.2.1 i hi).trans (k4.same i q.1 q.2)).trans (p.1 i hi)
    · rw [t.2.1 0x791 (by native_decide), k4.ticks 0x791 (by decide), p.1 0x791 (by native_decide)]

/-- A stretch of the frame's body between two addresses, with stations on the way. -/
theorem body_to {hints : String} {pc e : UInt16} {s s' : UInt8} {st l : Cells} {m : Follow} {js : List (Station late)}
    (ok : late.tripOk hints (some (e, [{ extEntry e s' with cells := sorted l }])) none m (cuts2 js) [{ extEntry pc s with cells := sorted st }] [] = true)
    (hp : plain l = true) (free : ∀ j ∈ js, ∀ r, j.2.1.need r) {c : Plan.Core} (h : Here pc s .top c) (hst : Has st c.p.ram) :
    Thru late.spec V c fun d => Here e s' .top d ∧ Has l d.p.ram ∧ (∀ a ∈ saved, d.p.ram a = c.p.ram a) ∧ Trip false true m (effs2 js) c.p.ram d.p.ram ∨
      Trip true false m (effs2 js) c.p.ram d.p.ram ∧ At 0x8178 0xFB d := by
  refine (Area.trip late_limits (Area.routine late_loader) js _ _ _ _ ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (to_extFit h hst) (Needs2.trivial free _)).mono fun d T => ?_
  cases T with
  | done a b d e s t => exact .inr ⟨t, a⟩
  | fit l' e box s t =>
    obtain rfl := Option.some.inj e
    obtain ⟨y, hy, f⟩ := box
    obtain rfl := List.mem_singleton.1 hy
    obtain ⟨a, b⟩ := of_extFit hp f
    exact .inl ⟨a, b, s, t⟩

/-- Without a gate a stretch that ends before its last address does not occur. -/
theorem no_gate {js : List (Station late)} (h : ∀ j ∈ js, j.1 ≠ .gate) {m : Follow} {r r' : Ram} (t : Trip true false m (effs2 js) r r') : False :=
  t.not_whole fun s hs => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs
    exact h j hj

theorem body_goes {hints : String} {pc e : UInt16} {s s' : UInt8} {st l : Cells} {m : Follow} {js : List (Station late)}
    (ok : late.tripOk hints (some (e, [{ extEntry e s' with cells := sorted l }])) none m (cuts2 js) [{ extEntry pc s with cells := sorted st }] [] = true)
    (hp : plain l = true) (free : ∀ j ∈ js, ∀ r, j.2.1.need r) (gates : ∀ j ∈ js, j.1 ≠ .gate) {c : Plan.Core} (h : Here pc s .top c) (hst : Has st c.p.ram) :
    Thru late.spec V c fun d => Here e s' .top d ∧ Has l d.p.ram ∧ (∀ a ∈ saved, d.p.ram a = c.p.ram a) ∧ Trip false true m (effs2 js) c.p.ram d.p.ram :=
  (body_to ok hp free h hst).mono fun _ T => T.elim id fun T => (no_gate gates T.1).elim

/-! ## The slots go along -/

theorem Herd.power {n0 n1 : Nat} {x y : Ram} (ef : Did latePower x y) (q : Herd n0 n1 x) : Herd n0 n1 y := by
  obtain ⟨F, hF, c, hc, _, ⟨l, hl, post⟩, same⟩ := ef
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

/-- None of the stations hurts the slots. -/
def Mild (js : List (Station late)) : Prop := ∀ j ∈ js, (∀ a ∈ headKept.held, a ∈ j.2.2.held) ∧ ∀ n0 n1 x y, j.2.1.eff x y → Herd n0 n1 x → Herd n0 n1 y
/-- The cells of the first two slots are as they were. -/
def Untouched (r r' : Ram) : Prop := ∀ a ∈ wholeOf 0 ++ wholeOf 1, r' a = r a
theorem Untouched.trans {r r1 r' : Ram} (h : Untouched r r1) (h' : Untouched r1 r') : Untouched r r' := fun a ha => (h' a ha).trans (h a ha)
theorem untouched_held {r r' : Ram} (h : ∀ a ∈ headKept.held, r' a = r a) : Untouched r r' := fun a ha => h a (by
  simpa using List.all_eq_true.1 (by native_decide : ((wholeOf 0 ++ wholeOf 1).all fun a => headKept.held.contains a) = true) a ha)

theorem Mild.herd {js : List (Station late)} (M : Mild js) {m : Follow} (hm : ∀ a ∈ headKept.held, a ∈ m.held) {g e : Bool} {n0 n1 : Nat} {r r' : Ram}
    (t : Trip g e m (effs2 js) r r') (H : Herd n0 n1 r) : Herd n0 n1 r' := by
  have kept {m : Follow} (hm : ∀ a ∈ headKept.held, a ∈ m.held) {x y : Ram} (s : m.Still x y) (q : Herd n0 n1 x) : Herd n0 n1 y :=
    q.same fun a ha => s.1 a (hm a (headKept_all ha))
  refine Trip.inv (Herd n0 n1) (fun m' h x y st q => ?_) (fun s h x y ef q => ?_) t H
  · rcases List.mem_cons.1 h with rfl | h
    · exact kept hm st q
    · simp only [effs2, List.map_map, List.mem_map, Function.comp] at h
      obtain ⟨j, hj, rfl⟩ := h
      exact kept (M j hj).1 st q
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
    exact (M j hj).2 _ _ _ _ ef q

theorem Untouched.trip {js : List (Station late)} (K : ∀ j ∈ js, (∀ a ∈ headKept.held, a ∈ j.2.2.held) ∧ ∀ x y, j.2.1.eff x y → Untouched x y) {m : Follow}
    (hm : ∀ a ∈ headKept.held, a ∈ m.held) {g e : Bool} {r r' : Ram} (t : Trip g e m (effs2 js) r r') : Untouched r r' := by
  refine Trip.inv (Untouched r) (fun m' h x y st q => q.trans ?_) (fun s h x y ef q => q.trans ?_) t fun _ _ => rfl
  · rcases List.mem_cons.1 h with rfl | h
    · exact untouched_held fun a ha => st.1 a (hm a ha)
    · simp only [effs2, List.map_map, List.mem_map, Function.comp] at h
      obtain ⟨j, hj, rfl⟩ := h
      exact untouched_held fun a ha => st.1 a ((K j hj).1 a ha)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
    exact (K j hj).2 _ _ ef

theorem held_ok : [idle, flying, gripping, gliding].all (fun m => headKept.held.all fun a => m.held.contains a) = true := by native_decide
theorem held_in {m : Follow} (hm : m ∈ [idle, flying, gripping, gliding]) : ∀ a ∈ headKept.held, a ∈ m.held := fun a ha => by
  simpa using List.all_eq_true.1 (List.all_eq_true.1 held_ok m hm) a ha

theorem clear_did {fams : List Family} (h : fams.all (fun F => allKept.held.all fun a => decide (a < 0x800) && !inRanges F.writes a) = true)
    {n0 n1 : Nat} {x y : Ram} (d : Did fams x y) (q : Herd n0 n1 x) : Herd n0 n1 y := by
  obtain ⟨F, hF, _, _, _, _, same⟩ := d
  exact q.same (clear_of same (List.all_eq_true.1 h F hF))

theorem untouched_did {fams : List Family} (h : fams.all (fun F => (wholeOf 0 ++ wholeOf 1).all fun a => decide (a < 0x800) && !inRanges F.writes a) = true)
    {x y : Ram} (d : Did fams x y) : Untouched x y := by
  obtain ⟨F, hF, _, _, _, _, same⟩ := d
  exact clear_of same (List.all_eq_true.1 h F hF)

theorem collides_untouched :
    ∀ j ∈ collides, (∀ a ∈ headKept.held, a ∈ j.2.2.held) ∧ ∀ x y, j.2.1.eff x y → Untouched x y := by
  have mark (x y : Ram) (e : y = x) : Untouched x y := fun _ _ => by rw [e]
  intro j hj
  simp only [collides, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨held_in (by simp), mark⟩
  · exact ⟨held_in (by simp), fun x y ef => untouched_did (fams := upFam one9F 1) (by native_decide) ef⟩
  · exact ⟨held_in (by simp), mark⟩
  · exact ⟨held_in (by simp), fun x y ef => untouched_did (fams := upFam blockW 0) (by native_decide) ef⟩
  · exact ⟨held_in (by simp), fun x y ef => untouched_did (fams := upFam one9F 0xFE) (by native_decide) ef⟩
  · exact ⟨held_in (by simp), fun x y ef => untouched_did (fams := latePower) (by native_decide) ef⟩
  · exact ⟨held_in (by simp), mark⟩
  · exact ⟨held_in (by simp), fun x y ef => untouched_did (fams := landFam) (by native_decide) ef⟩
  · exact ⟨held_in (by simp), mark⟩
  · exact ⟨held_in (by simp), fun x y ef a ha => (show Push.Pushed x y from ef).1 a (by revert a; native_decide)⟩
  · exact ⟨held_in (by simp), mark⟩
  · exact ⟨held_in (by simp), fun x y ef => untouched_did (fams := poleFam) (by native_decide) ef⟩

theorem collides_mild : Mild collides := by
  have mark (n0 n1 : Nat) (x y : Ram) (e : y = x) (q : Herd n0 n1 x) : Herd n0 n1 y := e ▸ q
  intro j hj
  simp only [collides, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨held_in (by simp), mark⟩
  · exact ⟨held_in (by simp), fun _ _ x y ef q => clear_did (fams := upFam one9F 1) (by native_decide) ef q⟩
  · exact ⟨held_in (by simp), mark⟩
  · exact ⟨held_in (by simp), fun _ _ x y ef q => clear_did (fams := upFam blockW 0) (by native_decide) ef q⟩
  · exact ⟨held_in (by simp), fun _ _ x y ef q => clear_did (fams := upFam one9F 0xFE) (by native_decide) ef q⟩
  · exact ⟨held_in (by simp), fun _ _ x y ef q => Herd.power ef q⟩
  · exact ⟨held_in (by simp), mark⟩
  · exact ⟨held_in (by simp), fun _ _ x y ef q => clear_did (fams := landFam) (by native_decide) ef q⟩
  · exact ⟨held_in (by simp), mark⟩
  · exact ⟨held_in (by simp), fun n0 n1 x y ef q => q.same fun a ha => (show Push.Pushed x y from ef).1 a (by revert a; native_decide)⟩
  · exact ⟨held_in (by simp), mark⟩
  · exact ⟨held_in (by simp), fun _ _ x y ef q => clear_did (fams := poleFam) (by native_decide) ef q⟩

theorem moves_clear : (allKept.held.all fun a => decide (a < 0x800) && !inRanges moveRanges a) = true := by native_decide
theorem go_mild (n0 n1 : Nat) (x y : Ram) (ef : goJ.eff x y) (q : Herd n0 n1 x) : Herd n0 n1 y := q.same (clear_of (Play.Stepped.same ef) moves_clear)

#print axioms way_to
#print axioms body_goes
#print axioms Mild.herd
#print axioms collides_mild
#print axioms go_mild
end Smb.Level.Surface.Falling
