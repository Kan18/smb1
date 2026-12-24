import Smb.Level.Surface.LaneFront
import Smb.Level.Surface.LaneStill
import Smb.Level.Surface.LaidReady
import Smb.Level.Surface.OpenRun
import Smb.Level.Surface.AcheWhole
import Smb.Level.Surface.LaneTurn

/-!
# From the start of a frame to the enemies, with the goombas followed

`Reached r d`: at `$AEF6` nothing has happened to the slots or to the goombas' heights since the start of the frame, and row 11 is as `Soled` says, his collision with the blocks included.
`reach`: a frame from normal control, one in which he is hurt, whether he moves, stands or changes his size, gets there, or is paused. Asked for are the sheets of the map (`Opened`), where his height is
behind his routine (`Readied`; `Upright` gives it) and, behind call 73 of the loader, his place. If `Pace` holds at the start, `Caught` holds there; a frame in which he is frozen (`still_reach`) leaves
all of `frozen` as it is.
-/
namespace Smb.Level.Surface.Lanes
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Bed Stride
open Smb.Bound.SpeedLink (HC hc)

variable {r r' : Ram} {c : Plan.Core} {A : Area}

/-- At the enemies. -/
structure Reached (r : Ram) (d : Plan.Core) : Prop where
  here : Here 0xAEF6 0xF9 .top d
  body : Has bodyC d.p.ram
  saved : ∀ a ∈ saved, d.p.ram a = r a
  held : ∀ a ∈ heldH, d.p.ram a = r a
  mode : anyV.mem (d.p.ram 0x0E) = true
  soled : Soled d.p.ram

/-- A paused frame. -/
def pausedCells : List UInt16 := heldH ++ hisCells
abbrev Paused : Ram → Plan.Core → Prop := late.Ran fun r r' => ∀ a ∈ pausedCells, r' a = r a

theorem middle_body : (bodyC.all fun d => Map.tells (clean (midBox [] [])).cells d) = true := by native_decide

/-- **From the start of a frame to one box**, from the three checks. -/
theorem first_part {w : List UInt16} {st : Cells} {m : Follow} {js : List (Station A)} {h1 h2 : String} {pc : UInt16} {b : Box} (lim : A.limitsOk = true) (sp : A.spec = late.spec)
    (wd : A.widensTo late = true) (ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!) (start : A.startOk w = true) (gate : A.gateOk h1 w = true)
    (head : A.tripOk h2 (some (pc, [b])) none m (cuts2 js) [gateBox st] [] = true) (wi : (m.cells ++ st.map (·.1)).all w.contains = true)
    (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (two : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (hst : Has st c.p.ram) (mm : A.Mem c.p.ram) (n1 : Needs2 m js c.p.ram) :
    Thru late.spec [] c fun d => late.Ran (Trip true false m (effs2 js)) c.p.ram d ∨
      (A.Fit b d ∧ (∀ a ∈ saved, d.p.ram a = c.p.ram a) ∧ Trip false true m (effs2 js) c.p.ram d.p.ram) := by
  rw [← sp]
  simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at wi
  refine (A.start start h hf two mm).bind fun c1 R => ?_
  have w1 {a : UInt16} (ha : a ∈ w) : c1.p.ram a = c.p.ram a := R.same a (List.mem_append_right _ ha)
  have f1 : A.Fit (startBox []) c1 := by
    refine ⟨R.here.code, R.here.nmiOff, ⟨R.here.pc, R.here.sp, rfl, rfl, rfl, flags_mem _ R.flags, R.here.i, R.here.bad, fun d hd => ?_, R.mem.glob, fun _ _ => rfl⟩, R.mem⟩
    simp only [startBox, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, R.empty]
    · simp [VS.mem, R.first]
  refine (Thru.drop (Area.trip (js := []) lim ext _ _ _ _ gate (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f1 trivial)).bind fun c2 T => ?_
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit l e box same t =>
  obtain rfl := Option.some.inj e
  obtain ⟨y, hy, f2⟩ := box
  obtain rfl := List.mem_singleton.1 hy
  have w2 {a : UInt16} (ha : a ∈ w) : c2.p.ram a = c.p.ram a := (t.2.1 a ha).trans (w1 ha)
  have s2 : ∀ a ∈ saved, c2.p.ram a = c.p.ram a := fun a ha => (same a ha).trans (R.same a (List.mem_append_left _ ha))
  have still : m.Still c.p.ram c2.p.ram := .of_same fun a ha => w2 (wi a (List.mem_append_left _ ha))
  have f2' : A.Fit (gateBox st) c2 := by
    refine ⟨f2.code, f2.ctrl, { f2.hold with cells := fun d hd => ?_ }, f2.mem⟩
    rcases List.mem_append.1 (mem_sorted hd) with hd | hd
    · exact f2.hold.cells d (show d ∈ sorted _ from (rfl : sorted ([(0x340, .set [0]), (0x773, .set [0])] ++ []) = _) ▸ hd)
    · rw [w2 (wi _ (List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩)))]; exact hst d hd
  refine (Thru.drop (Area.trip lim ext _ _ _ _ _ head (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f2' (n1.after still))).mono fun c3 T => ?_
  replace T := T.after s2 still
  cases T with
  | done a b d e s t => exact .inl ⟨a, b, d.widen wd, e, s, t⟩
  | fit l e box s t =>
  obtain rfl := Option.some.inj e
  obtain ⟨y, hy, f3⟩ := box
  obtain rfl := List.mem_singleton.1 hy
  exact .inr ⟨f3, s, t⟩

theorem no_ext {A : Area} (h : A.ext.size = 0) : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]! := fun i hi => absurd hi (by omega)
theorem within_start : (nowF.cells ++ [0x0E, 0x747, 0x70B]).all nowCells.contains = true := by native_decide

/-! ## One area -/

/-- What is run in one area. -/
structure Halfway (A : Area) (ps : List Cells) : Prop extends Crosses A ps where
  sp : A.spec = late.spec
  wd : A.widensTo late = true
  so : (soleC.all fun d => (gAt A.G d.1).sub d.2) = true
  start : A.startOk nowCells = true
  gate : A.gateOk Open.headOf nowCells = true
  tables : Tables A

/-- Behind his routine, which is `M`. -/
def Runs (A : Area) (M : Ram → Ram → Prop) (c : Plan.Core) : Prop :=
  Thru A.spec (0xB15A :: V) c fun c' => A.Across 0xB15A 0xF7 moveRanges c.p.ram c' ∧ M c.p.ram c'.p.ram

theorem stack_of (k : Has stackS r) : FrameOk 0xF7 r := by
  have val {a : UInt16} {u : UInt8} (h' : (a, VS.set [u]) ∈ stackS) : r a = u := by simpa [VS.mem] using k _ h'
  intro e he
  have he : e ∈ ([(0x1F8, 0xF5), (0x1F9, 0xAE), (0x1FA, 0x77), (0x1FB, 0x81)] : List (UInt16 × UInt8)) := he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact val (by simp [stackS, moveStack])

theorem step_runs (W : Walks A) (h : At 0xB0E9 0xF7 c) (hf : c.p.regs.p &&& 0x3C = 0x24) (e8 : c.p.ram 0x0E ∈ ([8, 0xA] : List UInt8)) (m : A.Mem c.p.ram) (k : Has stackS c.p.ram) :
    Runs A Play.Stepped c := by
  refine (Area.moveTo W.move (P := Steady c.p.ram) (f := moveRam) h hf e8 (fun d hd => absurd hd List.not_mem_nil) m fun ks still inv w => ?_).mono ?_
  · exact Thru.move w.walks w.state (watch_spec A) still (m.quiet W.lim) ⟨h, fun _ _ => rfl, inv, stack_of k⟩
  · exact fun c' ⟨q, dry, st⟩ => ⟨q, q.same, dry, st⟩
theorem size_runs (W : Walks A) (h : At 0xB0E9 0xF7 c) (hf : c.p.regs.p &&& 0x3C = 0x24) (e8 : c.p.ram 0x0E = 0xA) (hB : c.p.ram 0x70B = 1) (m : A.Mem c.p.ram) (k : Has stackS c.p.ram) :
    Runs A Play.Sizing c := by
  refine (Area.moveTo W.size (P := c.p.ram 0x1D = 0 ∨ c.p.ram 0x1D = 1 ∨ c.p.ram 0x1D = 2) (f := sizeRam) h hf (by simp [e8]) (fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, hB]) m
    fun ks still inv w => ?_).mono ?_
  · exact Thru.size w (by rw [hB]; decide) (watch_spec A) still (m.quiet W.lim) ⟨h, fun _ _ => rfl, inv, stack_of k⟩
  · exact fun c' ⟨q, dry, st⟩ => ⟨q, q.same, dry, hB, st⟩

theorem held_moves : ((0x0E :: (heldH ++ stackS.map (·.1) ++ saved)).all fun a => decide (a < 0x800) && !inRanges moveRanges a) = true := by native_decide
theorem held_out {a : UInt16} (h : a ∈ 0x0E :: (heldH ++ stackS.map (·.1) ++ saved)) : a < 0x800 ∧ inRanges moveRanges a = false := by simpa using List.all_eq_true.1 held_moves a h
theorem go_plain : plain (modeAll ++ stackS) = true := by native_decide

/-- **With his routine**, normal or while his size changes: `G` are the timers, `M` the routine. -/
theorem goes_half {ps : List Cells} (H : Halfway A ps) {st : Cells} {G : Joint A} {M : Ram → Ram → Prop}
    (head : A.tripOk Open.headOf (some (0xB0E9, [goBox])) none nowF (cuts2 [(.must, pauseJoint A H.lim, nowF), (.gate, G, nowF)]) [gateBox st] [] = true)
    (wi : st.map (·.1) = [0x0E, 0x747, 0x70B]) (gn : ∀ x, G.need x) (ge : ∀ x y, G.eff x y → ∀ i, i ≠ 9 → i ≠ 0x747 → y i = x i)
    (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (two : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (hst : Has st c.p.ram) (e8 : c.p.ram 0x0E = 8 ∨ c.p.ram 0x0E = 0xA) (air : c.p.ram 0x1D = 0 ∨ c.p.ram 0x1D = 1 ∨ c.p.ram 0x1D = 2) (mm : A.Mem c.p.ram)
    (run : ∀ d : Plan.Core, Delayed2 c.p.ram d.p.ram → At 0xB0E9 0xF7 d → d.p.regs.p &&& 0x3C = 0x24 → A.Mem d.p.ram → Has stackS d.p.ram → Runs A M d)
    (up : ∀ x y, Delayed2 c.p.ram x → M x y → Up y ∧ ∃ p ∈ ps, Has p y) (g : Pace c.p.ram) :
    Thru late.spec [] c fun d => Paused c.p.ram d ∨ (Reached c.p.ram d ∧ Caught d.p.ram) := by
  have pm {x y : Ram} (s : nowF.Still x y) : poised.Still x y := ⟨fun a ha => s.1 a (List.mem_append_left _ (List.mem_append_left _ ha)), fun _ h => nomatch h⟩
  have dl {a b x y : Ram} (s1 : nowF.Still a b) (g : G.eff b x) (s2 : nowF.Still x y) : Delayed2 a y := fun i hi n m =>
    ((pm s2).1 i hi).trans ((ge _ _ g i n m).trans ((pm s1).1 i hi))
  have hh {x y : Ram} (s : nowF.Still x y) : ∀ a ∈ pausedCells, y a = x a := fun a ha => s.1 a ((by decide : ∀ a ∈ pausedCells, a ∈ nowF.held) a ha)
  have hc : ∀ a ∈ pausedCells, a ≠ 9 ∧ a ≠ 0x747 := by decide
  refine (first_part H.lim H.sp H.wd (no_ext H.ext) H.start H.gate head (by rw [wi]; exact within_start) h hf two hst mm ?_).bind fun d T => ?_
  · refine Needs2.cons (fun h => nomatch h) fun a h1 => ⟨trivial, fun b h2 => ?_⟩
    exact Needs2.cons (fun h => nomatch h) fun a' h3 => ⟨gn _, fun b' h4 => trivial⟩
  rcases T with R | ⟨f, s, t⟩
  · exact Thru.here R.here.bad (R.mem.quiet late_limits) (.inl ⟨R.here, R.flags, R.mem, R.two, R.same, hh (gate_end (es := []) R.rel (by simp))⟩)
  obtain ⟨x0, x1, t1, t2, t⟩ := t.must
  have t2 : x1 = x0 := t2
  subst t2
  obtain ⟨x2, x3, t3, t4, t⟩ := t.goes
  have t4 : G.eff x2 x3 := t4
  have t5 : nowF.Still x3 d.p.ram := t.2
  have u := dl (t1.trans t3) t4 t5
  have k : ∀ i ∈ pausedCells, d.p.ram i = c.p.ram i := fun i hi => (hh t5 i hi).trans ((ge _ _ t4 i (hc i hi).1 (hc i hi).2).trans (hh (t1.trans t3) i hi))
  obtain ⟨a1, a2, a3⟩ := at_fit f
  have a3 := a3.unsort go_plain
  have e8' : d.p.ram 0x0E = 8 ∨ d.p.ram 0x0E = 0xA := by rw [u _ (by decide) (by decide) (by decide)]; exact e8
  have air' : d.p.ram 0x1D = 0 ∨ d.p.ram 0x1D = 1 ∨ d.p.ram 0x1D = 2 := by rw [u _ (by decide) (by decide) (by decide)]; exact air
  have g' : Pace d.p.ram := g.same fun a ha => k a (List.mem_append_right _ ((by decide : ∀ a ∈ ([0xB5, 0xCE, 0x9F, 0x433, 0x709, 0x70A] : List UInt16), a ∈ hisCells) a ha))
  have both := (run d u a1 a2 f.mem a3.right).both (table_run H.tables a1 a2 f.mem e8' air' g') List.mem_cons_self (fun _ q => q.1.here.pc) (fun _ q => q.1)
  rw [← H.sp]
  refine Thru.drop ((both.mono_avoid (W := V) fun a ha => List.mem_cons_of_mem _ ha).bind fun e ⟨⟨q, mv⟩, _, pc, bx⟩ => ?_)
  obtain ⟨hU, p, hp, kp⟩ := up _ _ u mv
  have o {a : UInt16} (ha : a ∈ 0x0E :: (heldH ++ stackS.map (·.1) ++ saved)) : e.p.ram a = d.p.ram a := q.same a (held_out ha).1 (held_out ha).2
  refine (cross H.toCrosses q.here q.flags q.mem (a3.right.same fun x hx => o (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hx)))))
    (by rw [o List.mem_cons_self]; exact e8') hp kp hU pc bx).mono fun z ⟨B, C⟩ => .inr ⟨⟨⟨B.here, B.flags, B.mem.widen H.wd, rfl⟩, B.body, fun a ha => ?_, fun a ha => ?_, B.mode, sole_mem H.so B.mem⟩, C⟩
  · exact (B.saved a ha).trans ((o (List.mem_cons_of_mem _ (List.mem_append_right _ ha))).trans (s a ha))
  · exact (B.held a ha).trans ((o (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ ha)))).trans (k a (List.mem_append_left _ ha)))

/-! ## The heights, and behind call 73 of the loader the places -/

/-- Where he may be so that his place is known behind his routine. -/
structure Placed (r : Ram) : Prop where
  low : 2880 ≤ Scroll.screen r
  high : Scroll.screen r ≤ 3170
  pace : pace r < 810240

theorem placed_with {J : Ram → Ram → Prop} {l : List Cells} (p : Placed r) (hale : Hale r) (up : Awaits J l r)
    (num : ∀ c d, Delayed2 r c → Hale c → Truck False 0 0 2880 3170 c → J c d → Hale d ∧ pace d ≤ pace c + 768 ∧ Truck False 0 3 2880 3173 d) : Awaits J (placed l) r := by
  intro c d w st
  obtain ⟨u, hu, ku⟩ := up c d w st
  have dr : Drift r c := .of_same fun a ha => w a (by revert a; decide) (by revert a; decide) (by revert a; decide)
  have ld (a : UInt16) (ha : a ∈ loading.held) : c a = r a := w a (by revert a; decide) (by revert a; decide) (by revert a; decide)
  have T0 : Truck False 0 0 2880 3170 r := ⟨fun h => h.elim, fun h => h.elim, p.low, p.high⟩
  obtain ⟨g, pc, T⟩ := num c d w (dr.hale hale) (T0.congr ld) st
  rw [dr.pace] at pc
  have lo := T.low; have hi := T.high
  have s := shown_right g.firm.shown (by omega) (by omega)
  have b := place_split d
  have q := (Wide.pace_place g.firm.shown (UInt16.lt_iff_toNat_lt.2 (by rw [← screen_left]; show _ < 65283; omega)) (by rw [← screen_left]; omega)).1
  have pp := p.pace
  have o := (d 0x400).toNat_lt
  obtain ⟨v, hv, kv⟩ := Open.in_places (y := d) (by unfold placeR; omega) (by omega)
  exact ⟨u ++ v, List.mem_flatMap.2 ⟨v, hv, List.mem_map.2 ⟨u, hu, rfl⟩⟩, fun z hz => (List.mem_append.1 hz).elim (ku z) (kv z)⟩

theorem near_self (d : Ram) : Near [] d d := ⟨Follow.Still.refl _ _, fun _ _ => rfl, .inl rfl⟩

theorem step_places (p : Placed r) (hale : Hale r) (n : r 0x0E ≠ 0x0B) (z : r 0x70B = 0) (up : Awaits Play.Stepped Bed.heights r) : Awaits Play.Stepped (placed Bed.heights) r :=
  placed_with p hale up fun c d w g T st => by
    obtain ⟨a, b, t⟩ := moved_numbers (A := late) (w := False) (b := 0) g ((w _ (by decide) (by decide) (by decide)).trans z) (by rw [w _ (by decide) (by decide) (by decide)]; exact n)
      ⟨fun h => h.elim, fun h => h.elim, T.low, T.high⟩ (by decide) st (near_self d) (.inl rfl)
    exact ⟨a, by omega, ⟨fun h => h.elim, fun h => h.elim, t.low, t.high⟩⟩
theorem size_places (p : Placed r) (hale : Hale r) (up : Awaits Play.Sizing Rest.stands r) : Awaits Play.Sizing (placed Rest.stands) r :=
  placed_with p hale up fun c d w g T st => by
    obtain ⟨a, b, t⟩ := sized_numbers (A := late) (w := False) (b := 0) g ⟨fun h => h.elim, fun h => h.elim, T.low, T.high⟩ (by decide) st (near_self d) (.inl rfl)
    exact ⟨a, b, ⟨fun h => h.elim, fun h => h.elim, t.low, t.high⟩⟩

theorem up_of {l : Cells} (h : l ∈ Bed.heights ∨ l ∈ Rest.stands) (k : Has l r) : Up r := by
  have one {v : UInt8} {a : UInt16} (h : (VS.set [v]).mem (r a) = true) : r a = v := by simpa [VS.mem] using h
  have sky (k : Has skyC r) : Up r := by
    have := k (0xB5, .set [0, 0xFF]) (by simp [skyC])
    simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at this
    exact this.elim .inl fun e => .inr (.inl e)
  have above (k : Has aboveC r) : Up r := by
    have y := mem_bytes.1 (k (0xCE, bytes (· < 0xB0)) (by simp [aboveC]))
    exact .inr (.inr ⟨one (k (0xB5, .set [1]) (by simp [aboveC])), .inl (by have : (r 0xCE).toNat < 0xB0 := by simpa [UInt8.lt_iff_toNat_lt] using y
                                                                            omega)⟩)
  rcases h with h | h
  · simp only [Bed.heights, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact sky k
    · exact above k
    · have y := (byte_in (fun u => decide (0xB0 ≤ u.toNat ∧ u.toNat < 0xB5)) (by native_decide)).1 (k (0xCE, .set [0xB0, 0xB1, 0xB2, 0xB3, 0xB4]) (by simp [sunkC]))
      have v := mem_bytes.1 (k (0x9F, bytes (· < 0x80)) (by simp [sunkC]))
      simp only [decide_eq_true_eq] at y
      exact .inr (.inr ⟨one (k (0xB5, .set [1]) (by simp [sunkC])), .inr ⟨y.2, by simpa [UInt8.lt_iff_toNat_lt] using v⟩⟩)
  · simp only [Rest.stands, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact sky k
    · exact above k
    · exact .inr (.inr ⟨one (k (0xB5, .set [1]) (by simp [Rest.firmC])), .inl (by rw [one (k (0xCE, .set [0xB0]) (by simp [Rest.firmC]))]; decide)⟩)

theorem up_bare {M : Ram → Ram → Prop} {l : List Cells} (hl : ∀ x ∈ l, x ∈ Bed.heights ∨ x ∈ Rest.stands) (w : Awaits M l r) : ∀ x y, Delayed2 r x → M x y → Up y ∧ ∃ p ∈ [([] : Cells)], Has p y :=
  fun x y d m => have ⟨u, hu, ku⟩ := w x y d m; ⟨up_of (hl u hu) ku, [], List.mem_singleton.2 rfl, has_nil⟩
theorem up_placed {M : Ram → Ram → Prop} {l : List Cells} (hl : ∀ x ∈ l, x ∈ Bed.heights ∨ x ∈ Rest.stands) (w : Awaits M (placed l) r) :
    ∀ x y, Delayed2 r x → M x y → Up y ∧ ∃ p ∈ bandsOf Open.places, Has p y := fun x y d m => by
  obtain ⟨u, hu, ku⟩ := w x y d m
  obtain ⟨p, hp, hu⟩ := List.mem_flatMap.1 hu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
  exact ⟨up_of (hl v hv) (Has.left ku), p, hp, Has.right ku⟩

/-! ## The two areas -/

theorem all_tags {ps : List Cells} {is : List Nat} (h : tagsOk A ps is = true) {p : Cells} (hp : p ∈ ps) {i : Nat} (hi : i ∈ is) : crossOk A p tags[i]! = true :=
  List.all_eq_true.1 (List.all_eq_true.1 h p hp) i hi

theorem soon_half : Halfway soonS [[]] where
  lim := soon_walks.lim
  ext := by native_decide
  tags p hp i hi := by
    have : i ∈ [2] ∨ i ∈ [3] ∨ i ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    exact this.elim (all_tags soon_tags0 hp) fun h => h.elim (all_tags soon_tags1 hp) (all_tags soon_tags2 hp)
  climbs p hp i hi := by
    have : i ∈ [0, 1] ∨ i ∈ [2, 3] ∨ i ∈ [4, 5] ∨ i ∈ [6] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    rcases this with h | h | h | h
    · exact ⟨_, _, hp, h, soon_climbs0⟩
    · exact ⟨_, _, hp, h, soon_climbs1⟩
    · exact ⟨_, _, hp, h, soon_climbs2⟩
    · exact ⟨_, _, hp, h, soon_climbs3⟩
  leave := soon_leave
  sp := soon_same
  wd := soon_late
  so := soon_soles
  start := soon_start
  gate := soon_gate
  tables := soon_tables
theorem last_half : Halfway lastS (bandsOf Open.places) where
  lim := last_walks.lim
  ext := by native_decide
  tags p hp i hi := by
    have : p ∈ third 0 ∨ p ∈ third 1 ∨ p ∈ third 2 := by
      simp only [bandsOf, Open.places, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
      exact hp.imp (List.mem_singleton.2 ·) fun h => h.imp (List.mem_singleton.2 ·) (List.mem_singleton.2 ·)
    have hi := List.mem_range.2 hi
    exact this.elim (all_tags last_tags0 · hi) fun h => h.elim (all_tags last_tags1 · hi) (all_tags last_tags2 · hi)
  climbs p hp i hi := by
    have hp : p ∈ third 0 ∨ p ∈ third 1 ∨ p ∈ third 2 := by
      simp only [bandsOf, Open.places, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
      exact hp.imp (List.mem_singleton.2 ·) fun h => h.imp (List.mem_singleton.2 ·) (List.mem_singleton.2 ·)
    have : i ∈ [0, 1, 2, 3] ∨ i ∈ [4, 5, 6] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    rcases hp with hp | hp | hp <;> rcases this with h | h
    · exact ⟨_, _, hp, h, last_climbs0a⟩
    · exact ⟨_, _, hp, h, last_climbs0b⟩
    · exact ⟨_, _, hp, h, last_climbs1a⟩
    · exact ⟨_, _, hp, h, last_climbs1b⟩
    · exact ⟨_, _, hp, h, last_climbs2a⟩
    · exact ⟨_, _, hp, h, last_climbs2b⟩
  leave := last_leave
  sp := last_same
  wd := last_late
  so := last_soles
  start := last_start
  gate := last_gate
  tables := last_tables

/-! ## The modes -/

/-- **What he may be doing with his routine running**: normal control, or hurt. -/
inductive Goes (r : Ram) : Prop
  | ctrl (does : r 0x0E = 8) (free : r 0x747 = 0) (size : r 0x70B = 0)
  | hurt (h : Hurts r) (size : r 0x70B = 0 ∨ r 0x70B = 1)
/-- Hurt, and his routine does not run, or the injury ends. -/
structure Stays (r : Ram) : Prop where
  does : r 0x0E = 0xA
  count : ∃ d ∈ stills, Play.within d.2.1 d.2.2 (r 0x747) = true

theorem still_within : (frozenP.cells ++ [0x0E, 0x747]).all frozenCells.contains = true := by native_decide

/-- **Frozen**: row 11 stays as it is, and so does all of `frozen`. -/
theorem still_reach (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (two : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (mm : late.Mem c.p.ram) (s : Soled c.p.ram) (S : Stays c.p.ram) :
    Thru late.spec [] c fun d => Paused c.p.ram d ∨ (Reached c.p.ram d ∧ ∀ a ∈ frozen, d.p.ram a = c.p.ram a) := by
  obtain ⟨e, d, hd, ct⟩ := S
  have dA : d.1 = 0xA := by revert hd; simp only [stills, List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl) <;> rfl
  have hst : Has (stLull d) c.p.ram := fun x hx => by
    simp only [stLull, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp [VS.mem, dA, e]
    · exact mem_bytes.2 ct
  have hh {x y : Ram} (s : frozenP.Still x y) : ∀ a ∈ heldH ++ rowEleven ++ frozen, y a = x a := fun a ha => s.1 a ((by
    rcases List.mem_append.1 ha with ha | ha
    · rcases List.mem_append.1 ha with ha | ha
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ha))
      · exact List.mem_append_left _ (List.mem_append_right _ ha)
    · exact List.mem_append_right _ ha))
  have hc : ∀ a ∈ 0x0E :: (heldH ++ rowEleven ++ frozen), a ≠ 9 ∧ a ≠ 0x747 := by decide
  have pz : ∀ a ∈ pausedCells, a ∈ heldH ++ rowEleven ++ frozen := by decide
  refine (first_part late_limits rfl (by native_decide) (Area.routine late_loader) still_start still_gate (List.all_eq_true.1 still_head d hd) still_within h hf two hst mm
    (Needs2.trivial (fun j hj r => by simp only [frozenJs, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> exact True.intro) _)).mono fun d T => ?_
  rcases T with R | ⟨f, sv, t⟩
  · exact .inl ⟨R.here, R.flags, R.mem, R.two, R.same, fun a ha => hh (gate_end (es := []) R.rel (by simp)) a (pz a ha)⟩
  · obtain ⟨x0, x1, t1, t2, t⟩ := t.must
    have t2 : x1 = x0 := t2
    subst t2
    obtain ⟨x2, x3, t3, t4, t⟩ := t.goes
    have t4 : Tocked x2 x3 := t4
    have k : ∀ i ∈ heldH ++ rowEleven ++ frozen, d.p.ram i = c.p.ram i := fun i hi => (t.2.1 i hi).trans ((t4.2.2.2 i (hc i (List.mem_cons_of_mem _ hi)).2 (hc i (List.mem_cons_of_mem _ hi)).1).trans
      (hh (t1.trans t3) i hi))
    refine .inr ⟨⟨⟨⟨f.hold.pc, f.code, f.hold.bad, f.hold.i, f.ctrl, f.hold.sp⟩, mem_flags _ f.hold.p, f.mem, rfl⟩, fun d hd => Map.tells_mem (List.all_eq_true.1 middle_body d hd) f.hold.cells, sv,
      fun i hi => k i (List.mem_append_left _ (List.mem_append_left _ hi)), ?_, s.same fun i hi => k i (List.mem_append_left _ (List.mem_append_right _ hi))⟩, fun i hi => k i (List.mem_append_right _ hi)⟩
    rcases t.2.2 (0x0E, anyV) (List.mem_singleton.2 rfl) with x | x
    · rw [x, t4.2.2.2 _ (by decide) (by decide), (t1.trans t3).1 _ (by decide), e]; decide
    · exact x

/-- **What is asked of him and of the map.** -/
structure Fine (r : Ram) : Prop where
  doing : Goes r ∨ Stays r
  opened : Opened r
  few : (r 0x73D).toNat ≤ 31
  hale : Hale r
  ready : Readied r
  gap : Scroll.screen r + 384 = ahead r
  high : Scroll.screen r ≤ 3170
  pace : pace r < 810240

theorem opened_soled (o : Opened r) : Soled r := by
  have e : (soleC.all fun d => (Bed.says Open.soonSheet.extra d.1).sub d.2 && (Bed.says Open.lastSheet.extra d.1).sub d.2) = true := by native_decide
  intro d hd
  have e := List.all_eq_true.1 e d hd
  simp only [Bool.and_eq_true] at e
  rcases o with ⟨k, _⟩ | ⟨k, _⟩
  · exact VS.sub_sound e.1 (Bed.says_mem k d.1)
  · exact VS.sub_sound e.2 (Bed.says_mem k d.1)

/-- **From the start of a frame to the enemies**, his routine running. -/
theorem reach (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (two : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (mm : late.Mem c.p.ram) (F : Fine c.p.ram) (D : Goes c.p.ram) (g : Pace c.p.ram) :
    Thru late.spec [] c fun d => Paused c.p.ram d ∨ (Reached c.p.ram d ∧ Caught d.p.ram) := by
  have cn : ∀ x y, Counted x y → ∀ i, i ≠ 9 → i ≠ 0x747 → y i = x i := fun _ _ g i n _ => g.2 i n
  have tk : ∀ x y, Tocked x y → ∀ i, i ≠ 9 → i ≠ 0x747 → y i = x i := fun _ _ g i n m => g.2.2.2 i m n
  have sort := F.opened.sort F.few
  have air := F.hale.firm.falls.state
  have pl (x : 3264 ≤ ahead c.p.ram) : Placed c.p.ram := ⟨by have := F.gap; omega, F.high, F.pace⟩
  have soonM (s : Open.soonSheet.Holds c.p.ram) : soonS.Mem c.p.ram := adds_mem soon_adds mm s.1
  have lastM (s : Open.lastSheet.Holds c.p.ram) : lastS.Mem c.p.ram := adds_mem last_adds mm s.1
  have hb : ∀ x ∈ Bed.heights, x ∈ Bed.heights ∨ x ∈ Rest.stands := fun _ => .inl
  have hs : ∀ x ∈ Rest.stands, x ∈ Bed.heights ∨ x ∈ Rest.stands := fun _ => .inr
  have md {d : Plan.Core} (u : Delayed2 c.p.ram d.p.ram) (a : UInt16) (ha : a ∈ poised.held ∧ a ≠ 9 ∧ a ≠ 0x747 := by decide) : d.p.ram a = c.p.ram a := u a ha.1 ha.2.1 ha.2.2
  cases D with
  | ctrl does free size =>
    have hst : Has st8 c.p.ram := fun d hd => by
      simp only [st8, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> simp [VS.mem, does, free, size]
    have up := F.ready.1 size
    rcases sort with ⟨s, _⟩ | ⟨s, x⟩
    · exact goes_half soon_half soon_ctrl rfl (fun _ => trivial) cn h hf two hst (.inl does) air (soonM s) (fun d u a1 a2 m k => step_runs soon_walks a1 a2 (by rw [md u 0x0E, does]; decide) m k) (up_bare hb up) g
    · exact goes_half last_half last_ctrl rfl (fun _ => trivial) cn h hf two hst (.inl does) air (lastM s) (fun d u a1 a2 m k => step_runs last_walks a1 a2 (by rw [md u 0x0E, does]; decide) m k)
        (up_placed hb (step_places (pl x) F.hale (by rw [does]; decide) size up)) g
  | hurt H size =>
    have hst {z : UInt8} (e : c.p.ram 0x70B = z) : Has (stSmart z) c.p.ram := fun d hd => by
      simp only [stSmart, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · simp [VS.mem, H.1]
      · exact mem_bytes.2 H.2
      · simp [VS.mem, e]
    rcases size with z | z
    · have up := F.ready.1 z
      rcases sort with ⟨s, _⟩ | ⟨s, x⟩
      · exact goes_half soon_half soon_hurt rfl (fun _ => trivial) tk h hf two (hst z) (.inr H.1) air (soonM s) (fun d u a1 a2 m k => step_runs soon_walks a1 a2 (by rw [md u 0x0E, H.1]; decide) m k) (up_bare hb up) g
      · exact goes_half last_half last_hurt rfl (fun _ => trivial) tk h hf two (hst z) (.inr H.1) air (lastM s) (fun d u a1 a2 m k => step_runs last_walks a1 a2 (by rw [md u 0x0E, H.1]; decide) m k)
          (up_placed hb (step_places (pl x) F.hale (by rw [H.1]; decide) z up)) g
    · have up := F.ready.2 z
      rcases sort with ⟨s, _⟩ | ⟨s, x⟩
      · exact goes_half soon_half soon_size rfl (fun _ => trivial) tk h hf two (hst z) (.inr H.1) air (soonM s) (fun d u a1 a2 m k => size_runs soon_walks a1 a2 (by rw [md u 0x0E, H.1]) (by rw [md u 0x70B, z]) m k)
          (up_bare hs up) g
      · exact goes_half last_half last_size rfl (fun _ => trivial) tk h hf two (hst z) (.inr H.1) air (lastM s) (fun d u a1 a2 m k => size_runs last_walks a1 a2 (by rw [md u 0x0E, H.1]) (by rw [md u 0x70B, z]) m k)
          (up_placed hs (size_places (pl x) F.hale up)) g

#print axioms reach
end Smb.Level.Surface.Lanes
