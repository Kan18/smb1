import Smb.Level.Surface.UnitBox
import Smb.Level.Surface.PerchTick

/-!
# His box behind a frame in which he is hurt and his routine runs

His collision box (`$4AC`, `$4AE`) is made in his routine, for the place he has there. While he is hurt nothing is done to it from there to the end of the frame, and he is pushed by a pixel at most.

* `runs_boxed`: his routine, with or without movement, and at its end the box (`Boxed`). As in `UnitBox.lean` the two are read off the same run. The two checks here are of short stretches of his routine.
* `Area.boxes_ache`: a tick from `Aches` is paused, or it ends with a box from the place in front of the collision (`Made`).

Nothing here is about one level.
-/
namespace Smb.Level.Surface.Tread
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play Smb.Routine Smb.Sim.Leaf
open Smb.Routine.EnemyBox (at16 HisAt hisCalls boxData his_run hisRun)
open Smb.Level.Surface.Steer (Boxed)
open Smb.Level.Play.Shrink (Front Paused still hurtC homeC shrinkC)
open Smb.Level.Play.Ache (Aches Runs Left)
open Smb.Level.Play.Idle (hundreds)

variable {r r' : Ram} {c c' : Plan.Core}

/-! ## The checks -/

theorem to_box : passing.stretchOk frameHints 0xB0E9 0xB152 0xF7 [(0x0E, .set [0xA])] moveRanges = true := by native_decide
theorem his_ok : passing.familiesOk headHints .top 0xB152 0xB15A 0xF7 boxFam = true := by native_decide
theorem his_rows : (gAt passing.G 0x499).sub (.set [0, 1, 2]) = true := by native_decide

/-! ## The box -/

/-- `Area.did`, up to the first visit of the end. -/
theorem _root_.Smb.Level.Play.Area.did_first {A : Area} {hints : String} {x : VS} {pc end_ : UInt16} {s : UInt8} {fam : List Family}
    (hp : A.familiesOk hints x pc end_ s fam = true) {F : Family} (hF : F ∈ fam) {q : Smb.Level.Play.Case} (hq : q ∈ F.cases) {c : Plan.Core} (h : At pc s c)
    (hf : c.p.regs.p &&& 0x3C = 0x24) (hx : x.mem c.p.regs.x = true) (hpre : ∀ d ∈ q.pre, d.2.mem (c.p.ram d.1) = true) (m : A.Mem c.p.ram) :
    Thru A.spec (end_ :: V) c fun c' => A.Across end_ s F.writes c.p.ram c' ∧ x.mem c'.p.regs.x = true ∧ ∃ l ∈ q.posts, Has l c'.p.ram := by
  simp only [Area.familiesOk, Bool.and_eq_true] at hp
  obtain ⟨hl, hp⟩ := hp
  have hp := List.all_eq_true.1 (List.all_eq_true.1 hp F hF) q hq
  simp only [Area.caseFits, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
  generalize build _ _ _ _ _ _ _ _ = ps at hp
  obtain ⟨⟨hall, hne⟩, ⟨⟨⟨⟨hent, hex⟩, hab⟩, hsv⟩, hlt⟩, hge⟩ := hp
  simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    List.contains_eq_mem, List.mem_range, Bool.or_eq_true] at hent hex hab hsv hlt hge
  obtain ⟨e', he', hle⟩ := hent
  have hk := (checked_of_procOk (allOk_at hall (ps.size - 1) (by omega) (by omega))).keeps
  have hold : Smb.Abs.Holds (fun _ => true) A.G c.p.ram { extEntry pc s with x := x, cells := q.pre } c.p :=
    ⟨h.pc, h.sp, rfl, hx, rfl, flags_mem _ hf, h.i, h.bad, hpre, m.glob, fun _ _ => rfl⟩
  refine (calls_sound (env hl) hall (fun i hi => absurd hi (Nat.not_lt_zero i)) _ (by omega) c h.code h.nmiOff m.base
    (fun n hn => m.rel n (hlt n hn)) ⟨e', he', { holds_le hold hle with frame := fun _ _ => rfl }⟩).mono ?_
  rintro c' ⟨hc', ho', _, ⟨y, hy, hh, hr⟩ | ⟨y, hy, _⟩⟩
  · obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, l, hl', h5⟩ := hex y hy
    refine ⟨⟨⟨hh.pc.trans h1, hc', hh.bad, hh.i, ho', hh.sp.trans h2⟩, mem_flags _ (VS.sub_sound h3 hh.p),
      ⟨(env hl).keep _ _ (fun a ha => hh.frame a (hk a ha)) m.base, hh.glob, fun n hn => hr n (hge n hn)⟩, fun a ha hw => ?_⟩, VS.sub_sound h4 hh.x,
      l, hl', fun d hd => VS.sub_sound (h5 d hd) (known_mem hh d.1)⟩
    have := hsv a.toNat (UInt16.lt_iff_toNat_lt.1 ha)
    rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, hw] at this
    exact hh.frame a (this.resolve_left (by decide))
  · rw [hab] at hy; exact absurd hy List.not_mem_nil

set_option maxRecDepth 100000 in
/-- `his_at`, in any area. -/
theorem his_at' (h : At 0xB152 0xF7 c) (hb : (VS.set [0, 1, 2]).mem (c.p.ram 0x499) = true) : HisAt c.p.ram (hisRun c.p) := by
  have m := his_rom
  simp only [Bool.and_eq_true] at m
  obtain ⟨⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩ := m
  have hc := h.code
  have c1 := codeAt_rom hc m1 (by simp [hisCalls])
  have c2 := codeAt_rom hc m2 (by simp [relativePlayerPositionCode])
  have c3 := codeAt_rom hc m3 (by simp [relWOfsCode])
  have c4 := codeAt_rom hc m4 (by simp [getObjRelativePositionCode])
  have c5 := codeAt_rom hc m5 (by simp [boundingBoxCoreCode])
  have c6 := codeAt_rom hc m6 (by simp [boxData])
  have e1 := h.pc; have e2 := h.bad; have e3 := h.i; have e4 := h.sp
  clear h hc
  generalize c.p = p at *
  obtain ⟨⟨_, a, x, y, sp, fl⟩, r, prg, cyc, _⟩ := p
  simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at e1 e2 e3 e4 hb
  subst e1 e2 e4
  exact his_run _ hb a x y fl r prg cyc c1 c2 c3 c4 c5 c6 (by simpa using e3) rfl

/-- `Thru.size`, up to the call that places him on the screen. -/
theorem size_to_box {S : Spec} {ks : List Rows} (n3 : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2) (size : r 0x70B ≠ 0) (watch : Watch S) (still : stillRows ks = true)
    (out : S.out r = false) (h : Smb.Sim.Stage (Smb.Level.Inv ks) r 0xB0E9 0xF7 c) :
    Thru S playerAvoid c (Smb.Sim.Stage (Smb.Level.Inv ks) (scrollApply (ctrl2Apply (msPreApply (ctrlInApply r)))) 0xB152 0xF7) := by
  obtain ⟨t1, t2, -, -, -, -, -⟩ := calm_tables
  obtain ⟨-, -, u3, u4, u5, u6, u7⟩ := calm_tables2
  have none : ∀ q : Ram, Rows.Holds [] q := fun _ _ hd => absurd hd (by simp)
  have o1 := calm_ctrlIn.out watch out
  have o2 := calm_ms.out watch o1
  have e1 : ctrlInApply r 0x1D = r 0x1D := by
    simp only [ctrlInApply, show ((0x1D : UInt16) == 0x6FC) = false from rfl, show ((0x1D : UInt16) == 0x0A) = false from rfl,
      show ((0x1D : UInt16) == 0x0B) = false from rfl, show ((0x1D : UInt16) == 0x0C) = false from rfl, Bool.cond_false, Bool.cond_self]
  have sz : msPreApply (ctrlInApply r) 0x70B ≠ 0 := by
    have e : msPreApply (ctrlInApply r) 0x70B = r 0x70B := Fall.pre_same r 0x70B (by decide)
    rw [e]; exact size
  refine (Thru.free [] (none _) t1 (done_ctrlIn (still_ctrlIn.keeps still) r) watch out h).bind fun _ h => ?_
  refine (Thru.free [(0x1D, .set [0, 1, 2])] (by
    intro d hd
    obtain rfl := List.mem_singleton.1 hd
    show (VS.set [0, 1, 2]).mem (ctrlInApply r 0x1D) = true
    rw [e1]; rcases n3 with e | e | e <;> rw [e] <;> rfl) t2
    (done_msPre (still_ms.keeps still) _ (by rw [e1]; rcases n3 with e | e | e <;> rw [e] <;> decide)) watch o1 h).bind fun _ h => ?_
  refine (size_step sz watch o2 h).bind fun _ h => ?_
  refine (Thru.free [] (none _) u3 (done_ctrl2 (still_ctrl2.keeps still) _) watch o2 h).bind fun _ h => ?_
  have o4 := calm_ctrl2.out watch o2
  refine (Thru.free [] (none _) u4 (done_scroll (still_scroll.keeps still) _) watch o4 h).bind fun _ h => ?_
  have o5 := calm_scroll.out watch o4
  simp only [Bool.and_eq_true] at u6
  exact Thru.leafWith check_offs1 u6.1 (leafStill_pre u6.2) (leafStill_keeps u6.2 still) watch o5 h

/-! ## His routine -/

/-- What is known where his routine begins, for either size. -/
def startC : Cells := hurtC [0, 1] ++ homeC

theorem frame_ok (h : Shrink.Mid 0xB0E9 0xF7 startC c) : FrameOk 0xF7 c.p.ram := by
  have val {a : UInt16} {u : UInt8} (h' : (a, VS.set [u]) ∈ startC ++ bodyC) : c.p.ram a = u := by simpa [VS.mem] using h.cells _ h'
  intro e he
  have he : e ∈ ([(0x1F8, 0xF5), (0x1F9, 0xAE), (0x1FA, 0x77), (0x1FB, 0x81)] : List (UInt16 × UInt8)) := he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact val (by simp [startC, hurtC, homeC, bodyC])

/-- The box, given that `$B15A` is not met before `$B152`. -/
theorem box_first (h : Shrink.Mid 0xB0E9 0xF7 startC c) {R : Plan.Core → Prop} (to : Thru passing.spec playerAvoid c R) (hr : ∀ c', R c' → c'.p.regs.pc = 0xB152) :
    Thru passing.spec (0xB15A :: V) c fun c' => c'.p.regs.pc = 0xB15A ∧ Boxed c'.p.ram := by
  have eA : (VS.set [0xA]).mem (c.p.ram 0x0E) = true := h.cells (0x0E, .set [0xA]) (by simp [startC, hurtC])
  refine ((Area.stretch to_box h.here h.flags (fun d hd => by rw [List.mem_singleton.1 hd]; exact eA) h.mem).avoiding to (e := 0xB15A) (by decide) hr).bind fun c1 q => ?_
  have run := Area.did_first his_ok (List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) q.here q.flags rfl (fun _ h => absurd h List.not_mem_nil) q.mem
  refine (run.value (b := 0xB15A) (Z := fun f => f.ram 0x4AC = c1.p.ram 0x86 - c1.p.ram 0x71C + 2 ∧ f.ram 0x4AE = c1.p.ram 0x86 - c1.p.ram 0x71C + 14 ∨
      f.ram 0x4AC = c1.p.ram 0x86 - c1.p.ram 0x71C + 3 ∧ f.ram 0x4AE = c1.p.ram 0x86 - c1.p.ram 0x71C + 13) List.mem_cons_self
    (fun _ a => a.1.here.pc) ⟨_, rfl, his_at' q.here (VS.sub_sound his_rows (q.mem.glob 0x499))⟩).mono ?_
  rintro c' ⟨⟨a, _, _⟩, z⟩
  refine ⟨a.here.pc, ?_⟩
  unfold Boxed HisBox edge16
  rw [at16_low, a.same 0x86 (by decide) (by decide), a.same 0x71C (by decide) (by decide)]
  exact z

private theorem start_out : ∀ d ∈ startC ++ bodyC, d.1 < 0x800 ∧ inRanges moveRanges d.1 = false := by decide
private theorem saved_out : ∀ a ∈ saved, a < 0x800 ∧ inRanges moveRanges a = false := by decide

/-- **His routine**, whatever his size does, and the box it makes. -/
theorem runs_boxed (h : Shrink.Mid 0xB0E9 0xF7 startC c) (fl : Fall.Falls c.p.ram) :
    Thru passing.spec [] c fun c' => Shrink.Mid 0xB15A 0xF7 startC c' ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧ (c'.p.ram 0x1D = 0 ∨ c'.p.ram 0x1D = 1 ∨ c'.p.ram 0x1D = 2) ∧
      Runs c.p.ram c'.p.ram ∧ Boxed c'.p.ram := by
  have out := h.mem.quiet passing_limits
  have fin {f : Ram → Ram} {es : Cells} (hp : passing.stretchAt frameHints [0xA] es = true) (hes : ∀ d ∈ es, d.2.mem (c.p.ram d.1) = true)
      (val : ∀ ks, stillRows ks = true → Smb.Sim.Stage (Smb.Level.Inv ks) c.p.ram 0xB0E9 0xF7 c → Thru passing.spec playerAvoid c (Smb.Sim.Stage (Smb.Level.Inv ks) (f c.p.ram) 0xB15A 0xF7))
      (to : ∀ ks, stillRows ks = true → Smb.Sim.Stage (Smb.Level.Inv ks) c.p.ram 0xB0E9 0xF7 c → ∃ g : Ram, Thru passing.spec playerAvoid c (Smb.Sim.Stage (Smb.Level.Inv ks) g 0xB152 0xF7))
      (post : Fall.Dry c.p.ram → ∀ d : Ram, (∀ a, a < 0x800 → inRanges moveRanges a = false → d a = c.p.ram a) → AgreeM d (f c.p.ram) → Runs c.p.ram d ∧ (d 0x1D = 0 ∨ d 0x1D = 1 ∨ d 0x1D = 2)) :
      Thru passing.spec [] c fun c' => Shrink.Mid 0xB15A 0xF7 startC c' ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧ (c'.p.ram 0x1D = 0 ∨ c'.p.ram 0x1D = 1 ∨ c'.p.ram 0x1D = 2) ∧
        Runs c.p.ram c'.p.ram ∧ Boxed c'.p.ram := by
    simp only [Area.stretchAt, Bool.and_eq_true, List.any_eq_true, List.mem_range] at hp
    obtain ⟨⟨⟨⟨hst, h778⟩, h704⟩, h70E⟩, n, hn, hb⟩ := hp
    have dry : Fall.Dry c.p.ram := ⟨zero_mem h704 (h.mem.glob _), zero_mem h70E (h.mem.glob _)⟩
    have eA : (VS.set [0xA]).mem (c.p.ram 0x0E) = true := h.cells (0x0E, .set [0xA]) (by simp [startC, hurtC])
    have table := Area.stretch hst h.here h.flags (fun d hd => by
      rcases List.mem_cons.1 hd with rfl | hd
      · exact eA
      · exact hes d hd) h.mem
    have st : Smb.Sim.Stage (Smb.Level.Inv moveRows) c.p.ram 0xB0E9 0xF7 c := ⟨h.here, fun _ _ => rfl, ⟨⟨_, List.mem_singleton.2 rfl, fun d hd => by
        rw [List.mem_singleton.1 hd]; exact VS.sub_sound h778 (h.mem.glob 0x778)⟩, (h.mem.rel n hn).2 hb⟩, frame_ok h⟩
    obtain ⟨g, to⟩ := to _ moveRows_still st
    have one := table.join (fun _ q => q.here.pc) (val _ moveRows_still st) (by decide) (fun _ q => q.here.pc) fun δ _ t q ok => jsr_ok t q.here ok
    refine Thru.drop (((one.both (box_first h to fun _ q => q.here.pc) List.mem_cons_self (fun _ q => q.1.here.pc) (fun _ q => q.1)).mono_avoid
      fun _ ha => List.mem_cons_of_mem _ ha).mono ?_)
    rintro c' ⟨⟨q, v⟩, _, b⟩
    obtain ⟨R, s⟩ := post dry _ q.same v.agree
    exact ⟨⟨q.here, q.flags, q.mem, fun d hd => by rw [q.same _ (start_out d hd).1 (start_out d hd).2]; exact h.cells d hd⟩, fun a ha => q.same a (saved_out a ha).1 (saved_out a ha).2, s, R, b⟩
  have eA : c.p.ram 0x0E = 0xA := by simpa [VS.mem] using h.cells (0x0E, .set [0xA]) (by simp [startC, hurtC])
  have eB : c.p.ram 0x70B = 0 ∨ c.p.ram 0x70B = 1 := by simpa [VS.mem] using h.cells (0x70B, .set [0, 1]) (by simp [startC, hurtC])
  rcases eB with z | z
  · by_cases dry : Fall.Dry c.p.ram
    · have w : Steady c.p.ram := ⟨fl.state, Fall.walks dry fl z⟩
      refine fin (f := moveRam) Shrink.step_ok (fun _ hd => absurd hd List.not_mem_nil) (fun ks still st => Thru.move w.walks w.state (watch_spec passing) still out st)
        (fun ks still st => ⟨_, Thru.to_box w.walks w.state (watch_spec passing) still out st⟩) fun dry d same ag => ⟨.inl ⟨z, same, dry, fun _ => ag⟩, ?_⟩
      rw [ag 0x1D (by decide), Stride.moveRam_eq]
      exact (move_falls' dry fl (by rw [eA]; decide)).state
    · exact absurd ⟨by
        have hp := Shrink.step_ok
        simp only [Area.stretchAt, Bool.and_eq_true] at hp
        exact zero_mem hp.1.1.2 (h.mem.glob _), by
        have hp := Shrink.step_ok
        simp only [Area.stretchAt, Bool.and_eq_true] at hp
        exact zero_mem hp.1.2 (h.mem.glob _)⟩ dry
  · have sz : c.p.ram 0x70B ≠ 0 := by rw [z]; decide
    refine fin (f := sizeRam) Shrink.size_ok (fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, z]) (fun ks still st => Thru.size fl.state sz (watch_spec passing) still out st)
      (fun ks still st => ⟨_, size_to_box fl.state sz (watch_spec passing) still out st⟩) fun dry d same ag => ⟨.inr ⟨same, dry, z, fun _ => ag⟩, ?_⟩
    rw [ag 0x1D (by decide)]
    exact Shrink.size_state dry fl.state

/-! ## The tick -/

/-- **Such a frame**: it is paused, or his box was made in front of the collision (`d`). -/
inductive Made (r r' : Ram) : Prop
  | paused (same : Paused r r')
  | runs (p d : Ram) (count : Front r p) (move : Runs p d) (box : Boxed d) (left : Left d r')

theorem made_body (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (mem : passing.Mem c.p.ram) (z : Aches c.p.ram)
    (h0 : c.p.ram 0x746 = 0) (h1 : hundreds.2.mem (c.p.ram 0x7F8) = true) : Thru passing.spec [] c (passing.Ran Made c.p.ram) := by
  refine (Mapped.front_map h hf h2 mem fun d hd => by
    simp only [shrinkC, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · simp [Idle.early, VS.mem, h0]
    · simp [VS.mem, z.task]
    · exact mem_bytes.2 z.count
    · simpa [VS.mem] using z.size).bind fun c1 R => ?_
  rcases R with R | ⟨m1, s1, f, _⟩
  · exact Thru.here R.here.bad (R.mem.quiet passing_limits) ⟨R.here, R.flags, R.mem, R.two, R.same, .paused R.rel⟩
  have e (i : UInt16) (hi : i ∈ still) (a : i ≠ 0x747) (b : i ≠ 0x09) := f.same i hi a b
  refine (runs_boxed m1 (z.falls.congr fun i hi => e i (by revert i; decide) (by revert i; decide) (by revert i; decide))).bind fun c2 ⟨m2, s2, st, mv, bx⟩ => ?_
  have o (i : UInt16) (hi : i ∈ ([0x746, 0x7F8] : List UInt16)) : c2.p.ram i = c.p.ram i := by
    have a : i ∈ still := by revert i; decide
    have b : i < 0x800 := by revert i; decide
    have n : inRanges moveRanges i = false := by revert i; decide
    rw [mv.elim (fun m => m.2.same i b n) fun m => m.same i b n]
    exact f.same i a (by revert i; decide) (by revert i; decide)
  exact (Ache.behind_shove m2 st (by rw [o _ (by simp)]; exact h0) (by rw [o _ (by simp)]; exact h1)).mono fun c3 R =>
    ⟨R.here, R.flags, R.mem, R.two, fun i hi => ((R.same i hi).trans (s2 i hi)).trans (s1 i hi), .runs _ _ f mv bx R.rel⟩

/-- **The tick**, in any area that fits `clock`. -/
theorem _root_.Smb.Level.Play.Area.boxes_ache {A : Area} (hA : A.fitsClock = true) (he : Entry A.Between c) (t : Timed c.p.ram) (h0 : c.p.ram 0x746 = 0) (h100 : 100 ≤ count c.p.ram)
    (z : Aches c.p.ram) (k : Tick oneOne c 1 c') : Made c.p.ram c'.p.ram :=
  have e := Area.ending_entry hA he t
  ((Shrink.passing_tick e fun _ h hf er => made_body h hf (er ▸ e.ram.two) (er ▸ e.ram.mem) (er ▸ z) (er ▸ h0) (er ▸ Play.hundred t.digits h100)).2 1 c' k).2.ram.2

#print axioms Area.boxes_ache
end Smb.Level.Surface.Tread
