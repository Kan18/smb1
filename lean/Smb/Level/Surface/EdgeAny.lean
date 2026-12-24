import Smb.Level.Surface.EdgeReach
import Smb.Level.Surface.MastGrab

/-!
# In front of a grab, for any pole column and any area (`EdgeReach`)

`Halves A P G Foes Start kept`: the six pieces of a frame that are checked against the ROM in the area `A`, each by name. `P` is the pole's column, `G` the pixel right of which no enemy reaches him,
`Foes` what is said of the enemies' cells `kept`, `Start` what else the start of the frame has to give.
`edge_off_at`, `edge_reach_at`: with them, who takes the pole in this tick is at pixel `16 P` − 12.5 or further.
`late_halves`: the area `late` with 1-1's pole has the six pieces, `edge_reach_one`: 1-1's theorem as an instance.
-/

namespace Smb.Level.Surface.Steer
set_option maxRecDepth 12000
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall
open Smb.Level.Room (lower)
open Smb.Level.Surface.Round (Sane)
open Smb.Bound.SpeedLink (HC hc speedOk)
open Smb.Routine.EnemyBox (at16)
open Smb.Level.Surface.Mast

variable {r r' s q e : Ram} {c : Plan.Core} {A : Area} {P G : Nat} {Foes Start : Ram → Prop} {kept : List UInt16}

/-! ## His own part, without an area

As in `EdgeWay` and `EdgePole`. Of the area these need only that he is on dry land. -/

private theorem page_wide {h h' c c' m m' : UInt8} (k : h ≤ 1) (t : h = 0 → 9 ≤ c) (u : h = 1 → cat c m < 0xB100) (n : Near24 (high24 h c m) (high24 h' c' m')) : h' ≤ 1 := by
  unfold Near24 high24 at n
  unfold cat at u
  bv_decide

section
variable (f : FitW r) (d : Fall.Dry r ∧ r 0x74E = 1) (h : Same r s)
include f h d
/-- **What is asked of him up and down**, on the screen. -/
theorem FitW.strolls_dry (e8 : r 0x0E = 8) (one : s 0xB5 = 1) : Strolls s where
  dry := h.dry d.1
  engine := (h _ (by decide)).trans e8
  one := one
  land := by rw [h _ (by decide), d.2]; decide
  falls := f.falls h
  row z := ((f.air h).row z).1
  speed := by rw [h _ (by decide)]; exact f.speed
/-- A frame does not take him below the screen. -/
theorem FitW.low_page_dry (e8 : r 0x0E = 8) (mv : Moved s q) : q 0xB5 ≤ 1 := by
  have p : s 0xB5 ≤ 1 := by rw [h _ (by decide)]; exact f.page
  have b := page_tall (c := s 0xCE) (m := s 0x416) p
  have n := tall_move (h.dry d.1) ((h _ (by decide)).trans e8) (f.falls h).state (vok_byte (f.falls h).speed) (UInt32.le_trans (by decide) b.1) (UInt32.le_trans b.2 (by decide))
  rw [← show tall q = tall (moveRam s) from tall_congr fun i hi => mv.agree i (by revert i; decide)] at n
  refine page_wide p (fun z => ?_) (fun one => ?_) n
  · rw [h 0xCE (by decide)]; exact f.top ((h _ (by decide)).symm.trans z)
  · have g := f.ground h one
    by_cases z : s 0x1D = 0
    · exact g.floor z
    · exact UInt16.lt_trans (g.air z) (by decide)
theorem FitW.sink_dry (e8 : r 0x0E = 8) (mv : Moved s q) : Sink s q where
  dry := h.dry d.1
  engine := (h _ (by decide)).trans e8
  state := (f.falls h).state
  speed := vok_byte (f.falls h).speed
  move := mv.agree
  page := by rw [h _ (by decide)]; exact f.page
  page' := f.low_page_dry d h e8 mv
end
section
variable (f : FitW r) (d : Fall.Dry r ∧ r 0x74E = 1) (z : r 0x70B = 0) (st : Steered r s) (mv : Moved s q)
include f d z st mv
/-- **His routine**, anywhere on the screen. -/
theorem FitW.ran_dry : Wide.Ran s q := by
  have h := st.same
  obtain ⟨e1, e2, _⟩ := h.dist
  have S : Play.Steer s := ⟨(h _ (by decide)).trans z, by rw [h.edge]; exact f.edge, by rw [h.hc]; exact f.shown, by rw [h _ (by decide)]; exact f.speed, f.falls h⟩
  refine Wide.routine_whole ⟨mv.same, h.dry d.1, fun _ => mv.agree⟩ S (by rw [e2]; exact f.world) (by rw [e2]; exact f.low) fun t => ?_
  rw [h 0x755 (by decide), e1]
  refine f.read.resolve_left fun k => ?_
  rw [st.ticks _ (by decide)] at t
  have ne : r 0x785 ≠ 0 := fun e => by rw [e] at k; exact absurd k (by decide)
  have := Wide.lower_nat ne
  rw [t] at this
  simp only [show (0 : UInt8).toNat = 0 from rfl] at this
  omega
/-- He is moved by at most 640 to either side, and is on the screen then. -/
theorem FitW.moved_dry : placeR r ≤ placeR q + 640 ∧ placeR q ≤ placeR r + 640 := by
  have R := f.ran_dry d z st mv
  have a := R.left; have b := R.right
  rw [st.same.dist.2.2] at a b
  exact ⟨a, b⟩
omit z in
/-- He is at most 4 pixels in the floor, and on his way down there. -/
theorem FitW.soft_dry (e8 : r 0x0E = 8) (one : q 0xB5 = 1) : Soft4 q := by
  have h := st.same
  have k := Strolls.sinks (f.sink_dry d h e8 mv) (f.strolls_dry d h e8) (f.air h) (f.ground h) one
  exact ⟨cat_b5 _ _ k.1, fun y => by
    rw [← (cat_lt (q 0x9F) (q 0x433)).2.2.2]; exact k.2 (by show 0xB000 ≤ cat _ _; rw [(cat_ge _ _).2.2.2.1]; exact y)⟩
end

/-- `Right`, for enemies that end at pixel `G`. -/
structure RightOf (G : Nat) (m : UInt16) (r : Ram) : Prop where
  does : r 0x0E = 8
  stands : Stands r m
  far : G ≤ (at16 (r 0x6D) (r 0x86)).toNat

/-- **He is right of the goombas, with the box of this frame.** -/
theorem FitW.right_dry {G : Nat} (f : FitW r) (d : Fall.Dry r ∧ r 0x74E = 1) (z : r 0x70B = 0) (st : Steered r s) (mv : Moved s q) (bx : Boxed q) (sc : ∀ a ∈ boxed8, e a = q a) (e8 : e 0x0E = 8) (b : By1 q e) (lo : 256 * ((G : Int) + 1) ≤ placeR q) (hi : placeR q < 4194304) : ∃ m, RightOf G m e := by
  have h := st.same
  have R := f.ran_dry d z st mv
  have ed : Stride.edge (hc s) = true := by rw [h.edge]; exact f.edge
  have wo : (hc s).L < 0xFF00 := by rw [h.left]; exact f.world
  have sp : speedOk (s 0x57) = true := by rw [h _ (by decide)]; exact f.speed
  obtain ⟨lock, lr, hm⟩ := Stride.hc_move (h.dry d.1).spring
  have st := Stride.stride_c (hc s) (Stride.speed s) lock lr 0 (Stride.speed_ok sp) ed wo
  simp only at st
  rw [← hm] at st
  obtain ⟨_, st1, _, _⟩ := st
  have eL : (hc (moveRam s)).L = edge16 q := by unfold edge16; rw [mv.agree 0x71A (by decide), mv.agree 0x71C (by decide)]; rfl
  have eR : (hc (moveRam s)).R = at16 (q 0x71B) (q 0x71D) := by rw [mv.agree 0x71B (by decide), mv.agree 0x71D (by decide)]; rfl
  have st1 : at16 (q 0x71B) (q 0x71D) = edge16 q + 255 := by
    unfold Stride.edge at st1
    simp only [Bool.and_eq_true, beq_iff_eq] at st1
    rw [← eR, ← eL]; exact st1.1
  have ee : edge16 e = edge16 q := by unfold edge16; rw [sc 0x71A (by decide), sc 0x71C (by decide)]
  have pq : G + 1 ≤ Push.px q ∧ Push.px q < 16384 := by
    have := (q 0x400).toNat_lt
    rw [px_place] at lo hi; omega
  have nq : (at16 (q 0x6D) (q 0x86)).toNat = Push.px q := px_at q
  have ne : (at16 (e 0x6D) (e 0x86)).toNat = Push.px e := px_at e
  have dq : Wide.dist q = (Push.px q : Int) - (edge16 q).toNat := rfl
  have sh := R.shown
  rw [dq] at sh
  obtain ⟨_, b⟩ := b
  refine ⟨at16 (q 0x6D) (q 0x86), e8, ⟨?_, ?_, ?_, ?_, ?_⟩, by rw [ne]; omega⟩
  · unfold Boxed HisBox at bx; unfold HisBox
    rw [ee, sc 0x4AC (by decide), sc 0x4AE (by decide)]; exact bx
  · rw [ee]
    have l : edge16 q ≤ at16 (q 0x6D) (q 0x86) := UInt16.le_iff_toNat_le.2 (by rw [nq]; omega)
    refine ⟨l, UInt16.le_iff_toNat_le.2 ?_⟩
    rw [UInt16.toNat_sub_of_le _ _ l, nq]; show _ ≤ 239; omega
  · rw [UInt16.le_iff_toNat_le, UInt16.toNat_add, ne, nq, show (1 : UInt16).toNat = 1 from rfl]; omega
  · rw [ee, sc 0x71B (by decide), sc 0x71D (by decide)]; exact st1
  · rw [UInt16.lt_iff_toNat_lt, nq, show (0x4000 : UInt16).toNat = 16384 from rfl]; omega

/-! ## The map -/

/-- The cells of the map by the pole, as 1-1's lemmas ask for them, and that he can be one of theirs. -/
structure Mapped (P : Nat) (r : Ram) : Prop where
  low : Base (Mast.moved P r)
  high : Shaft (Mast.moved P r)
  straight : Straight (Mast.moved P r)
  size : r 0x754 ≤ 1
  live : r 0x716 = 0

theorem Mapped.of_planted (two : 2 ≤ P) (lt : 16 * P < 65536) (h : Planted P r) (size : r 0x754 ≤ 1) (live : r 0x716 = 0) : Mapped P r :=
  ⟨planted_base two lt h, planted_shaft two lt h, planted_straight two lt h, size, live⟩

/-- `FitE` for any pole, without `gap`. -/
structure FitA (P : Nat) (r : Ram) : Prop extends FitW r where
  map : 4096 * (P : Int) - 8832 ≤ placeR r → Mapped P r

/-- The cells by the pole are as they were. -/
def MapKept (P : Nat) (r q : Ram) : Prop := ∀ a, footing a = true ∨ shaft a = true → q (back (shift P) a) = r (back (shift P) a)
theorem MapKept.eq (h : MapKept P r q) {a : UInt16} (ha : footing a = true ∨ shaft a = true) : Mast.moved P q a = Mast.moved P r a := by
  unfold Mast.moved; rw [slide_in (buffer_of ha), slide_in (buffer_of ha)]; exact h a ha

/-- By the pole's columns, on the screen. -/
def PostAt (P : Nat) (q : Ram) : Prop := (4096 * (P : Int) - 8192 ≤ placeR q ∧ placeR q < 4096 * (P : Int) + 4864) ∧ q 0xB5 = 1

theorem px_moved (lt : 16 * P < 65536) (r : Ram) : Push.px (Mast.moved P r) = (Push.px r + 3168 + 65536 - 16 * P) % 65536 := by
  have t : (Mast.shift P).toNat = (3168 + 65536 - 16 * P) % 65536 := by
    unfold Mast.shift; rw [UInt16.toNat_sub, show (0xC60 : UInt16).toNat = 3168 from rfl]
    show (65536 - (16 * P) % 65536 + 3168) % 65536 = _
    rw [Nat.mod_eq_of_lt lt]; congr 1; omega
  rw [px_word, px_word r]
  unfold Mast.moved
  rw [slide_page, slide_x, word_split, UInt16.toNat_add, t]; omega
/-- **The collision moves him by a pixel at most** (`hit_by1`), at any pole. -/
theorem collided_by1 (lt : P ≤ 1000) (n : Smb.Level.Surface.Ready (Mast.moved P q) ∨ Smb.Level.Surface.Above (Mast.moved P q)) (si : SiteAt P q) (so : Soft4 (Mast.moved P q)) (lo : 4096 * (P : Int) - 8192 ≤ placeR q)
    (hi : placeR q < 4096 * (P : Int) + 4864) (one : 1 ≤ Push.px q) : By1 q (collided q) := by
  have b := hit_by1 si so
  rw [moved_collided n] at b
  obtain ⟨b0, b⟩ := b
  rw [moved_stays (by decide), moved_stays (by decide)] at b0
  refine ⟨b0, ?_⟩
  rw [px_moved (by omega), px_moved (by omega)] at b
  have k := px_place q
  have := (q 0x400).toNat_lt
  have u : Push.px (collided q) < 65536 := by rw [px_word]; exact UInt16.toNat_lt _
  omega

/-! ## The pieces of a frame -/

/-- `Here`, in any area. -/
structure HereA (A : Area) (pc : UInt16) (s : UInt8) (c : Plan.Core) : Prop where
  here : At pc s c
  flags : c.p.regs.p &&& 0x3C = 0x24
  mem : A.Mem c.p.ram

/-- `Strides`, in any area: behind his movement, before the collision. -/
structure Arrives (A : Area) (P : Nat) (kept : List UInt16) (r s : Ram) (c : Plan.Core) : Prop where
  here : HereA A 0xB15A 0xF7 c
  stack : Has stackC c.p.ram
  steer : Has stSteer c.p.ram
  steered : Steered r s
  moved : Moved s c.p.ram
  box : Boxed c.p.ram
  base : ∀ a ∈ saved, c.p.ram a = r a
  held : ∀ a ∈ kept, c.p.ram a = r a
  map : MapKept P r c.p.ram
  falls : Fall.Falls c.p.ram
  turn : c.p.ram 0x09 = r 0x09 + 1
  free : c.p.ram 0x747 = 0

/-- **What is checked against the ROM in the area.** -/
structure Halves (A : Area) (P G : Nat) (Foes Start : Ram → Prop) (kept : List UInt16) : Prop where
  limits : A.limitsOk = true
  ctrl : (gAt A.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true
  dry : ∀ r, A.Mem r → Fall.Dry r ∧ r 0x74E = 1
  same : ∀ r r', Foes r → (∀ a ∈ kept, r' a = r a) → Foes r'
  out : ∀ a ∈ kept, a ∈ foes ∧ a < 0x800 ∧ inRanges skyW a = false
  /-- From the start of the frame to the collision, or a paused frame (`stride_wide`). -/
  first : ∀ c, At 0x808F 0xFC c → c.p.regs.p &&& 0x3C = 0x24 → (c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) → A.Mem c.p.ram → FitW c.p.ram → c.p.ram 0x0E = 8 → c.p.ram 0x70B = 0 → c.p.ram 0x747 = 0 →
    Thru A.spec [] c fun c' => A.Ran (fun _ r' => r' 0x0E = 8) c.p.ram c' ∨ ∃ s, Arrives A P kept c.p.ram s c'
  /-- The collision by the pole (`the_hit`). -/
  hit : ∀ c, HereA A 0xB15A 0xF7 c → Has stackC c.p.ram → SiteAt P c.p.ram → Soft4 c.p.ram →
    Thru A.spec V c fun c' => HereA A 0xB15D 0xF7 c' ∧ Has backC c'.p.ram ∧ Hit c.p.ram c'.p.ram ∧ ∀ a, a < 0x800 → inRanges hitRanges a = false → c'.p.ram a = c.p.ram a
  /-- From there to the enemies (`from_collision_time`). -/
  back : ∀ c, HereA A 0xB15D 0xF7 c → Has backC c.p.ram →
    Thru A.spec V c fun c' => HereA A 0xAEF6 0xF9 c' ∧ Has bodyC c'.p.ram ∧ (∀ a ∈ all, c'.p.ram a = c.p.ram a) ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a
  /-- The collision above the screen (`sky_run`). -/
  sky : ∀ c, HereA A 0xB15A 0xF7 c → Has skyC c.p.ram → Thru A.spec V c fun d => HereA A 0xAEF6 0xF9 d ∧ ∀ a < 0x800, inRanges skyW a = false → d.p.ram a = c.p.ram a
  /-- The enemies, and to the end of the frame (`half_path`). -/
  half : ∀ c m, HereA A 0xAEF6 0xF9 c → Has bodyC c.p.ram → Foes c.p.ram → RightOf G m c.p.ram → Thru A.spec V c (A.Ran NotOn c.p.ram)
  /-- Left of the pole's columns nothing takes hold of him (`short_side`, `short_end`). -/
  off : ∀ r s c, Arrives A P kept r s c → Start r → Foes r → c.p.ram 0x0E = 8 → 256 * ((G : Int) + 1) ≤ placeR c.p.ram → placeR c.p.ram < 4096 * (P : Int) - 8192 → c.p.ram 0xB5 = 1 →
    Thru A.spec V c (A.Ran NotOn r)

/-! ## The frame -/

section
variable (K : Halves A P G Foes Start kept)
include K

/-- `late_tick`, in any area. -/
theorem tick_at {R : Ram → Ram → Prop} (he : Entry A.Between c)
    (body : ∀ d : Plan.Core, At 0x808F 0xFC d → d.p.regs.p &&& 0x3C = 0x24 → d.p.ram = c.p.ram → Thru A.spec [] d (A.Ran R d.p.ram)) :
    Safe A.spec c ∧ ∀ m c', Tick A.spec c m c' → m = 1 ∧ Entry (fun r => A.Between r ∧ R c.p.ram r) c' := by
  have quiet : A.spec.out c.p.ram = false := he.ram.mem.quiet K.limits
  have hfl : c.p.regs.p &&& 0x3C = 0x24 := he.flags.trans (saved_flags _ he.frame.saved.1 he.ram.decimal)
  refine handler_of (r₀ := c.p.ram) quiet (fun {δ} _ t ht head => ?_) { he with ram := rfl }
  subst ht
  have pre := EntryPrologue.«prefix» (I := fun _ => True) (r := t.p.ram) t he.code he.pc he.sp he.bad he.i he.frame.ctrl
    (fun _ _ => rfl) trivial
  have q5 : Flags.Q (Mach.run 5 t) := prologue_flags t he.code pre hfl
  have ram5 : (Mach.run 5 t).core.p.ram = t.core.p.ram := pre.ram 5 (Nat.le_refl _)
  have body := body (Mach.run 5 t).core head.here q5 ram5
  rw [ram5] at body
  intro j hcl
  rcases body δ (Mach.run 5 t) rfl j hcl with stop | ⟨m, hm, s, d⟩
  · exact Or.inl stop
  · refine Or.inr ⟨m, hm, s, d.here, ⟨⟨d.mem, d.two, by rw [d.same _ (by decide)]; exact he.ram.decimal⟩, d.rel⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [d.same _ (by decide)]; exact he.frame.saved.1
    · rw [d.same _ (by decide)]; exact he.frame.saved.2.1
    · rw [d.same _ (by decide)]; exact he.frame.saved.2.2
    · have := VS.sub_sound K.ctrl (d.mem.glob 0x778)
      simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at this
      obtain ⟨i, hi, e⟩ := this
      rw [← e, UInt8.lt_iff_toNat_lt]
      simp; omega

omit K in
theorem Arrives.eight (x : Arrives A P kept r s c) : c.p.ram 0x0E = 8 := by simpa [VS.mem] using x.steer (0x0E, .set [8]) (by simp [stSteer])

/-- **At the pole's columns the collision is the one that is known.** -/
theorem Arrives.site (x : Arrives A P kept r s c) (lt : P ≤ 1000) (f : FitA P r) (m : A.Mem r) (z : r 0x70B = 0) (e8 : r 0x0E = 8) (p : PostAt P c.p.ram) :
    SiteAt P c.p.ram ∧ Soft4 c.p.ram ∧ Straight (Mast.moved P c.p.ram) := by
  have d := K.dry r m
  obtain ⟨m1, m2⟩ := f.moved_dry d z x.steered x.moved
  obtain ⟨⟨p1, p2⟩, one⟩ := p
  have g := f.map (by omega)
  have px := px_place c.p.ram
  have := (c.p.ram 0x400).toNat_lt
  obtain ⟨pg, xx⟩ := page_moved (P := P) (r := c.p.ram) (by omega) (by omega) (by omega)
  have h := x.steered.same
  have k (a : UInt16) (o : a < 0x800 ∧ inRanges moveRanges a = false) (i : a ∈ cells) : c.p.ram a = r a := (x.moved.same a o.1 o.2).trans (h a i)
  have sz : c.p.ram 0x754 = r 0x754 := k _ (by decide) (by decide)
  have cr : c.p.ram 0x714 = 0 ∨ c.p.ram 0x754 = 0 := by
    have two : r 0x754 = 0 ∨ r 0x754 = 1 := by have := g.size; bv_decide
    rcases two with t | t
    · exact .inr (sz.trans t)
    · exact .inl ((x.moved.agree _ (by decide)).trans (move_crouch s ((h _ (by decide)).trans t)))
  refine ⟨⟨fun a ha => (x.map.eq (.inl ha)).trans (g.low a ha), fun a ha => by rw [x.map.eq (.inr ha)]; exact g.high a ha, pg,
    UInt8.le_iff_toNat_le.2 (by rw [xx]; show 64 ≤ _; omega), UInt8.lt_iff_toNat_lt.2 (by rw [xx]; show _ < 115; omega),
    (moved_stays (by decide)).trans ((k _ (by decide) (by decide)).trans d.1.spring), by rw [moved_stays (i := 0x754) (by decide), sz]; exact g.size,
    by rw [moved_stays (i := 0x714) (by decide), moved_stays (i := 0x754) (by decide)]; exact cr, (moved_stays (by decide)).trans ((k _ (by decide) (by decide)).trans d.1.swim),
    (moved_stays (by decide)).trans one, (moved_stays (by decide)).trans ((k _ (by decide) (by decide)).trans g.live), (moved_stays (by decide)).trans x.eight⟩,
    f.soft_dry d x.steered x.moved e8 one, fun a ha n => by rw [x.map.eq (.inr ha)]; exact g.straight a ha n⟩

/-- At the enemies, and he goes on. -/
structure AtA (A : Area) (G : Nat) (Foes : Ram → Prop) (r : Ram) (c : Plan.Core) : Prop where
  here : HereA A 0xAEF6 0xF9 c
  body : Has bodyC c.p.ram
  saved : ∀ a ∈ saved, c.p.ram a = r a
  foes : Foes c.p.ram
  right : ∃ m, RightOf G m c.p.ram

theorem AtA.ends (x : AtA A G Foes r c) : Thru A.spec V c (A.Ran NotOn r) := by
  obtain ⟨m, g⟩ := x.right
  exact (K.half c m x.here x.body x.foes g).mono fun c2 R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (x.saved i hi), R.rel⟩

omit K in
theorem saved_free : ∀ a ∈ saved, a < 0x800 ∧ inRanges hitRanges a = false := by decide
omit K in
theorem foes_free : ∀ i ∈ foes, i < 0x800 ∧ inRanges hitRanges i = false := by
  have : (foes.all fun a => decide (a < 0x800) && !inRanges hitRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha

/-- **By the pole, but too far left for it**: he goes on (`edge_post_off`). -/
theorem Arrives.post_off (x : Arrives A P kept r s c) (n0 : P % 16 ≠ 0) (lt : P ≤ 1000) (f : FitA P r) (m : A.Mem r) (z : r 0x70B = 0) (r8 : r 0x0E = 8) (H : Foes r)
    (lo : 256 * ((G : Int) + 1) + 640 ≤ placeR r) (hi : placeR r < 4096 * (P : Int) - 3200) (p : PostAt P c.p.ram) : Thru A.spec [] c (AtA A G Foes r) := by
  have d := K.dry r m
  obtain ⟨m1, m2⟩ := f.moved_dry d z x.steered x.moved
  obtain ⟨si, so, str⟩ := x.site K lt f m z r8 p
  refine (Thru.drop (K.hit c x.here x.stack si so)).bind fun c3 ⟨h3, k3, hit, hm⟩ => (Thru.drop (K.back c3 h3 k3)).mono fun c4 ⟨h4, b, a4, s4⟩ => ?_
  have kc (i : UInt16) (hi : i ∈ cells) : c4.p.ram i = c3.p.ram i := a4 i (all_cell hi)
  suffices R : ∃ m, RightOf G m c4.p.ram from
    ⟨h4, b, fun i hi => (s4 i hi).trans ((hm i (saved_free i hi).1 (saved_free i hi).2).trans (x.base i hi)), K.same _ _ H fun i hi => by
      have k := (K.out i hi).1
      rw [a4 i (all_cell (foe_cell k)), hm i (foes_free i k).1 (foes_free i k).2, x.held i hi], R⟩
  have near := near_soft_at si so
  cases hit with
  | free off cc =>
    have st (i : UInt16) (hi : i ∈ cells) (o : bgcOut i = false) : c4.p.ram i = collided c.p.ram i := (kc i hi).trans (cc i o)
    have e8 : c4.p.ram 0x0E = 8 := (st _ (by decide) (by decide)).trans ((collided_other c.p.ram (by decide) (by decide) (by decide)).trans x.eight)
    have b1 : By1 c.p.ram c4.p.ram := by
      have b1 := collided_by1 lt near si (soft_at so) p.1.1 p.1.2 (by have := px_place c.p.ram; have := (c.p.ram 0x400).toNat_lt; omega)
      unfold By1 Push.px at b1 ⊢
      rw [st 0x400 (by decide) (by decide), st 0x6D (by decide) (by decide), st 0x86 (by decide) (by decide)]; exact b1
    have sc : ∀ i ∈ boxed8, c4.p.ram i = c.p.ram i := fun i hi => (a4 i (all_cell (by revert i; decide))).trans
      ((by revert i; decide : ∀ i ∈ boxed8, i < 0x800 ∧ inRanges hitRanges i = false) i hi |> fun o => hm i o.1 o.2)
    exact f.right_dry d z x.steered x.moved x.box sc e8 b1 (by omega) (by omega)
  | pole on _ =>
    exfalso
    have a := (from_at (near.imp_right fun a => ⟨a, str⟩) on n0 (by omega)).1
    have px := px_place c.p.ram
    omega

omit K in
theorem sky_free : ((bodyC.map fun d : UInt16 × VS => d.1) ++ saved ++ boxed8 ++ [0x0E, 0x6D, 0x86, 0x400]).all (fun a => decide (a < 0x800) && !inRanges skyW a) = true := by native_decide

/-- **Above the screen** (`edge_sky_off`). -/
theorem Arrives.sky_off (x : Arrives A P kept r s c) (f : FitW r) (m : A.Mem r) (z : r 0x70B = 0) (H : Foes r) (lo : 256 * ((G : Int) + 1) + 640 ≤ placeR r) (hi : placeR r < 4193664)
    (zero : c.p.ram 0xB5 = 0) : Thru A.spec V c (AtA A G Foes r) := by
  have b := behind_of x.stack x.steer
  have kc : Has skyC c.p.ram := fun d hd => by
    simp only [skyC, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simp [VS.mem, zero]
    · exact b _ (by simp [Falling.behindC, Falling.homeC])
    · exact b _ (by simp [Falling.behindC, Falling.homeC])
  refine (K.sky c x.here kc).mono fun d ⟨h', s'⟩ => ?_
  have e := clear_of s' sky_free
  have b1 : By1 c.p.ram d.p.ram := By1.still fun a ha => e a (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl <;> simp)
  have mo := f.moved_dry (K.dry r m) z x.steered x.moved
  refine ⟨h', fun (y : UInt16 × VS) hy => ?_, fun a ha => (e a (by simp [ha])).trans (x.base a ha), K.same _ _ H fun a ha => (s' a (K.out a ha).2.1 (K.out a ha).2.2).trans (x.held a ha),
    f.right_dry (K.dry r m) z x.steered x.moved x.box (fun a ha => e a (by simp [ha])) ((e _ (by simp)).trans x.eight) b1 (by omega) (by omega)⟩
  rw [e y.1 (by simp only [List.mem_append]; exact .inl (.inl (.inl (List.mem_map_of_mem hy))))]
  exact b y (by simp only [Falling.behindC, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr hy))))

/-- **Left of pixel `16 P` − 12.5 nobody takes the pole** (`edge_off`). -/
theorem edge_off_at {c' : Plan.Core} {k : Nat} (n0 : P % 16 ≠ 0) (lt : P ≤ 1000) (E : Entry A.Between c) (play : c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0) (w : Start c.p.ram)
    (f : FitA P c.p.ram) (H : Foes c.p.ram) (lo : 256 * ((G : Int) + 1) + 640 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 4096 * (P : Int) - 3200) (t : Tick A.spec c k c') :
    ¬ (c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) := by
  have m := E.ram.mem
  obtain ⟨e8, z7, z⟩ := play
  refine ((tick_at K (R := NotOn) E fun d h' hf e => ?_).2 k c' t).2.ram.2
  have two := E.ram.two
  rw [← e] at m f H e8 z7 z lo hi w two
  refine (K.first d h' hf two m f.toFitW e8 z z7).bind fun c1 k => ?_
  rcases k with k | ⟨s, x⟩
  · exact Thru.here k.here.bad (k.mem.quiet K.limits) ⟨k.here, k.flags, k.mem, k.two, k.same, .of_ne (by rw [k.rel]; decide)⟩
  have wh := f.moved_dry (K.dry _ m) z x.steered x.moved
  by_cases zero : c1.p.ram 0xB5 = 0
  · exact Thru.drop ((x.sky_off K f.toFitW m z H lo (by omega) zero).bind fun c2 M => M.ends K)
  have one := (byte_two (f.low_page_dry (K.dry _ m) x.steered.same e8 x.moved)).resolve_left zero
  rcases (by omega : placeR c1.p.ram < 4096 * (P : Int) - 8192 ∨ 4096 * (P : Int) - 8192 ≤ placeR c1.p.ram) with l | l
  · exact Thru.drop (K.off _ s c1 x w H x.eight (by omega) l one)
  · exact (x.post_off K n0 lt f m z e8 H lo hi ⟨⟨l, by omega⟩, one⟩).bind fun c2 M => Thru.drop (M.ends K)

/-- **In front of a grab he is at pixel `16 P` − 12.5 or further** (`edge_reach`). -/
theorem edge_reach_at {c' : Plan.Core} {k : Nat} (n0 : P % 16 ≠ 0) (lt : P ≤ 1000) (E : Entry A.Between c) (play : c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0) (w : Start c.p.ram)
    (f : FitA P c.p.ram) (H : Foes c.p.ram) (lo : 256 * ((G : Int) + 1) + 640 ≤ placeR c.p.ram) (t : Tick A.spec c k c') (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) :
    4096 * (P : Int) - 3200 ≤ placeR c.p.ram :=
  Int.not_lt.1 fun hi => edge_off_at K n0 lt E play w f H lo hi t on
end

/-! ## 1-1 -/

section
variable {n : Nat}

theorem moved_one (r : Ram) : Mast.moved 198 r = r := by unfold Mast.moved; rw [show Mast.shift 198 = 0 by decide, slide_zero]
theorem map_free : ((List.range 0x800).all fun a => !(footing a.toUInt16 || shaft a.toUInt16) || (cells.contains a.toUInt16 && !inRanges moveRanges a.toUInt16 && back 0 a.toUInt16 == a.toUInt16)) = true := by native_decide
theorem map_one (x : Strides r s c) : MapKept 198 r c.p.ram := fun a ha => by
  have l : a < 0x800 := UInt16.lt_iff_toNat_lt.2 (small_of ha)
  have t := List.all_eq_true.1 map_free a.toNat (List.mem_range.2 (small_of ha))
  rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, show (footing a || shaft a) = true by rcases ha with h | h <;> rw [h] <;> simp] at t
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem, beq_iff_eq] at t
  rw [show Mast.shift 198 = 0 by decide, t.2]
  exact (x.moved.same a l t.1.2).trans (x.steered.same a t.1.1)
theorem kept_free : (allKept.held.all fun a => foes.contains a && decide (a < 0x800) && !inRanges skyW a) = true := by native_decide

/-- **The area `late`, with 1-1's pole and its two goombas.** -/
theorem late_halves (hn : n ≤ 401) : Halves late 198 3006 (Herd n n) Rested allKept.held where
  limits := late_limits
  ctrl := late_low
  dry _ m := mem_dry m
  same _ _ H e := H.same e
  out a ha := by simpa [and_assoc] using List.all_eq_true.1 kept_free a ha
  first c h hf h2 m f e8 z z7 := (stride_wide rest_follows h hf h2 m f e8 z z7).mono fun c' k => by
    rcases k with ⟨k, _⟩ | ⟨s, x, _⟩
    · exact .inl ⟨k.here, k.flags, k.mem, k.two, k.saved, (k.same _ (all_cell (by decide))).trans e8⟩
    · exact .inr ⟨s, ⟨x.here.here, x.here.flags, x.here.mem⟩, x.stack, x.steer, x.steered, x.moved, x.box, x.base, x.held, map_one x, x.falls, x.turn, x.free⟩
  hit c h k si so := by
    unfold SiteAt at si; rw [moved_one] at si
    exact (the_hit ⟨h.here, h.flags, h.mem, rfl⟩ k si so).mono fun _ ⟨a, b, d, e⟩ => ⟨⟨a.here, a.flags, a.mem⟩, b, d, e⟩
  back c h k := (from_collision_time ⟨h.here, h.flags, h.mem, rfl⟩ k).mono fun _ ⟨a, b, d, e, _⟩ => ⟨⟨a.here, a.flags, a.mem⟩, b, d, e⟩
  sky c h k := (sky_run ⟨h.here, h.flags, h.mem, rfl⟩ k).mono fun _ ⟨a, b, _⟩ => ⟨⟨a.here, a.flags, a.mem⟩, b⟩
  half c m h b H g := (Hits.half_path hn hn ⟨h.here, h.flags, h.mem, rfl⟩ b H ⟨g.does, g.stands, g.far⟩).mono fun c2 R => ⟨R.here, R.flags, R.mem, R.two, R.same, by
    rcases R.rel.2.2 with o | ⟨e, _⟩
    · unfold Hits.Out at o
      exact .of_ne ⟨fun e => by rw [e] at o; exact absurd o (by decide), fun e => by rw [e] at o; exact absurd o (by decide)⟩
    · exact .of_ne (by rw [e]; decide)⟩
  off r s c x w H e8 lo hi one := by
    have h : Here 0xB15A 0xF7 .top c := ⟨x.here.here, x.here.flags, x.here.mem, rfl⟩
    have y : Strides r s c := { here := h, stack := x.stack, steer := x.steer, steered := x.steered, moved := x.moved, box := x.box, base := x.base, held := x.held, falls := x.falls, turn := x.turn, free := x.free }
    have sh : Short c.p.ram := ⟨by omega, by omega⟩
    exact (Thru.both (y.short_side hn w H sh) (short_end h x.stack x.steer x.falls.state sh) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ k => k.1)).mono
      fun _ ⟨R, _, o⟩ => ⟨R.here, R.flags, R.mem, R.two, R.same, .of_ne o.ne⟩

/-- **`edge_reach`, from the theorem for any pole**: the same statement (770432 is pixel 3009.5, 802176 pixel 3133.5, 807808 pixel 3155.5). -/
theorem edge_reach_one {c c' : Plan.Core} {k : Nat} (hn : n ≤ 401) (E : Entry late.Between c) (play : c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0) (w : Rested c.p.ram)
    (f : FitE c.p.ram) (H : Herd n n c.p.ram) (V : 802176 ≤ placeR c.p.ram → Straight c.p.ram) (lo : 770432 ≤ placeR c.p.ram) (t : Tick oneOne c k c') (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) :
    807808 ≤ placeR c.p.ram :=
  edge_reach_at (late_halves hn) (by decide) (by decide) E play w
    { f.toFitW with map := fun g => have g : 802176 ≤ placeR c.p.ram := by omega
                                   ⟨by rw [moved_one]; exact (f.map g).low, by rw [moved_one]; exact (f.map g).high, by rw [moved_one]; exact V g, (f.map g).size, (f.map g).live⟩ }
    H (by omega) (by rw [late_spec]; exact t) on

theorem same_as : @edge_reach_one = @edge_reach := rfl
end

#print axioms late_halves
#print axioms edge_reach_one
#print axioms edge_reach_at
end Smb.Level.Surface.Steer
