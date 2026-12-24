import Smb.Level.Surface.SweepRun
import Smb.Level.Surface.SweepEdge
import Smb.Level.Surface.SweepPlaySoon
import Smb.Level.Surface.SweepPlayLast
import Smb.Level.Surface.SweepMoveSoon
import Smb.Level.Surface.SweepMoveLast
import Smb.Level.Surface.SweepLieSoon
import Smb.Level.Surface.SweepLieLast
import Smb.Level.Surface.StairsAt

/-!
# Row 7 of the columns 200 to 203 is empty once it is drawn: carried from the exit pipe to the pole

* `Laid.swept`: a tick from normal control, or while he is hurt, keeps `Swept` if no tile waits (`NoTile`) and the screen's edge is at pixel 2845 or further.
* `Swepts`: `Swept`, or the edge is left of pixel 2848 (column 200 is not drawn), or he is too late (`Blocks.Far`). `swept_carried`: it is carried beside any class that has `Blocks.Tiled`.
-/
namespace Smb.Level.Surface.Sweep
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Bed Void Stride
open Smb.Bound.SpeedLink (HC hc)
open Tend (lastCall)
open Bounce (NoTile)
open Common (Path Sick Leapt Raised Carried)

variable {A : Area} {K : Ways A} {r x y : Ram} {c c' : Plan.Core} {n q B : Nat}

/-! ## The checks together -/

set_option maxRecDepth 100000 in
theorem soon_start : startOk soonV = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_start : startOk lastV = true := by native_decide
set_option maxRecDepth 100000 in
theorem soon_gate : soonV.gateOk nearHints firsts = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_gate : lastV.gateOk nearHints firsts = true := by native_decide

/-- `Ways.Checks` with the four cells. -/
structure Checks (K : Ways A) : Prop where
  spec : A.spec = oneOne
  void : ∀ {r}, A.Mem r → void.Mem r
  ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!
  start : startOk A = true
  gate : ∃ h, A.gateOk h firsts = true
  plays : ∃ h, half A h K.plays poised st8 = true
  moves : ∃ h, half A h K.moves poised (stSmart 0) = true
  sizes : ∃ h, half A h K.sizes poised (stSmart 1) = true
  lies : ∃ h, (Ways.lain.all fun d => half A h K.lies waiting (stLull d)) = true
theorem soon_checks : Checks soonP := ⟨soon_lim_spec, soonV_void, soon_ext, soon_start, ⟨_, soon_gate⟩, ⟨_, soon_plays⟩, ⟨_, soon_moves⟩, ⟨_, soon_sizes⟩, ⟨_, soon_lies⟩⟩
theorem last_checks : Checks lastK := ⟨last_lim_spec, lastV_void, last_ext, last_start, ⟨_, last_gate⟩, ⟨_, last_plays⟩, ⟨_, last_moves⟩, ⟨_, last_sizes⟩, ⟨_, last_lies⟩⟩

theorem within_firsts : (((with_ poised).cells ++ (st8 ++ quiet).map (·.1)).all firsts.contains && ((with_ poised).cells ++ (stSmart 0 ++ quiet).map (·.1)).all firsts.contains &&
    ((with_ poised).cells ++ (stSmart 1 ++ quiet).map (·.1)).all firsts.contains && Ways.lain.all fun d => ((with_ waiting).cells ++ (stLull d ++ quiet).map (·.1)).all firsts.contains) = true := by native_decide

/-! ## What the stations write -/

theorem all_out : ∀ a ∈ sweeps.all, a < 0x800 ∧ inRanges moveRanges a = false ∧ a ≠ 9 ∧ a ≠ 0x747 := by
  have : (sweeps.all.all fun a => decide (a < 0x800) && !inRanges moveRanges a && a != 9 && a != 0x747) = true := by native_decide
  intro a ha; simpa [and_assoc] using List.all_eq_true.1 this a ha
theorem same_step (h : Play.Stepped x y) : sweeps.Same x y := .of fun a ha => h.same a (all_out a ha).1 (all_out a ha).2.1
theorem same_size (h : Sizing x y) : sweeps.Same x y := .of fun a ha => h.same a (all_out a ha).1 (all_out a ha).2.1
theorem same_tick (h : Tocked x y) : sweeps.Same x y := .of fun a ha => h.2.2.2 a (all_out a ha).2.2.2 (all_out a ha).2.2.1
theorem same_inc (h : Counted x y) : sweeps.Same x y := .of fun a ha => h.2 a (all_out a ha).2.2.1
theorem same_eq (h : y = x) : sweeps.Same x y := .of fun _ _ => by rw [h]

theorem three_same {J1 J2 : Joint A} (h1 : ∀ x y, J1.eff x y → sweeps.Same x y) (h2 : ∀ x y, J2.eff x y → sweeps.Same x y) :
    ∀ j ∈ ([(.must, pauseJoint A K.lim, poised), (.gate, J1, poised), (.each, J2, Void.way)] : List (Station A)), ∀ x y, j.2.1.eff x y → sweeps.Same x y := by
  intro j hj x y ef
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact same_eq ef
  · exact h1 _ _ ef
  · exact h2 _ _ ef
theorem lies_same : ∀ j ∈ K.lies, ∀ x y, j.2.1.eff x y → sweeps.Same x y := by
  intro j hj x y ef
  simp only [Ways.lies, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · exact same_eq ef
  · exact same_tick ef

/-! ## No tile waits -/

theorem states_told : ([(8, 0x26), (9, 0x27)] : List (Nat × UInt16)).all (fun p => (void.rels[p.1]!).rows.all fun row => Map.tells row (p.2, .set [0, 1, 2, 0x11, 0x12])) = true := by native_decide
theorem quiet_of (V : Voided r) (N : NoTile r) : Map.Known quiet r := by
  have a := N.cells 0
  have b := N.cells 1
  have go {k : Nat} {i : UInt16} (hk : (k, i) ∈ ([(8, 0x26), (9, 0x27)] : List (Nat × UInt16))) (s : Slot k r) (n : ¬ (r i = 1 ∨ r i = 0x11)) : (VS.set [0, 2, 0x12]).mem (r i) = true := by
    obtain ⟨row, hr, m⟩ := s
    have u := Map.tells_mem (List.all_eq_true.1 (List.all_eq_true.1 states_told _ hk) row hr) m
    simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at u ⊢
    rcases u with u | u | u | u | u
    · exact .inl u
    · exact absurd (.inl u) n
    · exact .inr (.inl u)
    · exact absurd (.inr u) n
    · exact .inr (.inr u)
  intro d hd
  simp only [quiet, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact go (k := 8) (by simp) V.zero a.1
  · exact go (k := 9) (by simp) V.one b.1
  · have : r 0x3EC = 0 := a.2
    simp [VS.mem, this]
  · have : r 0x3ED = 0 := b.2
    simp [VS.mem, this]

/-! ## Where he is behind his routine -/

theorem in_places (lo : 2844 * 256 ≤ placeR y) (hi : placeR y < 3175 * 256) : ∃ l ∈ bandsOf places, ∀ d ∈ l, d.2.mem (y d.1) = true := by
  have h1 := (y 0x86).toNat_lt
  have h2 := (y 0x400).toNat_lt
  unfold placeR at lo hi
  have key (p a b : UInt8) (hb : (p, a, b) ∈ places) (e : (y 0x6D).toNat = p.toNat) (l1 : a.toNat ≤ (y 0x86).toNat) (l2 : (y 0x86).toNat ≤ b.toNat) :
      ∃ l ∈ bandsOf places, ∀ d ∈ l, d.2.mem (y d.1) = true := by
    refine ⟨_, List.mem_map.2 ⟨_, hb, rfl⟩, fun d hd => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · have : y 0x6D = p := UInt8.toNat_inj.1 e
      simp [VS.mem, this]
    · exact mem_bytes.2 (within_iff.2 ⟨l1, l2⟩)
  by_cases p : (y 0x6D).toNat = 11
  · by_cases q : (y 0x86).toNat ≤ 0xDF
    · exact key 0xB 0x1C 0xDF (by simp [places]) p (show 28 ≤ _ by omega) q
    · exact key 0xB 0xE0 0xFF (by simp [places]) p (show 224 ≤ _ by omega) (show _ ≤ 255 by omega)
  · exact key 0xC 0 0x66 (by simp [places]) (show _ = 12 by omega) (Nat.zero_le _) (show _ ≤ 102 by omega)

/-- He is on the screen, whose edge is at pixel 2845 or further. -/
theorem right_of (g : Hale y) {b l : Nat} (T : Truck False Open.openLast.listEnd b 2845 l y) (hl : l < 0xF000) (hi : pace y ≤ 812416) : ∃ l ∈ bandsOf places, ∀ d ∈ l, d.2.mem (y d.1) = true := by
  have s1 := T.low
  have s2 := T.high
  have w : Scroll.screen y < 0xFF00 := by omega
  have a := (shown_right g.firm.shown (by omega) w).1
  have q := place_of_pace g.firm.shown (T.world (by omega)) (n := 3174) (by omega) (by decide)
  have e := place_split y
  have sub := (y 0x400).toNat_lt
  have b := (shown_right g.firm.shown (by omega) w).2
  exact in_places (y := y) (by unfold placeR; omega) (by unfold placeR; omega)

theorem right_step (g : Hale x) (z : x 0x70B = 0) (n : x 0x0E ≠ 0x0B) (lo : 2845 ≤ Scroll.screen x) (top : Scroll.screen x ≤ 3155) (hi : pace x ≤ 811648) (st : Play.Stepped x y) :
    ∃ l ∈ bandsOf places, ∀ d ∈ l, d.2.mem (y d.1) = true := by
  obtain ⟨g, p, T⟩ := moved_numbers (A := Open.openLast) (w := False) (b := 0) (s := 2845) (l := Scroll.screen x) g z n ⟨False.elim, False.elim, lo, Nat.le_refl _⟩ (by omega) st (moving_near (ex := []) (.refl _ y)) (.inl rfl)
  exact right_of g T (by omega) (by omega)
theorem right_size (g : Hale x) (lo : 2845 ≤ Scroll.screen x) (top : Scroll.screen x ≤ 3155) (hi : pace x ≤ 811648) (st : Sizing x y) :
    ∃ l ∈ bandsOf places, ∀ d ∈ l, d.2.mem (y d.1) = true := by
  obtain ⟨g, p, T⟩ := sized_numbers (A := Open.openLast) (w := False) (b := 0) (s := 2845) (l := Scroll.screen x) g ⟨False.elim, False.elim, lo, Nat.le_refl _⟩ (by omega) st (moving_near (ex := []) (.refl _ y)) (.inl rfl)
  exact right_of g T (by omega) (by omega)

/-! ## One frame -/

/-- **One frame in one area** (`Ways.Checks.tick`). -/
theorem Checks.tick (C : Checks K) (he : Entry last.Between c) (mm : A.Mem c.p.ram) (T : Bed.Tail c.p.ram) (Q : Map.Known quiet c.p.ram)
    (mode : (c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0 ∧ Promised Bed.heights c.p.ram ∧ Promised K.bands c.p.ram) ∨ (Aching c.p.ram ∧
      (c.p.ram 0x70B = 0 → Awaits Play.Stepped Bed.heights c.p.ram ∧ ∀ x y, Play.Ready c.p.ram x → Play.Stepped x y → ∃ l ∈ K.bands, ∀ d ∈ l, d.2.mem (y d.1) = true) ∧
      (c.p.ram 0x70B = 1 → Awaits Sizing Rest.stands c.p.ram ∧ ∀ x y, Play.Ready c.p.ram x → Sizing x y → ∃ l ∈ K.bands, ∀ d ∈ l, d.2.mem (y d.1) = true))) :
    ∀ k c', Tick oneOne c k c' → k = 1 ∧ Keeps c.p.ram c'.p.ram := by
  have w := within_firsts
  simp only [Bool.and_eq_true] at w
  obtain ⟨⟨⟨w8, w0⟩, w1⟩, wl⟩ := w
  have also {st : Cells} (h : Map.Known st c.p.ram) : Map.Known (st ++ quiet) c.p.ram := fun d hd => (List.mem_append.1 hd).elim (h d) (Q d)
  rcases mode with ⟨e8, z7, z, up, at_⟩ | ⟨a, m0, m1⟩
  · refine sweeps.tick sweeps_good ⟨K.lim, C.gate, C.plays, w8, C.ext⟩ C.start C.spec C.void he mm (also fun d hd => ?_) (plays_needs up at_)
      (three_same (K := K) (fun _ _ => same_inc) fun _ _ => same_step) T
    simp only [st8, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp [VS.mem, e8, z7, z]
  · have seven := (c.p.ram 0x747).toNat_lt
    have lying (d) (hd : d ∈ Ways.lain) (e : d.1 = 0xA) (h : Play.within d.2.1 d.2.2 (c.p.ram 0x747) = true) : ∀ k c', Tick oneOne c k c' → k = 1 ∧ Keeps c.p.ram c'.p.ram := by
      obtain ⟨g, hg⟩ := C.lies
      refine sweeps.tick sweeps_good ⟨K.lim, C.gate, ⟨g, List.all_eq_true.1 hg d hd⟩, List.all_eq_true.1 wl d hd, C.ext⟩ C.start C.spec C.void he mm (also fun x hx => ?_) lies_needs lies_same T
      simp only [stLull, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [VS.mem, a.task, e]
      · exact mem_bytes.2 h
    by_cases top : 0xF1 ≤ (c.p.ram 0x747).toNat
    · exact lying (0xA, 0xF1, 0xFF) (by decide) rfl (within_iff.2 ⟨top, by show _ ≤ 255; omega⟩)
    by_cases low : (c.p.ram 0x747).toNat = 0xC9
    · exact lying (0xA, 0xC9, 0xC9) (by decide) rfl (within_iff.2 ⟨by show 201 ≤ _; omega, by show _ ≤ 201; omega⟩)
    have rng : Play.within 0xCA 0xF0 (c.p.ram 0x747) = true := within_iff.2 ⟨by have := a.count; show 202 ≤ _; omega, by show _ ≤ 240; omega⟩
    have st (z : UInt8) (e : c.p.ram 0x70B = z) : Map.Known (stSmart z) c.p.ram := fun d hd => by
      simp only [stSmart, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · simp [VS.mem, a.task]
      · exact mem_bytes.2 rng
      · simp [VS.mem, e]
    rcases a.size with z | z
    · exact sweeps.tick sweeps_good ⟨K.lim, C.gate, C.moves, w0, C.ext⟩ C.start C.spec C.void he mm (also (st 0 z)) (hurt_needs (fun _ => trivial) (m0 z).1 (m0 z).2)
        (three_same (K := K) (fun _ _ => same_tick) fun _ _ => same_step) T
    · exact sweeps.tick sweeps_good ⟨K.lim, C.gate, C.sizes, w1, C.ext⟩ C.start C.spec C.void he mm (also (st 1 z)) (hurt_needs (fun _ => trivial) (m1 z).1 (m1 z).2)
        (three_same (K := K) (fun _ _ => same_tick) fun _ _ => same_size) T

/-- **`Swept` over a frame**, in normal control or hurt, for a Mario of any size, however it ends (`Laid.voided`). -/
theorem _root_.Smb.Level.Surface.Laid.swept (L : Laid c) (V : Voided c.p.ram) (N : NoTile c.p.ram) (lo : 2845 ≤ Scroll.screen c.p.ram) (u : Readied c.p.ram) (hi : pace c.p.ram ≤ 811648)
    (mode : c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0 ∨ Aching c.p.ram) : ∀ k c', Tick oneOne c k c' → k = 1 ∧ Keeps c.p.ram c'.p.ram := by
  have he : Entry last.Between c := L.ride.near.1.widen near_last_area
  have g := L.timely.keel
  have gap := g.gap
  have scr := L.screen
  have fin := L.opened.fin
  have hale := L.hale
  have T : Bed.Tail c.p.ram := tail_of ⟨fin, by omega⟩
  have Q := quiet_of V N
  rcases L.opened.sort (keel_few g) with ⟨s, far⟩ | ⟨s, far⟩
  · refine soon_checks.tick he (soonV_mem he.ram.mem s V) T Q ?_
    have ready {x : Ram} (rd : Play.Ready c.p.ram x) : Hale x ∧ Scroll.screen x = Scroll.screen c.p.ram ∧ pace x = pace c.p.ram := ⟨rd.drift.hale hale, screen_congr rd.load, rd.drift.pace⟩
    rcases mode with ⟨e8, z7, z⟩ | a
    · refine .inl ⟨e8, z7, z, awaits_promised (u.1 z), fun x y dl st => ?_⟩
      have dr : Drift c.p.ram x := .of_same fun a ha => dl a (by revert a; decide) (by revert a; decide)
      have sc : Scroll.screen x = Scroll.screen c.p.ram := screen_congr fun a ha => dl a (by revert a; decide) (by revert a; decide)
      exact right_step (dr.hale hale) ((dl _ (by decide) (by decide)).trans z) (by rw [dl _ (by decide) (by decide), e8]; decide) (by omega) (by omega) (by rw [dr.pace]; exact hi) st
    · refine .inr ⟨a, fun z => ⟨u.1 z, fun x y rd st => ?_⟩, fun z => ⟨u.2 z, fun x y rd st => ?_⟩⟩
      · obtain ⟨h, sc, p⟩ := ready rd
        exact right_step h ((rd.keep _ (by decide)).trans z) (by rw [rd.keep _ (by decide), a.task]; decide) (by omega) (by omega) (by omega) st
      · obtain ⟨h, sc, p⟩ := ready rd
        exact right_size h (by omega) (by omega) (by omega) st
  · refine last_checks.tick he (lastV_mem he.ram.mem s V) T Q ?_
    rcases mode with ⟨e8, z7, z⟩ | a
    · exact .inl ⟨e8, z7, z, awaits_promised (u.1 z), Open.places_on hale z (by rw [e8]; decide) (by omega) hi⟩
    · have Tr : Truck Rest.lastKit.watch Rest.lullLast.listEnd 3539 2880 3155 c.p.ram := ⟨fun _ => ⟨by rw [Rest.last_end.1]; exact fin, by omega⟩, fun _ => Nat.le_of_eq gap, by omega, scr⟩
      exact .inr ⟨a, fun z => ⟨u.1 z, last_bands (fine_step hale z (by rw [a.task]; decide) Tr g (by decide)) hi⟩,
        fun z => ⟨u.2 z, last_bands (fine_stay hale Tr g (by decide)) hi⟩⟩

/-! ## The class -/

/-- **What is carried for `Remains.sky`.** -/
def Swepts : Smb.Level.Cls := fun q c => Blocks.Far q c ∨ (hc c.p.ram).L.toNat < 2848 ∨ Swept c.p.ram

theorem early_none : ((List.range (lastCall + 1)).all fun i => decide (202 ≤ endOf i) || (skies i).isEmpty) = true := by native_decide
/-- Left of pixel 2848 none of the four columns is drawn. -/
theorem early (V : Voided r) (g : Keel 0 r) (h : (hc r).L.toNat < 2848) : Swept r := by
  obtain ⟨i, le, o, e⟩ := Common.place_of V g
  refine .at le o fun d hd => ?_
  have t := List.all_eq_true.1 early_none i (List.mem_range.2 (Nat.lt_succ_of_le le))
  rw [Bool.or_eq_true, decide_eq_true_eq] at t
  rw [screen_left] at e
  rw [List.isEmpty_iff.1 (t.resolve_left (by omega))] at hd
  cases hd

/-- **A tick keeps it.** -/
theorem Swepts.next (hB : B < 801280) (hq : q < 1415) (b : Common.Base q c) (S : Swepts q c) (T : Blocks.Tiled q c) (x : Path n q c ∨ Sick Raised B n q c ∨ Leapt n q c)
    (H : c.p.ram 0x0E = 8 → c'.p.ram 0x0E = 0xA → ∃ n', Sick Raised B n' (q + 1) c') (t : Tick oneOne c 1 c') (o : c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA) (gains : pace c'.p.ram ≤ pace c.p.ram + 640) : Swepts (q + 1) c' := by
  have y : Common.Busied n q c := x.elim Path.busied (·.elim (Sick.busied hB) Leapt.busied)
  by_cases f : Blocks.Far q c
  · exact .inl (f.next hq gains)
  have S := S.resolve_left f
  have T := T.resolve_left f
  by_cases l : (hc c'.p.ram).L.toNat < 2848
  · exact .inr (.inl l)
  have near := Blocks.edge_near b.1.bare hB hq x H t o
  have lo : 2845 ≤ (hc c.p.ram).L.toNat := by omega
  have p := y.placed.2
  have left := y.left
  have k := y.laid.timely.keel
  refine .inr (.inr ((y.laid.swept b.1 (T lo) (by rw [screen_left]; exact lo) y.ready (by omega) ?_ 1 c' t).2 (S.elim (early b.1 k) id)))
  rcases y.mode with ⟨e, k⟩ | ⟨e, k⟩
  · exact .inl ⟨e, k.freeze, k.size⟩
  · exact .inr ⟨e, k.1, k.2.imp id (·.1)⟩

/-- **It is carried**, beside any `R` that has `Blocks.Hushed` and `Blocks.Tiled`. -/
theorem swept_carried {R : Smb.Level.Cls} (hB : B < 801280) (h : Carried B R) (says : ∀ {q c}, R q c → Blocks.Hushed q c.p.ram ∧ Blocks.Tiled q c) : Carried B fun q c => R q c ∧ Swepts q c where
  start a d r := ⟨h.start a d r, .inr (.inr fun i hi o e he => by
    have z : Swept _ := .at (i := 0) (Nat.zero_le _) (fun d hd => VS.sub_sound (List.all_eq_true.1 Stone.risen_stones d (List.mem_append_right _ hd)) (r.fits.glob _)) fun _ hd => nomatch hd
    exact z i hi o e he)⟩
  next hq b s x K H t o := ⟨h.next hq b s.1 x K H t o, s.2.next hB hq b (says s.1).2 x H t o (Blocks.pays hB hq b (says s.1).1.slim x K H t o).gains⟩

#print axioms swept_carried
end Smb.Level.Surface.Sweep
