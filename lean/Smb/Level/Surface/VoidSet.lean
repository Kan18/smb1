import Smb.Level.Surface.VoidWayRun
import Smb.Level.Surface.VoidWayLoad
import Smb.Level.Surface.VoidPlaySoon
import Smb.Level.Surface.VoidPlayLast
import Smb.Level.Surface.VoidHurtSoon
import Smb.Level.Surface.VoidMoveSoon
import Smb.Level.Surface.VoidHurtLast
import Smb.Level.Surface.LaidReady
import Smb.Level.Surface.LaidEdge
import Smb.Level.Surface.CommonSet

/-!
# Nothing is put back into column 192: carried from the exit pipe to the pole

* `Laid.voided`: a tick from normal control, or while he is hurt (`Aching`), keeps `Voided`, for a Mario of any size, anywhere on the screen up to pixel 3170.5, however it ends.
* `kept_voided`: so `Voided` is a class beside the common one (`Common.Kept`).
  With `VoidMap` that gives what the common class asks of the map between the stairs and the pole (`Hills`, `Cleared`).
-/
namespace Smb.Level.Surface.Void
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room Bed Stride
open Smb.Bound.SpeedLink (HC hc)

variable {r s x y : Ram} {c c' : Plan.Core}

/-! ## The loader's column -/

theorem trip_stays {m : Follow} {es : List (Play.Kind × (Ram → Ram → Prop) × Follow)} {g e : Bool} (hm : ∀ m' ∈ m :: es.map (·.2.2), 0x725 ∈ m'.held ∧ 0x726 ∈ m'.held)
    (hj : ∀ j ∈ es, ∀ x y, j.2.1 x y → Stays x y) (t : Trip g e m es r s) : Stays r s :=
  Trip.inv (Stays r) (fun m' h _ _ st q => ⟨(st.1 _ (hm m' h).1).trans q.1, (st.1 _ (hm m' h).2).trans q.2⟩) (fun j h x y ef q => have k := hj j h x y ef; ⟨k.1.trans q.1, k.2.trans q.2⟩) t ⟨rfl, rfl⟩

theorem stays_step (h : Play.Stepped x y) : Stays x y := ⟨h.same _ (by decide) (by decide), h.same _ (by decide) (by decide)⟩
theorem stays_size (h : Sizing x y) : Stays x y := ⟨h.same _ (by decide) (by decide), h.same _ (by decide) (by decide)⟩
theorem stays_tick (h : Tocked x y) : Stays x y := ⟨h.2.2.2 _ (by decide) (by decide), h.2.2.2 _ (by decide) (by decide)⟩
theorem stays_inc (h : Counted x y) : Stays x y := ⟨h.2 _ (by decide), h.2 _ (by decide)⟩
theorem stays_eq (h : y = x) : Stays x y := h ▸ ⟨rfl, rfl⟩

variable {A : Area} {K : Ways A}

theorem holds_col : (0x725 ∈ poised.held ∧ 0x726 ∈ poised.held) ∧ (0x725 ∈ waiting.held ∧ 0x726 ∈ waiting.held) ∧ (0x725 ∈ way.held ∧ 0x726 ∈ way.held) := by decide
theorem three_stays {J1 J2 : Joint A} (h1 : ∀ x y, J1.eff x y → Stays x y) (h2 : ∀ x y, J2.eff x y → Stays x y)
    (t : Trip false true poised (effs2 [(.must, pauseJoint A K.lim, poised), (.gate, J1, poised), (.each, J2, way)]) r s) : Stays r s := by
  refine trip_stays (fun m' h => ?_) (fun j hj x y ef => ?_) t
  · simp only [effs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact holds_col.1
    · exact holds_col.1
    · exact holds_col.1
    · exact holds_col.2.2
  · simp only [effs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact stays_eq ef
    · exact h1 _ _ ef
    · exact h2 _ _ ef
theorem lies_stays (t : Trip false true waiting (effs2 K.lies) r s) : Stays r s := by
  refine trip_stays (fun m' h => ?_) (fun j hj x y ef => ?_) t
  · simp only [Ways.lies, effs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact holds_col.2.1
    · exact holds_col.2.1
    · exact holds_col.2.2
  · simp only [Ways.lies, effs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact stays_eq ef
    · exact stays_tick ef

/-! ## What the stations need -/

theorem with_mem {ups : List Cells} (u : ∃ l ∈ ups, ∀ d ∈ l, d.2.mem (y d.1) = true) (b : ∃ l ∈ K.bands, ∀ d ∈ l, d.2.mem (y d.1) = true) : ∃ l ∈ K.with_ ups, ∀ d ∈ l, d.2.mem (y d.1) = true := by
  obtain ⟨l, hl, kl⟩ := u
  obtain ⟨v, hv, kv⟩ := b
  exact ⟨l ++ v, List.mem_flatMap.2 ⟨v, hv, List.mem_map.2 ⟨l, hl, rfl⟩⟩, fun z hz => (List.mem_append.1 hz).elim (kl z) (kv z)⟩

theorem plays_needs (up : Promised Bed.heights r) (at_ : Promised K.bands r) : Needs2 poised K.plays r := by
  refine Needs2.cons (fun h => nomatch h) fun a h1 => ⟨trivial, fun b h2 => ?_⟩
  have h2 : b = a := h2
  subst h2
  refine Needs2.cons (fun h => nomatch h) fun a' h3 => ⟨trivial, fun b' h4 => ?_⟩
  refine Needs2.cons (fun h => nomatch h) fun x h5 => ⟨⟨trivial, fun y _ h6 => ?_⟩, fun _ _ => trivial⟩
  have dl := delayed (h1.trans h3) h4 h5
  exact with_mem (up x y dl h6) (at_ x y dl h6)

theorem hurt_needs {j : Joint A} {ups : List Cells} (hj : ∀ x, j.need x) (up : Awaits j.eff ups r)
    (at_ : ∀ x y, Play.Ready r x → j.eff x y → ∃ l ∈ K.bands, ∀ d ∈ l, d.2.mem (y d.1) = true) :
    Needs2 poised [(.must, pauseJoint A K.lim, poised), (.gate, tickJoint A K.lim K.tock, poised), (.each, altJoint j (K.with_ ups), way)] r := by
  refine Needs2.cons (fun h => nomatch h) fun a h1 => ⟨trivial, fun b h2 => ?_⟩
  have h2 : b = a := h2
  subst h2
  refine Needs2.cons (fun h => nomatch h) fun a' h3 => ⟨trivial, fun b' h4 => ?_⟩
  have h4 : Tocked a' b' := h4
  refine Needs2.cons (fun h => nomatch h) fun x h5 => ⟨⟨hj x, fun y _ h6 => ?_⟩, fun _ _ => trivial⟩
  exact with_mem (up x y (delayed2 (h1.trans h3) h4 h5) h6) (at_ x y (ready_tick (still_poised (h1.trans h3)) h4 (still_poised h5)).1 h6)

theorem lies_needs : Needs2 waiting K.lies r :=
  Needs2.cons (fun h => nomatch h) fun _ _ => ⟨trivial, fun _ _ => Needs2.cons (fun h => nomatch h) fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩

theorem soon_bands (y : Ram) : ∃ l ∈ soonK.bands, ∀ d ∈ l, d.2.mem (y d.1) = true := ⟨[], List.mem_singleton.2 rfl, fun _ h => nomatch h⟩

/-- **Where he is behind his routine** while he is hurt, with the screen at 2880 or further. -/
theorem last_bands {J : Ram → Ram → Prop} (F : SmartFine Rest.lastKit 3539 3155 J r) (hi : pace r ≤ 811648) : ∀ x y, Play.Ready r x → J x y → ∃ l ∈ lastK.bands, ∀ d ∈ l, d.2.mem (y d.1) = true := by
  intro x y rd e
  obtain ⟨g, p, T, _⟩ := F x y y y rd e (moving_near (.refl _ y)) (.inl rfl)
  have s1 := T.low
  have s2 := T.high
  have w : Scroll.screen y < 0xFF00 := by omega
  have a := (shown_right g.firm.shown (by omega) w).1
  have q := place_of_pace g.firm.shown (T.world (by omega)) (n := 3174) (by omega) (by decide)
  have e := place_split y
  have sub := (y 0x400).toNat_lt
  have b := (shown_right g.firm.shown (by omega) w).2
  exact Open.in_places (y := y) (by unfold placeR; omega) (by unfold placeR; omega)

/-! ## The checks -/

theorem soon_lim_spec : soonV.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
theorem last_lim_spec : lastV.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
theorem soon_ext : ∀ i, i < soonV.ext.size → ProcSpec soonV.spec V soonV.rels soonV.G soonV.Base soonV.ext[i]! := Loads.spec (entries_loads fun c hc => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact Area.loads soonV1
  · exact Area.loads soonV2) (by native_decide)
theorem last_ext : ∀ i, i < lastV.ext.size → ProcSpec lastV.spec V lastV.rels lastV.G lastV.Base lastV.ext[i]! := Loads.spec (entries_loads fun c hc => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact Area.loads lastV1
  · exact Area.loads lastV2) (by native_decide)

/-- All the first halves of one area. -/
structure Ways.Checks (K : Ways A) : Prop where
  spec : A.spec = oneOne
  void : ∀ {r}, A.Mem r → void.Mem r
  ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!
  gate : ∃ h, K.gate h = true
  plays : ∃ h, K.half h K.plays poised st8 = true
  moves : ∃ h, K.half h K.moves poised (stSmart 0) = true
  sizes : ∃ h, K.half h K.sizes poised (stSmart 1) = true
  lies : ∃ h, (Ways.lain.all fun d => K.half h K.lies waiting (stLull d)) = true
theorem soon_ways : soonK.Checks := ⟨soon_lim_spec, soonV_void, soon_ext, ⟨_, soon_gate⟩, ⟨_, soon_plays⟩, ⟨_, soon_moves⟩, ⟨_, soon_sizes⟩, ⟨_, soon_lies⟩⟩
theorem last_ways : lastK.Checks := ⟨last_lim_spec, lastV_void, last_ext, ⟨_, last_gate⟩, ⟨_, last_plays⟩, ⟨_, last_moves⟩, ⟨_, last_sizes⟩, ⟨_, last_lies⟩⟩

/-- **He is hurt**: `$747` is not below `$C9`, where he gets control back, and `$70B` is 0 or 1. -/
structure Aching (r : Ram) : Prop where
  task : r 0x0E = 0xA
  count : 0xC9 ≤ (r 0x747).toNat
  size : r 0x70B = 0 ∨ r 0x70B = 1

theorem within_poised : ((poised.cells ++ st8.map (·.1)).all firsts.contains && (poised.cells ++ (stSmart 0).map (·.1)).all firsts.contains && (poised.cells ++ (stSmart 1).map (·.1)).all firsts.contains &&
    Ways.lain.all fun d => (waiting.cells ++ (stLull d).map (·.1)).all firsts.contains) = true := by native_decide

/-- **One frame in one area.** -/
theorem Ways.Checks.tick (C : K.Checks) (he : Entry last.Between c) (mm : A.Mem c.p.ram) (T : Bed.Tail c.p.ram)
    (mode : (c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0 ∧ Promised Bed.heights c.p.ram ∧ Promised K.bands c.p.ram) ∨ (Aching c.p.ram ∧
      (c.p.ram 0x70B = 0 → Awaits Play.Stepped Bed.heights c.p.ram ∧ ∀ x y, Play.Ready c.p.ram x → Play.Stepped x y → ∃ l ∈ K.bands, ∀ d ∈ l, d.2.mem (y d.1) = true) ∧
      (c.p.ram 0x70B = 1 → Awaits Sizing Rest.stands c.p.ram ∧ ∀ x y, Play.Ready c.p.ram x → Sizing x y → ∃ l ∈ K.bands, ∀ d ∈ l, d.2.mem (y d.1) = true))) :
    ∀ k c', Tick oneOne c k c' → k = 1 ∧ Voided c'.p.ram := by
  have w := within_poised
  simp only [Bool.and_eq_true] at w
  obtain ⟨⟨⟨w8, w0⟩, w1⟩, wl⟩ := w
  rcases mode with ⟨e8, z7, z, up, at_⟩ | ⟨a, m0, m1⟩
  · refine ways_tick ⟨K.lim, C.gate, C.plays, w8, C.ext⟩ K.start C.spec C.void he mm (fun d hd => ?_) (plays_needs up at_)
      (three_stays (K := K) (fun _ _ => stays_inc) fun _ _ => stays_step) T
    simp only [st8, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp [VS.mem, e8, z7, z]
  · have seven := (c.p.ram 0x747).toNat_lt
    have lying (d) (hd : d ∈ Ways.lain) (e : d.1 = 0xA) (h : Play.within d.2.1 d.2.2 (c.p.ram 0x747) = true) : ∀ k c', Tick oneOne c k c' → k = 1 ∧ Voided c'.p.ram := by
      obtain ⟨g, hg⟩ := C.lies
      refine ways_tick ⟨K.lim, C.gate, ⟨g, List.all_eq_true.1 hg d hd⟩, List.all_eq_true.1 wl d hd, C.ext⟩ K.start C.spec C.void he mm (fun x hx => ?_) lies_needs lies_stays T
      simp only [stLull, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [VS.mem, a.task, e]
      · exact mem_bytes.2 h
    by_cases top : 0xF1 ≤ (c.p.ram 0x747).toNat
    · exact lying (0xA, 0xF1, 0xFF) (by decide) rfl (within_iff.2 ⟨top, by show _ ≤ 255; omega⟩)
    by_cases low : (c.p.ram 0x747).toNat = 0xC9
    · exact lying (0xA, 0xC9, 0xC9) (by decide) rfl (within_iff.2 ⟨by show 201 ≤ _; omega, by show _ ≤ 201; omega⟩)
    have rng : Play.within 0xCA 0xF0 (c.p.ram 0x747) = true := within_iff.2 ⟨by have := a.count; show 202 ≤ _; omega, by show _ ≤ 240; omega⟩
    have st (z : UInt8) (e : c.p.ram 0x70B = z) : ∀ d ∈ stSmart z, d.2.mem (c.p.ram d.1) = true := fun d hd => by
      simp only [stSmart, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · simp [VS.mem, a.task]
      · exact mem_bytes.2 rng
      · simp [VS.mem, e]
    rcases a.size with z | z
    · exact ways_tick ⟨K.lim, C.gate, C.moves, w0, C.ext⟩ K.start C.spec C.void he mm (st 0 z) (hurt_needs (fun _ => trivial) (m0 z).1 (m0 z).2)
        (three_stays (K := K) (fun _ _ => stays_tick) fun _ _ => stays_step) T
    · exact ways_tick ⟨K.lim, C.gate, C.sizes, w1, C.ext⟩ K.start C.spec C.void he mm (st 1 z) (hurt_needs (fun _ => trivial) (m1 z).1 (m1 z).2)
        (three_stays (K := K) (fun _ _ => stays_tick) fun _ _ => stays_size) T

/-! ## The frame -/

/-- **`Voided` over a frame**, in normal control or hurt, for a Mario of any size, however it ends. -/
theorem _root_.Smb.Level.Surface.Laid.voided (L : Laid c) (V : Voided c.p.ram) (u : Readied c.p.ram) (hi : pace c.p.ram ≤ 811648)
    (mode : c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0 ∨ Aching c.p.ram) : ∀ k c', Tick oneOne c k c' → k = 1 ∧ Voided c'.p.ram := by
  have he : Entry last.Between c := L.ride.near.1.widen near_last_area
  have g := L.timely.keel
  have gap := g.gap
  have scr := L.screen
  have fin := L.opened.fin
  have hale := L.hale
  have T : Bed.Tail c.p.ram := tail_of ⟨fin, by omega⟩
  rcases L.opened.sort (keel_few g) with ⟨s, far⟩ | ⟨s, far⟩
  · refine soon_ways.tick he (soonV_mem he.ram.mem s V) T ?_
    rcases mode with ⟨e8, z7, z⟩ | a
    · exact .inl ⟨e8, z7, z, awaits_promised (u.1 z), fun _ y _ _ => soon_bands y⟩
    · exact .inr ⟨a, fun z => ⟨u.1 z, fun _ y _ _ => soon_bands y⟩, fun z => ⟨u.2 z, fun _ y _ _ => soon_bands y⟩⟩
  · refine last_ways.tick he (lastV_mem he.ram.mem s V) T ?_
    rcases mode with ⟨e8, z7, z⟩ | a
    · exact .inl ⟨e8, z7, z, awaits_promised (u.1 z), Open.places_on hale z (by rw [e8]; decide) (by omega) hi⟩
    · have Tr : Truck Rest.lastKit.watch Rest.lullLast.listEnd 3539 2880 3155 c.p.ram := ⟨fun _ => ⟨by rw [Rest.last_end.1]; exact fin, by omega⟩, fun _ => Nat.le_of_eq gap, by omega, scr⟩
      exact .inr ⟨a, fun z => ⟨u.1 z, last_bands (fine_step hale z (by rw [a.task]; decide) Tr g (by decide)) hi⟩,
        fun z => ⟨u.2 z, last_bands (fine_stay hale Tr g (by decide)) hi⟩⟩

/-- **It is carried.** -/
theorem kept_voided : Common.Kept fun _ c => Voided c.p.ram where
  start _ _ h := h.voided
  next {n q c c'} _ V B t _ := by
    have p := B.placed.2
    have l := B.left
    refine (B.laid.voided V B.ready (by omega) ?_ 1 c' t).2
    rcases B.mode with ⟨e, k⟩ | ⟨e, k⟩
    · exact .inl ⟨e, k.freeze, k.size⟩
    · exact .inr ⟨e, k.1, k.2.imp id (·.1)⟩

#print axioms Laid.voided
#print axioms kept_voided
end Smb.Level.Surface.Void
