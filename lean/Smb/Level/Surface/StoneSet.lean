import Smb.Level.Surface.StoneRun
import Smb.Level.Surface.StonePlaySoon
import Smb.Level.Surface.StonePlayLast
import Smb.Level.Surface.StoneMoveSoon
import Smb.Level.Surface.StoneMoveLast
import Smb.Level.Surface.StoneLieSoon
import Smb.Level.Surface.StoneLieLast
import Smb.Level.Surface.HangCost

/-!
# The stairs' stones, carried from the exit pipe and through any tick

* `Risen.stoned`: `Stoned` holds when he comes out of the exit pipe (the columns 182 and 183 are drawn then).
* `Laid.stoned`: a tick from normal control, or while he is hurt, keeps it, for a Mario of any size, however it ends: also when he takes the pole.
* `kept_stoned`: so it is a class beside the common one.
* `Stoned.stairs`: with the screen's left edge from `stairsFrom` to `stairsTo` it gives `Home.stairsMap`.
-/
namespace Smb.Level.Surface.Stone
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Bed Void Stride
open Map (Known)
open Smb.Bound.SpeedLink (HC hc)
open Tend (lastCall)

variable {A : Area} {K : Ways A} {r : Ram} {c c' : Plan.Core}

/-! ## The checks together -/

set_option maxRecDepth 100000 in
theorem soon_start : startOk soonV = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_start : startOk lastV = true := by native_decide
set_option maxRecDepth 100000 in
theorem soon_gate : soonV.gateOk nearHints firsts = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_gate : lastV.gateOk nearHints firsts = true := by native_decide

/-- `Ways.Checks` with the stones held. -/
structure Checks (K : Ways A) : Prop where
  base : K.Checks
  start : startOk A = true
  gate : ∃ h, A.gateOk h firsts = true
  plays : ∃ h, half A h K.plays poised st8 = true
  moves : ∃ h, half A h K.moves poised (stSmart 0) = true
  sizes : ∃ h, half A h K.sizes poised (stSmart 1) = true
  lies : ∃ h, (Ways.lain.all fun d => half A h K.lies waiting (stLull d)) = true
theorem soon_checks : Checks soonK := ⟨soon_ways, soon_start, ⟨_, soon_gate⟩, ⟨_, soon_plays⟩, ⟨_, soon_moves⟩, ⟨_, soon_sizes⟩, ⟨_, soon_lies⟩⟩
theorem last_checks : Checks lastK := ⟨last_ways, last_start, ⟨_, last_gate⟩, ⟨_, last_plays⟩, ⟨_, last_moves⟩, ⟨_, last_sizes⟩, ⟨_, last_lies⟩⟩

theorem within_firsts : (((with_ poised).cells ++ st8.map (·.1)).all firsts.contains && ((with_ poised).cells ++ (stSmart 0).map (·.1)).all firsts.contains &&
    ((with_ poised).cells ++ (stSmart 1).map (·.1)).all firsts.contains && Ways.lain.all fun d => ((with_ waiting).cells ++ (stLull d).map (·.1)).all firsts.contains) = true := by native_decide

/-! ## What the stations write -/

theorem more_out : ∀ a ∈ more, a < 0x800 ∧ inRanges moveRanges a = false ∧ a ≠ 9 ∧ a ≠ 0x747 := by
  have : (more.all fun a => decide (a < 0x800) && !inRanges moveRanges a && a != 9 && a != 0x747) = true := by native_decide
  intro a ha; simpa [and_assoc] using List.all_eq_true.1 this a ha
variable {x y : Ram}
theorem same_step (h : Play.Stepped x y) : Same x y := fun a ha => h.same a (more_out a ha).1 (more_out a ha).2.1
theorem same_size (h : Sizing x y) : Same x y := fun a ha => h.same a (more_out a ha).1 (more_out a ha).2.1
theorem same_tick (h : Tocked x y) : Same x y := fun a ha => h.2.2.2 a (more_out a ha).2.2.2 (more_out a ha).2.2.1
theorem same_inc (h : Counted x y) : Same x y := fun a ha => h.2 a (more_out a ha).2.2.1
theorem same_eq (h : y = x) : Same x y := fun _ _ => by rw [h]

theorem three_same {J1 J2 : Joint A} (h1 : ∀ x y, J1.eff x y → Same x y) (h2 : ∀ x y, J2.eff x y → Same x y) :
    ∀ j ∈ ([(.must, pauseJoint A K.lim, poised), (.gate, J1, poised), (.each, J2, Void.way)] : List (Station A)), ∀ x y, j.2.1.eff x y → Same x y := by
  intro j hj x y ef
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact same_eq ef
  · exact h1 _ _ ef
  · exact h2 _ _ ef
theorem lies_same : ∀ j ∈ K.lies, ∀ x y, j.2.1.eff x y → Same x y := by
  intro j hj x y ef
  simp only [Ways.lies, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · exact same_eq ef
  · exact same_tick ef

/-! ## One frame -/

/-- **One frame in one area** (`Ways.Checks.tick`). -/
theorem Checks.tick (C : Checks K) (he : Entry last.Between c) (mm : A.Mem c.p.ram) (T : Bed.Tail c.p.ram) (S : Stoned c.p.ram)
    (mode : (c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0 ∧ Promised Bed.heights c.p.ram ∧ Promised K.bands c.p.ram) ∨ (Aching c.p.ram ∧
      (c.p.ram 0x70B = 0 → Awaits Play.Stepped Bed.heights c.p.ram ∧ ∀ x y, Play.Ready c.p.ram x → Play.Stepped x y → ∃ l ∈ K.bands, ∀ d ∈ l, d.2.mem (y d.1) = true) ∧
      (c.p.ram 0x70B = 1 → Awaits Sizing Rest.stands c.p.ram ∧ ∀ x y, Play.Ready c.p.ram x → Sizing x y → ∃ l ∈ K.bands, ∀ d ∈ l, d.2.mem (y d.1) = true))) :
    ∀ k c', Tick oneOne c k c' → k = 1 ∧ Stoned c'.p.ram ∧ Past c.p.ram c'.p.ram := by
  have w := within_firsts
  simp only [Bool.and_eq_true] at w
  obtain ⟨⟨⟨w8, w0⟩, w1⟩, wl⟩ := w
  have B := C.base
  rcases mode with ⟨e8, z7, z, up, at_⟩ | ⟨a, m0, m1⟩
  · refine stone_tick ⟨K.lim, C.gate, C.plays, w8, B.ext⟩ C.start B.spec B.void he mm (fun d hd => ?_) (plays_needs up at_)
      (three_same (K := K) (fun _ _ => same_inc) fun _ _ => same_step) T S
    simp only [st8, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp [VS.mem, e8, z7, z]
  · have seven := (c.p.ram 0x747).toNat_lt
    have lying (d) (hd : d ∈ Ways.lain) (e : d.1 = 0xA) (h : Play.within d.2.1 d.2.2 (c.p.ram 0x747) = true) : ∀ k c', Tick oneOne c k c' → k = 1 ∧ Stoned c'.p.ram ∧ Past c.p.ram c'.p.ram := by
      obtain ⟨g, hg⟩ := C.lies
      refine stone_tick ⟨K.lim, C.gate, ⟨g, List.all_eq_true.1 hg d hd⟩, List.all_eq_true.1 wl d hd, B.ext⟩ C.start B.spec B.void he mm (fun x hx => ?_) lies_needs lies_same T S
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
    · exact stone_tick ⟨K.lim, C.gate, C.moves, w0, B.ext⟩ C.start B.spec B.void he mm (st 0 z) (hurt_needs (fun _ => trivial) (m0 z).1 (m0 z).2)
        (three_same (K := K) (fun _ _ => same_tick) fun _ _ => same_step) T S
    · exact stone_tick ⟨K.lim, C.gate, C.sizes, w1, B.ext⟩ C.start B.spec B.void he mm (st 1 z) (hurt_needs (fun _ => trivial) (m1 z).1 (m1 z).2)
        (three_same (K := K) (fun _ _ => same_tick) fun _ _ => same_size) T S

/-- **`Stoned` over a frame**, in normal control or hurt, for a Mario of any size, however it ends (`Laid.voided`). -/
theorem _root_.Smb.Level.Surface.Laid.stoned (L : Laid c) (V : Voided c.p.ram) (S : Stoned c.p.ram) (u : Readied c.p.ram) (hi : pace c.p.ram ≤ 811648)
    (mode : c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0 ∨ Aching c.p.ram) : ∀ k c', Tick oneOne c k c' → k = 1 ∧ Stoned c'.p.ram ∧ Past c.p.ram c'.p.ram := by
  have he : Entry last.Between c := L.ride.near.1.widen near_last_area
  have g := L.timely.keel
  have gap := g.gap
  have scr := L.screen
  have fin := L.opened.fin
  have hale := L.hale
  have T : Bed.Tail c.p.ram := tail_of ⟨fin, by omega⟩
  rcases L.opened.sort (keel_few g) with ⟨s, far⟩ | ⟨s, far⟩
  · refine soon_checks.tick he (soonV_mem he.ram.mem s V) T S ?_
    rcases mode with ⟨e8, z7, z⟩ | a
    · exact .inl ⟨e8, z7, z, awaits_promised (u.1 z), fun _ y _ _ => soon_bands y⟩
    · exact .inr ⟨a, fun z => ⟨u.1 z, fun _ y _ _ => soon_bands y⟩, fun z => ⟨u.2 z, fun _ y _ _ => soon_bands y⟩⟩
  · refine last_checks.tick he (lastV_mem he.ram.mem s V) T S ?_
    rcases mode with ⟨e8, z7, z⟩ | a
    · exact .inl ⟨e8, z7, z, awaits_promised (u.1 z), Open.places_on hale z (by rw [e8]; decide) (by omega) hi⟩
    · have Tr : Truck Rest.lastKit.watch Rest.lullLast.listEnd 3539 2880 3155 c.p.ram := ⟨fun _ => ⟨by rw [Rest.last_end.1]; exact fin, by omega⟩, fun _ => Nat.le_of_eq gap, by omega, scr⟩
      exact .inr ⟨a, fun z => ⟨u.1 z, last_bands (fine_step hale z (by rw [a.task]; decide) Tr g (by decide)) hi⟩,
        fun z => ⟨u.2 z, last_bands (fine_stay hale Tr g (by decide)) hi⟩⟩

/-! ## Out of the exit pipe, and beside the common class -/

theorem risen_stones : ((stones 0 ++ Map.own 0).all fun d => (gAt Smb.Bound.Sweep.Rise.arrival.g d.1).sub d.2) = true := by native_decide
theorem _root_.Smb.Level.Room.Risen.stoned (h : Risen c) : Stoned c.p.ram := by
  have k (d) (hd : d ∈ stones 0 ++ Map.own 0) : d.2.mem (c.p.ram d.1) = true := VS.sub_sound (List.all_eq_true.1 risen_stones d hd) (h.fits.glob _)
  exact .at (i := 0) (Nat.zero_le _) (fun d hd => k d (List.mem_append_right _ hd)) fun d hd => k d (List.mem_append_left _ hd)

theorem _root_.Smb.Level.Surface.Common.Busied.stoned {n q : Nat} (B : Common.Busied n q c) (V : Voided c.p.ram) (S : Stoned c.p.ram) (t : Tick oneOne c 1 c') : Stoned c'.p.ram ∧ Past c.p.ram c'.p.ram := by
  have p := B.placed.2
  have l := B.left
  refine (B.laid.stoned V S B.ready (by omega) ?_ 1 c' t).2
  rcases B.mode with ⟨e, k⟩ | ⟨e, k⟩
  · exact .inl ⟨e, k.freeze, k.size⟩
  · exact .inr ⟨e, k.1, k.2.imp id (·.1)⟩

/-- **It is carried**, with `Voided`. -/
theorem kept_stoned : Common.Kept fun _ c => Voided c.p.ram ∧ Stoned c.p.ram where
  start _ _ h := ⟨h.voided, h.stoned⟩
  next hq S B t on := ⟨kept_voided.next hq S.1 B t on, (B.stoned S.1 S.2 t).1⟩

/-! ## The stairs -/

/-- Pixels of the screen's left edge: all the columns are drawn, and none is drawn over. -/
def stairsFrom : Nat := 2752
def stairsTo : Nat := 3039
theorem stones_all : (sheet.calls.all fun i => decide (endOf i ≤ 192) || decide (214 ≤ endOf i) || Home.stairsMap.all (Map.tells (stones i))) = true := by native_decide
theorem void_placed : (sheet.calls.all (placed sheet)) = true := by native_decide

/-- **The stairs are in the buffer.** -/
theorem Stoned.stairs (S : Stoned r) (V : Voided r) (g : Keel 0 r) (lo : stairsFrom ≤ Scroll.screen r) (hi : Scroll.screen r ≤ stairsTo) : Known Home.stairsMap r := by
  obtain ⟨_, i, hi', k⟩ := V.map
  have l : 0 ≤ i ∧ i ≤ 156 := Sheet.mem_calls.1 hi'
  have a := (placed_end (List.all_eq_true.1 void_placed i hi') k).1
  have b := g.gap
  have f := keel_few g
  have o : Known (Map.own i) r := fun d hd => Map.tells_mem (List.all_eq_true.1 (List.all_eq_true.1 state_own i (List.mem_range.2 (Nat.lt_succ_of_le l.2))) d hd) k
  have t := List.all_eq_true.1 stones_all i hi'
  have z : stairsFrom = 2752 := rfl
  have z' : stairsTo = 3039 := rfl
  simp only [Bool.or_eq_true, decide_eq_true_eq] at t
  have t := t.resolve_left (by omega)
  exact fun d hd => Map.tells_mem (List.all_eq_true.1 t d hd) (S i l.2 o)

#print axioms kept_stoned
#print axioms Stoned.stairs
end Smb.Level.Surface.Stone
