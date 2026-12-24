import Smb.Level.Surface.ArcStep
import Smb.Level.Surface.PolePastTick

/-!
# Nobody gets over the top: the tick, and the pole

* `arc_tick`: one tick of normal control keeps `Arc`, for a Mario of any size and any pad. Of the map: `Hills`.
* `arc_front`: with `Ahead` and `Past` (`rover_past`) he is never past pixel 3162 under control.
-/
namespace Smb.Level.Surface.Arcs
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Steer Smb.Level.Fall Smb.Level.Surface.Soon Smb.Level.Surface.Skies

variable {n : Nat} {r s q r' : Ram} {c c' : Plan.Core}

theorem Rise.congr {s' q' : Ram} (R : Rise s q) (h : ∀ i ∈ ([0xB5, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D] : List UInt16), s' i = s i ∧ q' i = q i) : Rise s' q' := by
  have ds : drop s' = drop s := drop_same fun i hi => (h i (by revert i; decide)).1
  have dq : drop q' = drop q := drop_same fun i hi => (h i (by revert i; decide)).2
  have fs : fast s' = fast s := fast_same (h _ (by decide)).1 (h _ (by decide)).1
  have fq : fast q' = fast q := fast_same (h _ (by decide)).2 (h _ (by decide)).2
  have s1 := (h 0x1D (by decide)).1
  have sg := h 0x709 (by decide)
  have sd := h 0x70A (by decide)
  cases R with
  | stand a b c d => exact .stand (s1.trans a) (by rw [dq, ds]; exact b) (fq.trans c) (by rw [sd.1, sd.2]; exact d)
  | jump a b c => exact .jump (s1.trans a) (by rw [sd.2]; exact b) (by rw [ds, dq, fq, sg.2, sd.2]; exact c)
  | fly a f => exact .fly (by rw [s1]; exact a) ⟨by rw [dq, ds, fs]; exact f.t, by rw [fs, fq, sg.2]; exact f.w, by rw [sd.1, sd.2]; exact f.d, by rw [sg.1, sg.2, sd.1, fs]; exact f.g⟩

theorem Arc.same (A : Arc n r) (h : ∀ i ∈ ([0xB5, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0x6D, 0x86, 0x400] : List UInt16), r' i = r i) : Arc n r' := by
  have p : placeR r' = placeR r := by unfold placeR; rw [h 0x6D (by decide), h 0x86 (by decide), h 0x400 (by decide)]
  have d : drop r' = drop r := drop_same fun i hi => h i (by revert i; decide)
  have w : fast r' = fast r := fast_same (h _ (by decide)) (h _ (by decide))
  refine ⟨A.high.congr fun i hi => h i (by revert i; decide), by rw [h _ (by decide)]; exact A.pull, fun far => ?_⟩
  rw [p] at far
  obtain ⟨S, B⟩ := A.rest far
  refine ⟨fun z => by rw [d, p]; exact S ((h _ (by decide)).symm.trans z), ?_⟩
  rcases B with B | ⟨k, m, B, l⟩
  · exact .inl (B.congr d w)
  · exact .inr ⟨k, m, B.congr d (Int.le_of_eq w.symm) (h _ (by decide)) (h _ (by decide)), by rw [p]; exact l⟩

/-- **From his routine to the collision.** -/
theorem rises (x : Strides r s c) (f : Fit7 r) (m : late.Mem r) (r8 : r 0x0E = 8) (K : High r) :
    Rise r c.p.ram ∧ High c.p.ram := by
  have h := x.steered.same
  have d := h.dry (mem_dry m).1
  have s8 : s 0x0E = 8 := (h _ (by decide)).trans r8
  have Ks : High s := K.congr fun i hi => h i (by revert i; decide)
  have ps : s 0xB5 ≤ 1 := by rw [h _ (by decide)]; exact f.page
  have fa := f.falls h
  have R := rise d s8 fa Ks ps (fun z => ((f.air h).row z).2) fun z =>
    (f.ground h (by have := Ks.stands z; revert this ps; generalize s 0xB5 = u; intro a b; bv_decide)).floor z
  exact ⟨R.congr fun i hi => ⟨(h i (by revert i; decide)).symm, x.moved.agree i (by revert i; decide)⟩,
    (Ks.move d s8 fa ps).congr fun i hi => x.moved.agree i (by revert i; decide)⟩

/-- **What a tick does to him**, if he is still under control behind it: `r` before it, `r'` behind it. -/
inductive Turns (n : Nat) (r r' : Ram) : Prop
  | paused (same : ∀ a ∈ all, r' a = r a)
  | goes (arc : Arc (n + 1) r') (high : placeR r' ≤ placeR r + 640) (low : 734720 ≤ placeR r → drop r ≤ drop r' + 5375)

theorem body_arc (hn : n ≤ 5000) (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (m : late.Mem c.p.ram)
    (S : Falling.Sound c.p.ram) (f : Fit8 c.p.ram) (H : Herd n n c.p.ram) (A : Arc n c.p.ram) (hl : Hills c.p.ram) (lo : 1024 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 815232) :
    Thru late.spec [] c (late.Ran (fun r r' => r' 0x0E = 8 → High r' → Turns n r r') c.p.ram) := by
  obtain ⟨e8, z7, z⟩ := S.play
  refine (hill_stride h hf h2 m f.toFit7 e8 z z7).bind fun c1 k => ?_
  rcases k with k | ⟨s, x, kl, un⟩
  · exact Thru.here k.here.bad (k.mem.quiet late_limits) ⟨k.here, k.flags, k.mem, k.two, k.saved, fun _ _ => .paused k.same⟩
  have mo := f.moved m x.steered.same x.moved
  have hl' := HillsBy.moved hl kl mo.1 mo.2
  obtain ⟨R, K⟩ := rises x f.toFit7 m e8 A.high
  have page : c1.p.ram 0xB5 ≤ 1 := by rcases byte_two (f.low m e8 x.steered.same x.moved) with k | k <;> rw [k] <;> decide
  have one := went hn x f.toFit7 m S.quiet H un (by omega) (by omega)
  have fin {r' : Ram} {e : Ram} (G : Went n c1.p.ram e r') (F : Free c1.p.ram → Skips c1.p.ram r') (K' : High r') : Turns n c.p.ram r' := by
    have hp : placeR r' ≤ placeR c.p.ram + 640 := by
      rw [show placeR r' = placeR e from place_drift G.drift, ← show placeR s = placeR c.p.ram from congrArg Foot.p x.steered.same.foot]
      exact f.gain m x.steered.same x.moved G.push
    obtain ⟨W, pq, dr⟩ := way_of A R K hp
    obtain ⟨A', d2⟩ := settle W K' pq page G F (by omega)
    exact .goes A' hp fun k => by have := dr k; omega
  by_cases F : Free c1.p.ram
  · refine Thru.drop ((one.both (skips hn x f m e8 S.quiet H hl' F page fun a b => K.stands b a) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ x => x.1)).mono ?_)
    rintro c' ⟨R, _, sk⟩
    exact ⟨R.here, R.flags, R.mem, R.two, R.same, fun k K' => by obtain ⟨e, G⟩ := R.rel k; exact fin G (fun _ => sk k) K'⟩
  · exact Thru.drop (one.mono fun c' R => ⟨R.here, R.flags, R.mem, R.two, R.same, fun k K' => by obtain ⟨e, G⟩ := R.rel k; exact fin G (fun x => absurd x F) K'⟩)

/-- **One tick keeps `Arc`**, for a Mario of any size, any pad, a stomp or not, wherever he is left of pixel 3184.5. -/
theorem arc_tick (hn : n ≤ 5000) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : Fit8 c.p.ram) (H : Herd n n c.p.ram) (A : Arc n c.p.ram) (hl : Hills c.p.ram)
    (lo : 1024 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 815232) :
    ∀ m c', Tick oneOne c m c' → c'.p.ram 0x0E = 8 → Turns n c.p.ram c'.p.ram := fun m c' t e8 =>
  ((late_tick E fun d h hf e => body_arc hn h hf (by rw [e]; exact E.ram.two) (by rw [e]; exact E.ram.mem) (by rw [e]; exact S) (by rw [e]; exact f) (by rw [e]; exact H)
    (by rw [e]; exact A) (by rw [e]; exact hl) (by rw [e]; exact lo) (by rw [e]; exact hi)).2 m c' t).2.ram.2 e8
    (High.frame Falling.run_checked hn E S H f.page A.high m c' t e8)

/-! ## By the pole -/

/-- **`Arc` starts** at the exit pipe, or anywhere left of pixel 2870. -/
theorem Arc.starts (h : High r) (p : 0x28 ≤ r 0x70A) (short : placeR r < 734720) : Arc n r := ⟨h, UInt8.le_iff_toNat_le.1 p, fun k => by omega⟩

/-- **At pixel 3158 or later he is on the screen, with `$CE` at 8 or more.** -/
theorem Arc.low (A : Arc n r) (hn : n ≤ 401) (page : r 0xB5 ≤ 1) (p : 808448 ≤ placeR r) : r 0xB5 = 1 ∧ 8 ≤ r 0xCE := (A.rest (by omega)).2.low hn page p

/-- **He does not get past pixel 3162 under control**: he is in front of it before the tick, and so behind it. -/
theorem arc_front (hn : n ≤ 401) (A : Arc n r) (page : r 0xB5 ≤ 1) (page' : r' 0xB5 ≤ 1) (T : Turns n r r') (F : Steer.Ahead r) (P : Past r r') (hi : placeR r < 809472) :
    placeR r' < 809472 ∧ Steer.Ahead r' := by
  have key : placeR r' < 809472 := by
    refine Int.lt_of_not_ge fun k => ?_
    cases T with
    | paused same =>
      have : placeR r' = placeR r := by unfold placeR; rw [same 0x6D (all_cell (by decide)), same 0x86 (all_cell (by decide)), same 0x400 (all_cell (by decide))]
      omega
    | goes A' high low =>
      obtain ⟨one, y⟩ := A.low hn page (by omega)
      have deep : 0xA5 ≤ r 0xCE := (u8_split _ _).resolve_left fun l => u8_absurd (F.over one l (by omega)) y
      have := low (by omega)
      rw [drop_ce one] at this
      have n2 := UInt8.le_iff_toNat_le.1 deep
      simp only [show (0xA5 : UInt8).toNat = 165 from rfl] at n2
      have one' : r' 0xB5 = 1 := (drop_cells page' (by omega)).1
      have y' := ((P F hi).2 k).resolve_left (by rw [one']; decide)
      have n1 := UInt8.lt_iff_toNat_lt.1 y'
      rw [drop_ce one'] at this
      simp only [show (0x15 : UInt8).toNat = 21 from rfl] at n1
      have := (r 0x416).toNat_lt
      have := (r' 0x416).toNat_lt
      omega
  exact ⟨key, (P F hi).1 key⟩

/-- A later time asks for less. -/
theorem Arc.wait (A : Arc n r) : Arc (n + 1) r := ⟨A.high, A.pull, fun far => ⟨(A.rest far).1, (A.rest far).2.imp id fun ⟨k, m, B, l⟩ =>
  ⟨k, m, B, by cases k <;> simp only [Kind.reach] at l ⊢ <;> omega⟩⟩⟩

/-- **`rover_past`, and nobody gets over the top**: from `Arc`, `Hills` and `Ahead`, if he is still under control behind the tick, he is in front of pixel 3162 again, with `Arc` and `Ahead`. -/
theorem arc_rover (hn : n ≤ 401) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : Fit8 c.p.ram) (H : Herd n n c.p.ram) (v : Rove c.p.ram)
    (lo : 770432 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 809472)
    (ways : ∀ q : Ram, (∀ a ∈ Falling.restRows, q a = c.p.ram a) → placeR c.p.ram ≤ placeR q + 640 → placeR q ≤ placeR c.p.ram + 640 → Falling.Overhead q ∧ Falling.Soled q)
    (whole : 807296 ≤ placeR c.p.ram → Whole c.p.ram) (brisk : 807296 ≤ placeR c.p.ram → c.p.ram 0xB5 = 1 → FrontOf.Brisk (footOf c.p.ram))
    (A : Arc n c.p.ram) (hl : Hills c.p.ram) (F : Steer.Ahead c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ NextR n c c' ∧
      (c'.p.ram 0x0E = 8 → placeR c'.p.ram < 809472 ∧ Steer.Ahead c'.p.ram ∧ Rove c'.p.ram ∧ ((Same c.p.ram c'.p.ram ∧ Arc n c'.p.ram) ∨ (Herd (n + 1) (n + 1) c'.p.ram ∧ Arc (n + 1) c'.p.ram))) := by
  have t := rover_past hn E S f H v lo (by omega) ways whole brisk
  refine ⟨t.1, fun m c' y => ?_⟩
  obtain ⟨a, b, N, P⟩ := t.2 m c' y
  refine ⟨a, b, N, fun e8 => ?_⟩
  have T := arc_tick (by omega) E S f H A hl (by omega) (by omega) m c' y e8
  have go (V : Rove c'.p.ram) (K : (Same c.p.ram c'.p.ram ∧ Arc n c'.p.ram) ∨ (Herd (n + 1) (n + 1) c'.p.ram ∧ Arc (n + 1) c'.p.ram)) :=
    have k := arc_front hn A f.page V.page T F (P e8) hi
    (⟨k.1, k.2, V, K⟩ : _ ∧ _ ∧ _ ∧ _)
  cases N with
  | paused _ V same _ => exact go V (.inl ⟨same, A.same fun i hi => same i (by revert i; decide)⟩)
  | goes _ V Hr _ _ _ =>
    refine go V (.inr ⟨Hr, ?_⟩)
    cases T with
    | paused same => exact (A.same fun i hi => same i (all_cell (by revert i; decide))).wait
    | goes A' _ _ => exact A'
  | hurt _ o => exact absurd e8 o.ne
  | leaves _ o => rcases o with o | o <;> (rw [o] at e8; exact absurd e8 (by decide))
  | grabs _ o _ => rcases o with o | o <;> (rw [o] at e8; exact absurd e8 (by decide))

#print axioms arc_tick
#print axioms Arc.low
#print axioms arc_front
#print axioms arc_rover
end Smb.Level.Surface.Arcs
