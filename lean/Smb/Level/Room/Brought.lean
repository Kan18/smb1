import Smb.Bound.SweepRoomKeepLeg
import Smb.Level.Room.Descent
import Smb.Level.Play.Clock

/-!
# What comes into the bonus room from the surface

The descent and the load leave the cells of `carried` alone, and the digits of the game timer but for one unit, which is taken off
in the handler run that gives control; there `$787` starts again at `$18`. So of `24 * count + $787` at most `$787` is lost, and
nothing if the frames are counted along (`into_room_left`).
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Pipe

/-! ## The load -/

theorem spared_front : spared.all (fun a => !frontCells.contains a && a != 0x778) = true := by native_decide

/-- The first run of the load leaves the cells of `spared` alone. -/
theorem first_keeps {c : Plan.Core} (h : Leaving c) (z : ∀ a ∈ span 0x7A2 5, c.p.ram a = 0) {k : Nat} {d : Plan.Core} (t : Tick pipeSpec c k d) :
    Spared c.p.ram d.p.ram := by
  refine pieces_end (E := Spared c.p.ram) h.enter (fun d b => (first_sent h b).bind ?_) t
  rintro x ⟨code, fit, S⟩
  have J : Spared c.p.ram x.p.ram := fun a ha => by
    have s := List.all_eq_true.1 spared_front a ha
    have l := List.all_eq_true.1 spared_cells a ha
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, bne_iff_ne] at s l
    exact S.same a l.1 s.1 s.2
  have zx : ∀ a ∈ span 0x7A2 5, x.p.ram a = 0 := fun a ha =>
    (J a (List.contains_iff_mem.1 (List.all_eq_true.1 idle_spared a ha))).trans (z a ha)
  refine Reach.here fit.bad (fit.quiet ?_) ⟨code, firstOrder, spares, 60000, firstNode, back, Spared c.p.ram, RoomLoad.firstKept, fun _ h => h,
    holding_spares _, fit.painted idle fun a t ht => idle_mem zx ht, J, fun _ _ _ _ J => J⟩
  native_decide

/-- What the load keeps: from RAM `r` before it. -/
structure Loaded (r : Ram) (v w : UInt8) (c : Plan.Core) : Prop where
  start : RoomStart c
  sized : Sized v w c
  took : Took r c.p.ram

private theorem arrival_control : eqByte RoomLoad.arrival.g 0x0E 8 = true := by native_decide

theorem load_keeps {v w : UInt8} (hv : v < 2) (hw : w < 3) (r : Ram) (z : ∀ a ∈ span 0x7A2 5, r a = 0) (dec : Decimal r) (T start : Nat) :
    Leg pipeSpec T (fun q c => start ≤ q ∧ Leaving c ∧ Sized v w c ∧ Spared r c.p.ram) fun q c => start + 43 ≤ q ∧ Loaded r v w c := by
  have zero {c : Plan.Core} (h : Spared r c.p.ram) : ∀ a ∈ span 0x7A2 5, c.p.ram a = 0 := fun a ha =>
    (h a (List.contains_iff_mem.1 (List.all_eq_true.1 idle_spared a ha))).trans (z a ha)
  have ok := (Bool.and_eq_true_iff.1 (RoomLoad.valid hv hw)).2
  let Inv (q : Nat) (c : Plan.Core) : Prop := On (fallRows v w) (start + 43 - q) c ∧ Spared r c.p.ram
  refine Leg.comp (B := Inv) ?_ ?_
  · refine Leg.of_inv _ (fun _ _ h => h) (fun _ _ _ h => (first_load h.2.1 h.2.2.1).1) fun q c n d _ h t _ => .inr ?_
    have s := h.2.2.2.trans (first_keeps h.2.1 (zero h.2.2.2) t)
    have small : n ≤ 2 := by obtain ⟨_, _, _, _, _, _, _, _, e⟩ := t; omega
    rcases (first_load h.2.1 h.2.2.1).2 n d t with ⟨a, _⟩ | ⟨a, b, r, hr, le, f⟩
    · omega
    · exact .inl ⟨⟨a, b, r, hr, by omega, f⟩, s⟩
  have run {q : Nat} {c : Plan.Core} (h : Inv q c) : Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d →
      Inv (q + n) d ∨ (start + 43 ≤ q + n ∧ Loaded r v w d) := by
    obtain ⟨on, s⟩ := h
    obtain ⟨code, al, x, hx, le, fit⟩ := id on
    obtain ⟨safe, step⟩ := fall_run (List.all_eq_true.1 ok x hx) code al fit
    refine ⟨safe, fun n d t => ?_⟩
    have kept := fall_keeps hv hw on (zero s) (s.decimal dec) t
    rcases step n d t with ⟨a, b⟩ | ⟨a, b, y, hy, le', f⟩
    · obtain ⟨st, sz⟩ := arrived_start hv hw b
      have e8 : d.p.ram 0x0E = 8 := st.fits.byte arrival_control
      refine .inr ⟨by omega, st, sz, ?_⟩
      rcases kept with ⟨_, e | e⟩ | ⟨T, _⟩
      · rw [e8] at e; exact absurd e (by decide)
      · rw [e8] at e; exact absurd e (by decide)
      · exact ⟨fun i hi n1 n2 n3 => (T.same i hi n1 n2 n3).trans (s i hi), T.digits, by rw [← s.count]; exact T.one⟩
    · have next : On (fallRows v w) (start + 43 - (q + n)) d := ⟨a, b, y, hy, by omega, f⟩
      have e := on_waits hv hw next
      refine .inl ⟨next, ?_⟩
      rcases kept with ⟨S, _⟩ | ⟨_, e8⟩
      · exact s.trans S
      · rw [e8] at e; exact absurd e (by decide)
  exact Leg.of_inv _ (fun _ _ h => h) (fun _ _ _ h => (run h).1) fun _ _ n d _ h t _ => (run h).2 n d t

/-! ## From the surface -/

/-- What control in the room keeps of the RAM `r` at the start of the descent. -/
structure Brought (r : Ram) (c : Plan.Core) : Prop where
  size : c.p.ram 0x754 = r 0x754 ∧ c.p.ram 0x756 = r 0x756
  /-- The cells the exit pipe needs have their values. -/
  cells : ∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true
  digits : Decimal c.p.ram
  /-- One unit is gone. -/
  one : count r = count c.p.ram + 1
  /-- And the next one has just begun. -/
  clock : c.p.ram 0x787 = 0x18

/-- On the finer scale (`left`, 24 frames for each unit) only what was left of the unit is lost. -/
theorem Brought.left {r : Ram} {c : Plan.Core} (h : Brought r c) : Play.left r = Play.left c.p.ram + (r 0x787).toNat := by
  have := h.one
  unfold Play.left
  rw [h.clock, show (0x18 : UInt8).toNat = 24 from rfl]; omega

theorem descent_carried : carried.all (fun d => (gAt descent.G d.1).sub d.2 && decide (d.1 < 0x800) && d.1 != 0x772 && d.1 != 0x722) = true := by
  native_decide
theorem arrival_carried : carried.all (fun d => (gAt RoomLoad.arrival.g d.1).sub d.2 ||
    (spared.contains d.1 && d.1 != 0x7F8 && d.1 != 0x7F9 && d.1 != 0x7FA)) = true := by native_decide
theorem idle_carried : (span 0x7A2 5).all (fun a => carried.any fun d => d.1 == a && d.2.sub (.set [0])) = true := by native_decide

theorem Within.carried {c : Plan.Core} (h : Within c) : ∀ d ∈ Smb.Bound.Sweep.carried, d.2.mem (c.p.ram d.1) = true := by
  intro d hd
  have s := List.all_eq_true.1 descent_carried d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at s
  exact VS.sub_sound s.1.1.1 (h d.1 s.1.1.2 s.1.2 s.2)

theorem Within.zero {c : Plan.Core} (h : Within c) : ∀ a ∈ span 0x7A2 5, c.p.ram a = 0 := by
  intro a ha
  obtain ⟨d, hd, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 idle_carried a ha)
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  have := VS.sub_sound e.2 (h.carried d hd)
  rw [e.1] at this; simpa [VS.mem] using this

/-- **Down the pipe and into the room, with what is brought along.** `r` is the RAM at the start of the descent. -/
theorem into_room_with (r : Ram) (dec : Decimal r) (T start : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Sinking c ∧ Untold r c) fun q c => start + 91 ≤ q ∧ RoomStart c ∧ Brought r c := by
  refine Leg.comp (B := fun q c => start + 48 ≤ q ∧ Leaving c ∧ Within c ∧ Untold r c)
    ((descent_leg_with r T start).mono (fun _ _ h => h) fun _ _ _ h => .inl h) ?_
  intro q₀ c₀ ⟨hq, l, wi, un⟩
  have lt := l.sizes
  have same : count c₀.p.ram = count r := by
    unfold count; rw [un 0x7F8 (by decide), un 0x7F9 (by decide), un 0x7FA (by decide)]
  have dec₀ : Decimal c₀.p.ram := ⟨by rw [un _ (by decide)]; exact dec.hundreds, by rw [un _ (by decide)]; exact dec.tens,
    by rw [un _ (by decide)]; exact dec.ones⟩
  refine (leg_level (load_keeps lt.1 lt.2 c₀.p.ram wi.zero dec₀ T (start + 48))).mono
    (A' := fun q c => start + 48 ≤ q ∧ Leaving c ∧ Sized _ _ c ∧ Spared c₀.p.ram c.p.ram) (fun _ _ h => h) (fun _ c _ h => ?_)
    q₀ c₀ ⟨hq, l, ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  obtain ⟨a, b⟩ := h
  refine ⟨by omega, b.start, ⟨b.sized.1.trans (un _ (by decide)), b.sized.2.trans (un _ (by decide))⟩, fun d hd => ?_, b.took.digits,
    by rw [← same]; exact b.took.one, b.start.cells (by simp [startTimers])⟩
  have s := List.all_eq_true.1 arrival_carried d hd
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at s
  rcases s with s | ⟨⟨⟨s, n1⟩, n2⟩, n3⟩
  · exact VS.sub_sound s (b.start.fits.glob d.1)
  · rw [b.took.same d.1 s n1 n2 n3]; exact wi.carried d hd

/-- **The same with the clock**: a bound on `left` plus the frames gone holds on. -/
theorem into_room_left (L T start : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Sinking c ∧ Decimal c.p.ram ∧ c.p.ram 0x787 ≤ 0x18 ∧ L ≤ Play.left c.p.ram + q)
      fun q c => start + 91 ≤ q ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram ∧ L + 67 ≤ Play.left c.p.ram + q := by
  intro q₀ c₀ ⟨hq, s, dec, small, l⟩
  refine (into_room_with c₀.p.ram dec T q₀).mono (A' := fun q c => q₀ ≤ q ∧ Sinking c ∧ Untold c₀.p.ram c) (fun _ _ h => h) (fun q c _ h => ?_)
    q₀ c₀ ⟨Nat.le_refl _, s, fun _ _ => rfl⟩
  obtain ⟨a, b, h⟩ := h
  have := h.left
  have := UInt8.le_iff_toNat_le.1 small
  have e : (0x18 : UInt8).toNat = 24 := rfl
  exact ⟨by omega, b, h.cells, h.digits, by omega⟩

#print axioms into_room_with
#print axioms into_room_left
end Smb.Level.Room
