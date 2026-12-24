import Smb.Bound.SweepRoomPhaseLeg
import Smb.Bound.SweepRoomTurnLeg
import Smb.Level.Room.DescentPhase
import Smb.Level.Room.Brought

/-!
# The phase `$77F` from the surface into the bonus room

`load_turn`: of the load's charges, the first run's second one does not move `$77F` (the run clears the area), and at least 42 runs
move it. With the descent's 48 that makes 90 moves and one charge without, 91 in all (`into_room_phased`).
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Pipe

/-! ## The load -/

theorem first_ranks : RoomLoad.base.all (fun r => decide (r.1 ≤ 41)) = true := by native_decide
theorem arrival_enter : (entryOk RoomLoad.arrival && Smb.Bound.Sweep.quiet RoomLoad.arrival.g && eqByte RoomLoad.arrival.g 0x0E 8) = true := by native_decide

/-- **The first run of the load** moves `$77F`, if `$747` is 0. -/
theorem first_moves {c : Plan.Core} (h : Leaving c) (free : c.p.ram 0x747 = 0) (small : c.p.ram 0x77F ≤ 0x14) {n : Nat} {d : Plan.Core}
    (t : Tick pipeSpec c n d) : d.p.ram 0x77F = phaseDown (c.p.ram 0x77F) ∧ InRank (phaseRows RoomLoad.base) 41 0 d.p.ram := by
  have e := pieces_end (E := Turned (InRank (phaseRows RoomLoad.base) 41 0) (fun _ => False) (c.p.ram 0x77F)) h.enter
    (fun d b => (first_sent h b).bind ?_) t
  · exact e.resolve_right fun h => h.2
  rintro x ⟨code, fit, S⟩
  refine (Reach.halt (J := fun r => ∀ i, (i != 0x77F && i != 0x747) = false → r i = x.p.ram i) RoomLoad.firstPhased
    (fun m h => (Bool.and_eq_true_iff.1 h).1) (holding_writes x.p.ram) code S.here.nmiOff fit fun _ _ => rfl).bind ?_
  rintro y ⟨code', off', J, m, h, f, _⟩
  have y7 : y.p.ram 0x747 = 0 := (J _ (by decide)).trans ((S.same _ (by decide) (by decide) (by decide)).trans free)
  have yF : y.p.ram 0x77F = c.p.ram 0x77F := (J _ (by decide)).trans (S.same _ (by decide) (by decide) (by decide))
  have f' : Fits (unfrozen m.node) y.p := f.painted [(0x747, .set [0])] fun a t ht => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 ht)
    rw [y7]; rfl
  have go := tocks_go (Bool.and_eq_true_iff.1 h).2 code' off' f' (by rw [yF]; exact small)
  rw [yF] at go
  refine go.mono fun e p => ?_
  exact p.ends (fun _ h => h) (fun m r h f => inRank_sound m r h f) fun _ _ h _ => Bool.noConfusion h

theorem moves_all {b : Ranked} (h : b ∈ RoomLoad.base) : ∃ y ∈ phaseRows RoomLoad.base, y.2 = b.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
  have hj : i < (phaseRows RoomLoad.base).length := by rw [moves_length]; rwa [base_length] at hi
  exact ⟨_, List.getElem_mem hj, by simp [phaseRows]⟩

/-- A state in a mask of the load is in one of `phaseRows`. -/
theorem on_moves {v w : UInt8} (hv : v < 2) (hw : w < 3) {j : Nat} {c : Plan.Core} (h : On (fallRows v w) j c) : On (phaseRows RoomLoad.base) 0 c := by
  obtain ⟨code, al, r, hr, _, fit⟩ := h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
  obtain ⟨y, hy, e⟩ := moves_all hb
  exact ⟨code, al, y, hy, Nat.zero_le _, by rw [e]; exact sized_base hv hw hb fit⟩

/-- Control is not in a mask of the load. -/
theorem arrived_apart {c : Plan.Core} (h : RoomStart c) {d k : Nat} (l : InRank (phaseRows RoomLoad.base) d k c.p.ram) : False := by
  have a := arrival_enter
  simp only [Bool.and_eq_true] at a
  have e := h.fits.enter a.1.1 h.code h.aligned (h.fits.quiet a.1.2)
  have e8 : c.p.ram 0x0E = 8 := h.fits.byte a.2
  rcases moves_waits (l.on h.code h.aligned ⟨e.pc, e.sp, e.flags, e.i, e.bad⟩) with x | x <;> rw [e8] at x <;> exact absurd x (by decide)

/-- The first run of the load leaves `$753` alone. -/
theorem first_turns {c : Plan.Core} (h : Leaving c) {k : Nat} {d : Plan.Core} (t : Tick pipeSpec c k d) : d.p.ram 0x753 = c.p.ram 0x753 := by
  refine pieces_end (E := fun r => r 0x753 = c.p.ram 0x753) h.enter (fun d b => (first_sent h b).bind ?_) t
  rintro x ⟨code, fit, S⟩
  refine Reach.here fit.bad (fit.quiet ?_) ⟨code, firstOrder, leavesTurn, 60000, Smb.Bound.Sweep.leaving, back, (fun r => r 0x753 = c.p.ram 0x753),
    RoomLoad.firstTurned, fun _ h => h, holding_turn _, fit, S.same _ (by decide) (by decide) (by decide), fun _ _ _ _ J => J⟩
  native_decide

theorem load_turn {v w : UInt8} (hv : v < 2) (hw : w < 3) (r : Ram) (z : ∀ a ∈ span 0x7A2 5, r a = 0) (dec : Decimal r) (u : UInt8) (P : Prop) (N E T start : Nat) :
    Leg pipeSpec T (fun q c => start ≤ q ∧ Leaving c ∧ Sized v w c ∧ Spared r c.p.ram ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x753 = u ∧ (P → Phased N E q c.p.ram))
      fun q c => start + 43 ≤ q ∧ Loaded r v w c ∧ c.p.ram 0x753 = u ∧ (P → Phased (N + 42) (E + 1) q c.p.ram) := by
  have zero {c : Plan.Core} (h : Spared r c.p.ram) : ∀ a ∈ span 0x7A2 5, c.p.ram a = 0 := fun a ha =>
    (h a (List.contains_iff_mem.1 (List.all_eq_true.1 idle_spared a ha))).trans (z a ha)
  have ok := (Bool.and_eq_true_iff.1 (RoomLoad.valid hv hw)).2
  let Inv (q : Nat) (c : Plan.Core) : Prop := (On (fallRows v w) (start + 43 - q) c ∧ Spared r c.p.ram ∧ c.p.ram 0x753 = u) ∧
    (P → ∃ m M, On (phaseRows RoomLoad.base) m c ∧ Phased M (E + 1) q c.p.ram ∧ N + 42 ≤ M + m)
  refine Leg.comp (B := Inv) ?_ ?_
  · refine Leg.of_inv _ (fun _ _ h => h) (fun _ _ _ h => (first_load h.2.1 h.2.2.1).1) fun q c n d _ h t _ => .inr ?_
    obtain ⟨hq, l, sz, sp, free, tu, ph⟩ := h
    have tn := (first_turns l t).trans tu
    have s := sp.trans (first_keeps l (zero sp) t)
    have small : n ≤ 2 := by obtain ⟨_, _, _, _, _, _, _, _, e⟩ := t; omega
    rcases (first_load l sz).2 n d t with ⟨a, _⟩ | on
    · omega
    · have two : n = 2 := by
        obtain ⟨_, _, y, hy, le, _⟩ := on
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
        have := of_decide_eq_true (List.all_eq_true.1 first_ranks b hb)
        have le : 43 - n ≤ b.1 := le
        omega
      subst two
      refine .inl ⟨⟨?_, s, tn⟩, fun hp => ?_⟩
      · obtain ⟨a, b, r, hr, le, f⟩ := on
        exact ⟨a, b, r, hr, by omega, f⟩
      · obtain ⟨mv, ld⟩ := first_moves l free (ph hp).small t
        exact ⟨41, N + 1, ld.on on.1 on.2.1 (on_like hv hw on), (ph hp).moved mv 1, by omega⟩
  have run {q : Nat} {c : Plan.Core} (h : Inv q c) : Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d →
      Inv (q + n) d ∨ (start + 43 ≤ q + n ∧ Loaded r v w d ∧ d.p.ram 0x753 = u ∧ (P → Phased (N + 42) (E + 1) (q + n) d.p.ram)) := by
    obtain ⟨⟨on, s, tu⟩, phase⟩ := h
    obtain ⟨code, al, x, hx, le, fit⟩ := id on
    obtain ⟨safe, step⟩ := fall_run (List.all_eq_true.1 ok x hx) code al fit
    refine ⟨safe, fun n d t => ?_⟩
    have tn := (turn_run hv hw on t).trans tu
    have kept := fall_keeps hv hw on (zero s) (s.decimal dec) t
    rcases step n d t with ⟨a, b⟩ | ⟨a, b, y, hy, le', f⟩
    · obtain ⟨st, sz⟩ := arrived_start hv hw b
      have e8 : d.p.ram 0x0E = 8 := st.fits.byte (Bool.and_eq_true_iff.1 arrival_enter).2
      refine .inr ⟨by omega, ⟨st, sz, ?_⟩, tn, fun hp => ?_⟩
      · rcases kept with ⟨_, e | e⟩ | ⟨T, _⟩
        · rw [e8] at e; exact absurd e (by decide)
        · rw [e8] at e; exact absurd e (by decide)
        · exact ⟨fun i hi n1 n2 n3 => (T.same i hi n1 n2 n3).trans (s i hi), T.digits, by rw [← s.count]; exact T.one⟩
      · obtain ⟨m, M, onM, ph, enough⟩ := phase hp
        obtain ⟨rfl, i, hi, turned⟩ := move_run onM ph.small t
        rcases turned with ⟨mv, few | l⟩ | ⟨_, l⟩
        · exact (ph.moved mv 0).mono (by omega) (by omega)
        · exact (arrived_apart st l).elim
        · exact (arrived_apart st l).elim
    · have next : On (fallRows v w) (start + 43 - (q + n)) d := ⟨a, b, y, hy, by omega, f⟩
      have like := on_like hv hw next
      have e := on_waits hv hw next
      refine .inl ⟨⟨next, ?_, tn⟩, fun hp => ?_⟩
      · rcases kept with ⟨S, _⟩ | ⟨_, e8⟩
        · exact s.trans S
        · rw [e8] at e; exact absurd e (by decide)
      · obtain ⟨m, M, onM, ph, enough⟩ := phase hp
        obtain ⟨rfl, i, hi, turned⟩ := move_run onM ph.small t
        rcases turned with ⟨mv, few | l⟩ | ⟨st, l⟩
        · exact ⟨0, M + 1, on_moves hv hw next, ph.moved mv 0, by omega⟩
        · exact ⟨i - 1, M + 1, l.on a b like, ph.moved mv 0, by omega⟩
        · exact ⟨i, M, l.on a b like, (ph.stayed st 1).mono (Nat.le_refl _) (by omega), by omega⟩
  exact Leg.of_inv _ (fun _ _ h => h) (fun _ _ _ h => (run h).1) fun _ _ n d _ h t _ => (run h).2 n d t

/-! ## From the surface -/

theorem into_room_turn_with (r : Ram) (dec : Decimal r) (u : UInt8) (P : Prop) (N E T start : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Sinking c ∧ Untold r c ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x753 = u ∧ (P → Phased N E q c.p.ram))
      fun q c => start + 91 ≤ q ∧ RoomStart c ∧ Brought r c ∧ c.p.ram 0x753 = u ∧ (P → Phased (N + 90) (E + 1) q c.p.ram) := by
  refine Leg.comp (B := fun q c => start + 48 ≤ q ∧ Leaving c ∧ Within c ∧ Untold r c ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x753 = u ∧ (P → Phased (N + 48) E q c.p.ram))
    ((descent_turn r u P N E T start).mono (fun _ _ h => h) fun _ _ _ h => .inl h) ?_
  intro q₀ c₀ ⟨hq, l, wi, un, free, tu, ph⟩
  have lt := l.sizes
  have same : count c₀.p.ram = count r := by
    unfold count; rw [un 0x7F8 (by decide), un 0x7F9 (by decide), un 0x7FA (by decide)]
  have dec₀ : Decimal c₀.p.ram := ⟨by rw [un _ (by decide)]; exact dec.hundreds, by rw [un _ (by decide)]; exact dec.tens,
    by rw [un _ (by decide)]; exact dec.ones⟩
  refine (leg_level (load_turn lt.1 lt.2 c₀.p.ram wi.zero dec₀ u P (N + 48) E T (start + 48))).mono
    (A' := fun q c => start + 48 ≤ q ∧ Leaving c ∧ Sized _ _ c ∧ Spared c₀.p.ram c.p.ram ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x753 = u ∧ (P → Phased (N + 48) E q c.p.ram))
    (fun _ _ h => h) (fun _ c _ h => ?_) q₀ c₀ ⟨hq, l, ⟨rfl, rfl⟩, fun _ _ => rfl, free, tu, ph⟩
  obtain ⟨a, b, tu, p⟩ := h
  refine ⟨by omega, b.start, ⟨⟨b.sized.1.trans (un _ (by decide)), b.sized.2.trans (un _ (by decide))⟩, fun d hd => ?_, b.took.digits,
    by rw [← same]; exact b.took.one, b.start.cells (by simp [startTimers])⟩, tu, fun hp => (p hp).mono (by omega) (by omega)⟩
  have s := List.all_eq_true.1 arrival_carried d hd
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at s
  rcases s with s | ⟨⟨⟨s, n1⟩, n2⟩, n3⟩
  · exact VS.sub_sound s (b.start.fits.glob d.1)
  · rw [b.took.same d.1 s n1 n2 n3]; exact wi.carried d hd

/-- **From the first frame of the descent to control in the room, with the clock, the phase, his size and whose turn it is.** Of the 91 charges at
least, 90 move `$77F` and one does not. `P` as in `descent_turn`. -/
theorem into_room_turn (v w u : UInt8) (P : Prop) (L N E T start : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Sinking c ∧ Decimal c.p.ram ∧ c.p.ram 0x787 ≤ 0x18 ∧ L ≤ Play.left c.p.ram + q ∧
        c.p.ram 0x747 = 0 ∧ (P → Phased N E q c.p.ram) ∧ c.p.ram 0x754 = v ∧ c.p.ram 0x756 = w ∧ c.p.ram 0x753 = u)
      fun q c => (start + 91 ≤ q ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram ∧ L + 67 ≤ Play.left c.p.ram + q ∧
        (P → Phased (N + 90) (E + 1) q c.p.ram)) ∧ c.p.ram 0x754 = v ∧ c.p.ram 0x756 = w ∧ c.p.ram 0x753 = u := by
  intro q₀ c₀ ⟨hq, s, dec, small, l, free, ph, hv, hw, hu⟩
  refine (into_room_turn_with c₀.p.ram dec u P N E T q₀).mono
    (A' := fun q c => q₀ ≤ q ∧ Sinking c ∧ Untold c₀.p.ram c ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x753 = u ∧ (P → Phased N E q c.p.ram)) (fun _ _ h => h) (fun q c _ h => ?_)
    q₀ c₀ ⟨Nat.le_refl _, s, fun _ _ => rfl, free, hu, ph⟩
  obtain ⟨a, b, h, t, p⟩ := h
  have := h.left
  have := UInt8.le_iff_toNat_le.1 small
  have e : (0x18 : UInt8).toNat = 24 := rfl
  exact ⟨⟨by omega, b, h.cells, h.digits, by omega, p⟩, h.size.1.trans hv, h.size.2.trans hw, t⟩

/-- The same without the last three cells. -/
theorem into_room_phased (L N E T start : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Sinking c ∧ Decimal c.p.ram ∧ c.p.ram 0x787 ≤ 0x18 ∧ L ≤ Play.left c.p.ram + q ∧
        c.p.ram 0x747 = 0 ∧ Phased N E q c.p.ram)
      fun q c => start + 91 ≤ q ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram ∧ L + 67 ≤ Play.left c.p.ram + q ∧
        Phased (N + 90) (E + 1) q c.p.ram :=
  fun q₀ c₀ ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ((into_room_turn (c₀.p.ram 0x754) (c₀.p.ram 0x756) (c₀.p.ram 0x753) True L N E T start).mono (fun _ _ h => h)
    fun _ _ _ ⟨⟨a, b, c, d, e, f⟩, _⟩ => ⟨a, b, c, d, e, f trivial⟩) q₀ c₀ ⟨h1, h2, h3, h4, h5, h6, fun _ => h7, rfl, rfl, rfl⟩

#print axioms into_room_turn
#print axioms into_room_phased
end Smb.Level.Room
