import Smb.Level.Room.PlungeFrame
import Smb.Level.Room.WideSlow

/-!
# The bonus room, any Mario: at least 96 frames to the side pipe

`room_leg_ramp` has 85, by his horizontal speed alone, as if he ran from the first frame on. But he comes in at height 48 and falls for 34 frames, and in
the air he speeds up by only about 0.6 a frame. Here the first 33 frames in which he moves are followed exactly (`Plunged`), and after them, or
once he is back at the wall, he is counted by `Short` as in `room_leg_slow`.
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Stride
open Smb.Bound.SpeedLink (HC hc pos16)
open Smb.Bound.Opening33 (readX)
open Smb.Goal.BonusDP

private theorem shaft_empty : plungeCells.all (fun d => (gAt RoomLoad.arrival.g d.1).sub d.2) = true := by native_decide

theorem plungeAir_zero : plungeAir 0 = ⟨cat 48 104, cat 2 88, 40, 40⟩ := rfl

theorem RoomStart.plunged {c : Plan.Core} (h : RoomStart c) : Plunged 0 c.p.ram := by
  have b {a : UInt16} {v : UInt8} (e : (gAt RoomLoad.arrival.g a).sub (.set [v]) = true) : c.p.ram a = v := by
    simpa [VS.mem] using VS.sub_sound e (h.fits.glob a)
  refine ⟨b (by native_decide), b (by native_decide), ?_, ?_⟩
  · rw [plungeAir_zero]
    simp only [airOf, b (a := 0xCE) (v := 48) (by native_decide), b (a := 0x416) (v := 104) (by native_decide), b (a := 0x9F) (v := 2) (by native_decide),
      b (a := 0x433) (v := 88) (by native_decide), b (a := 0x709) (v := 40) (by native_decide), b (a := 0x70A) (v := 40) (by native_decide)]
  · rw [h.rests.2]
    have e : ofX (readX c.p.ram) = ⟨0, 0, 1, 0, 0, 0⟩ := by
      simp only [ofX, readX, h.rests.1, b (a := 0x705) (v := 0) (by native_decide), b (a := 0x33) (v := 1) (by native_decide),
        b (a := 0x45) (v := 0) (by native_decide), b (a := 0x700) (v := 0) (by native_decide), b (a := 0x703) (v := 0) (by native_decide)]
    rw [e]; exact table_parts.2.2

/-- Play in the room, `q` frames in: still in the fall, or too far to the left up to frame 95. -/
structure Coming (L start q : Nat) (c : Plan.Core) : Prop extends Playing L start q c where
  way : (Entry plunge.Between c ∧ ∃ i, start + i ≤ q ∧ i ≤ 33 ∧ Plunged i c.p.ram) ∨
    ∀ rem, q + rem < start + 96 → Short rem (c.p.ram 0x57) (pace c.p.ram)

section
attribute [local irreducible] roomWide keptRoom plunge

theorem RoomStart.entry_plunge {c : Plan.Core} (h : RoomStart c) (e : Entry roomWide.Between c) : Entry plunge.Between c := by
  have m : plunge.Mem c.p.ram := by
    have p := painted (A := roomWide) (l := plungeCells) e.ram.mem fun d hd => VS.sub_sound (List.all_eq_true.1 shaft_empty d hd) (h.fits.glob d.1)
    unfold plunge; exact p
  exact { e with ram := ⟨m, e.ram.two, e.ram.decimal⟩ }

/-- **A frame** of the room. -/
theorem Coming.frame {L T start q : Nat} {c : Plan.Core} (hL : T + 4824 ≤ L) (hq : q < T) (p : Coming L start q c) {n : Nat} {c' : Plan.Core}
    (k : Tick oneOne c n c') : n = 1 ∧ Entry roomWide.Between c' ∧ (Coming L start (q + 1) c' ∨
      (c'.p.ram 0x787 ≤ 0x18 ∧ L ≤ Play.left c'.p.ram + (q + 1) ∧ (start + 96 ≤ q + 1 ∧ Siding c' ∨ start + 1 ≤ q + 1 ∧ Dropped c'))) := by
  obtain ⟨rfl, e, w, t⟩ := (wide_frame p.entry p.roams (p.nine hL hq)).2 n c' k
  have s := t.small p.clock
  have l : L ≤ Play.left c'.p.ram + (q + 1) := by have := t.left; have := p.left; omega
  have late := p.late
  refine ⟨rfl, e, ?_⟩
  -- the fall goes on
  by_cases fall : ∃ i, Entry plunge.Between c ∧ start + i ≤ q ∧ Plunging i c.p.ram
  · obtain ⟨i, e0, hi, d⟩ := fall
    obtain ⟨e1, e8, f⟩ := plunge_frame e0 p.roams (p.nine hL hq) d k
    have early := d.early
    cases w with
    | roams h _ =>
      refine .inl ⟨⟨by omega, e, h, s, l⟩, .inl ⟨e1, ?_⟩⟩
      rcases f with f | f
      · exact ⟨i, by omega, by omega, f⟩
      · exact ⟨i + 1, by omega, by omega, f⟩
    | pipe two => rw [e8] at two; exact absurd two (by decide)
    | fell six => rw [e8] at six; exact absurd six (by decide)
  -- from here on he is only counted
  have short : ∀ rem, q + rem < start + 96 → Short rem (c.p.ram 0x57) (pace c.p.ram) := by
    rcases p.way with ⟨e0, i, h1, h2, f⟩ | h
    · intro rem hr
      refine f.place.short h2 ?_ (by omega)
      rcases Nat.lt_or_eq_of_le h2 with lt | eq
      · exact .inl (Nat.lt_of_not_le fun far => fall ⟨i, e0, h1, lt, far, f⟩)
      · exact .inr eq
    · exact h
  have ok := p.roams.hale.firm.speed
  have next {rem : Nat} (h : q + 1 + rem < start + 96) (P : Paced (readX c.p.ram) (pace c.p.ram) (readX c'.p.ram) (pace c'.p.ram)) :
      Short rem (c'.p.ram 0x57) (pace c'.p.ram) :=
    Short.move (x := readX c.p.ram) (x' := readX c'.p.ram) ok (short (rem + 1) (by omega)) P
  cases w with
  | roams h P => exact .inl ⟨⟨by omega, e, h, s, l⟩, .inr fun rem hr => next hr (P _ (.inl rfl))⟩
  | pipe two stands high way hale far P =>
    refine .inr ⟨s, l, .inl ⟨?_, siding_of e two stands high way s (by omega)⟩⟩
    refine Nat.le_of_not_lt fun lt => ?_
    have sh := next (rem := 0) (by omega) P
    have q0 := shown_le (hc c'.p.ram) hale.firm.shown (wide_world e.ram.mem)
    unfold place at far
    rcases q0 with q0 | q0
    · rw [q0] at far; exact absurd far.2 (by decide)
    · have q0 := UInt32.le_iff_toNat_le.1 q0
      rw [UInt32.toNat_mul] at q0
      have z : rampOf (c'.p.ram 0x57) 0 = 0 := rfl
      have nd : need = 49920 := rfl
      unfold Short at sh
      rw [z, nd] at sh
      unfold pace at sh
      simp at q0
      omega
  | fell six => exact .inr ⟨s, l, .inr ⟨by omega, dropped_of e six⟩⟩

/-- **The bonus room, any Mario**: 96 frames at least to the side pipe. `room_leg_ramp` with 96 in place of 85. -/
theorem room_leg_plunge (L T start : Nat) (hL : T + 4824 ≤ L) :
    Leg oneOne T
      (fun q c => start ≤ q ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram ∧ L ≤ Play.left c.p.ram + q)
      (fun q c => c.p.ram 0x787 ≤ 0x18 ∧ L ≤ Play.left c.p.ram + q ∧ (start + 96 ≤ q ∧ Siding c ∨ start + 1 ≤ q ∧ Dropped c)) := by
  refine Leg.of_inv (Coming L start) ?_ ?_ ?_
  · rintro q c ⟨h1, h2, h3, h4, h5⟩
    have e := h2.entry_wide h4 h3
    exact ⟨⟨h1, e, h2.roams.1, h2.roams.2, h5⟩, .inl ⟨h2.entry_plunge e, 0, h1, by decide, h2.plunged⟩⟩
  · intro q c hq p
    exact (wide_frame p.entry p.roams (p.nine hL hq)).1
  · intro q c n c' hq p k hn
    obtain ⟨rfl, _, h⟩ := p.frame hL hq k
    exact h
end

#print axioms room_leg_plunge
end Smb.Level.Room
