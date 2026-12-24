import Smb.Level.Room.WalkStatus
import Smb.Level.Play.FromRest

/-!
# The bonus room, any Mario: at least 85 frames to the side pipe, by his horizontal speed alone

`room_leg_slow` has 77, because `Short` lets his speed grow by 2 in every frame. Here the frames are counted by `FromRest`, the potential over all of his speed
cells that the surface uses: the check `launch366_ok` says that he loses at least 9985 (1/256 pixel) against 640 a frame in his first 27 frames from rest. From pixel
24 to pixel 195 that leaves him short after 84 frames, by one unit. The step relation `Paced` allows no better number: a search in C has him 44080 further after 85
frames, and he needs 43776 (the exact loss is 10320).
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Stride
open Smb.Bound.SpeedLink (HC hc pos16)
open Smb.Bound.Opening33 (X readX)
open Smb.Exec.Launch (goal366 frames366 launch366_ok)

/-- `i` frames after a start at rest at pixel 24. -/
abbrev Ramp (i : Nat) (x : X) (p : Nat) : Prop := FromRest frames366 goal366 6144 i x p

theorem Ramp.short {i p : Nat} {x : X} (h : Ramp i x p) (hi : i ≤ 84) : p < 195 * 256 :=
  FromRest.short h (by decide) (by unfold goal366 frames366; omega)

theorem RoomStart.ramp {c : Plan.Core} (h : RoomStart c) : Ramp 0 (readX c.p.ram) (pace c.p.ram) := by
  have b {a : UInt16} {v : UInt8} (e : (gAt RoomLoad.arrival.g a).sub (.set [v]) = true) : c.p.ram a = v := by
    simpa [VS.mem] using VS.sub_sound e (h.fits.glob a)
  refine .start launch366_ok ?_ (Nat.le_of_eq h.rests.2)
  simp only [readX, h.rests.1, b (a := 0x705) (v := 0) (by native_decide), b (a := 0x33) (v := 1) (by native_decide), b (a := 0x45) (v := 0) (by native_decide),
    b (a := 0x700) (v := 0) (by native_decide), b (a := 0x703) (v := 0) (by native_decide)]

/-- `Playing`, and he has run for at most `q - start` frames. -/
structure Ramping (L start q : Nat) (c : Plan.Core) : Prop extends Playing L start q c where
  ramp : ∃ i, start + i ≤ q ∧ Ramp i (readX c.p.ram) (pace c.p.ram)

section
attribute [local irreducible] roomWide keptRoom

theorem RoomStart.ramping {L start q : Nat} {c : Plan.Core} (h1 : start ≤ q) (h2 : RoomStart c) (h3 : ∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true)
    (h4 : Decimal c.p.ram) (h5 : L ≤ Play.left c.p.ram + q) : Ramping L start q c :=
  ⟨⟨h1, h2.entry_wide h4 h3, h2.roams.1, h2.roams.2, h5⟩, 0, h1, h2.ramp⟩

/-- **A frame** of the room: he goes on, or he is in the side pipe 85 frames after the start or later, or he has fallen. -/
theorem Ramping.frame {L T start q : Nat} {c : Plan.Core} (hL : T + 4824 ≤ L) (hq : q < T) (p : Ramping L start q c) {n : Nat} {c' : Plan.Core}
    (k : Tick oneOne c n c') : n = 1 ∧ Entry roomWide.Between c' ∧ (Ramping L start (q + 1) c' ∨
      (c'.p.ram 0x787 ≤ 0x18 ∧ L ≤ Play.left c'.p.ram + (q + 1) ∧ (start + 85 ≤ q + 1 ∧ Siding c' ∨ start + 1 ≤ q + 1 ∧ Dropped c'))) := by
  obtain ⟨rfl, e, w, t⟩ := (wide_frame p.entry p.roams (p.nine hL hq)).2 n c' k
  have s := t.small p.clock
  have l : L ≤ Play.left c'.p.ram + (q + 1) := by have := t.left; have := p.left; omega
  have late := p.late
  obtain ⟨i, hi, r⟩ := p.ramp
  have next (P : Paced (readX c.p.ram) (pace c.p.ram) (readX c'.p.ram) (pace c'.p.ram)) : Ramp (i + 1) (readX c'.p.ram) (pace c'.p.ram) := r.move launch366_ok P
  refine ⟨rfl, e, ?_⟩
  cases w with
  | roams h P => exact .inl ⟨⟨by omega, e, h, s, l⟩, i + 1, by omega, next (P _ (.inl rfl))⟩
  | pipe two stands high way hale far P =>
    refine .inr ⟨s, l, .inl ⟨?_, siding_of e two stands high way s (by omega)⟩⟩
    refine Nat.le_of_not_lt fun lt => ?_
    have sh := (next P).short (by omega)
    have q0 := shown_le (hc c'.p.ram) hale.firm.shown (wide_world e.ram.mem)
    unfold place at far
    rcases q0 with q0 | q0
    · rw [q0] at far; exact absurd far.2 (by decide)
    · have q0 := UInt32.le_iff_toNat_le.1 q0
      rw [UInt32.toNat_mul] at q0
      unfold pace at sh
      simp at q0
      omega
  | fell six => exact .inr ⟨s, l, .inr ⟨by omega, dropped_of e six⟩⟩

/-- **The bonus room, any Mario**: 85 frames at least to the side pipe. `room_leg_slow` with 85 in place of 77. -/
theorem room_leg_ramp (L T start : Nat) (hL : T + 4824 ≤ L) :
    Leg oneOne T
      (fun q c => start ≤ q ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram ∧ L ≤ Play.left c.p.ram + q)
      (fun q c => c.p.ram 0x787 ≤ 0x18 ∧ L ≤ Play.left c.p.ram + q ∧ (start + 85 ≤ q ∧ Siding c ∨ start + 1 ≤ q ∧ Dropped c)) := by
  refine Leg.of_inv (Ramping L start) ?_ ?_ ?_
  · rintro q c ⟨h1, h2, h3, h4, h5⟩
    exact h2.ramping h1 h3 h4 h5
  · intro q c hq p
    exact (wide_frame p.entry p.roams (p.nine hL hq)).1
  · intro q c n c' hq p k hn
    obtain ⟨rfl, _, h⟩ := p.frame hL hq k
    exact h

/-- **The bonus room, small Mario with status 0**: 85 frames at least to the side pipe, and his status is still 0 there. `room_leg_slow_status` with 85. -/
theorem room_leg_ramp_status (L T start : Nat) (hL : T + 4824 ≤ L) :
    Leg oneOne T
      (fun q c => start ≤ q ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram ∧ L ≤ Play.left c.p.ram + q ∧ Small c.p.ram ∧
        c.p.ram 0x756 = 0)
      (fun q c => c.p.ram 0x787 ≤ 0x18 ∧ L ≤ Play.left c.p.ram + q ∧ (start + 85 ≤ q ∧ Siding c ∧ c.p.ram 0x756 = 0 ∨ start + 1 ≤ q ∧ Dropped c)) := by
  refine Leg.of_inv (fun q c => Ramping L start q c ∧ c.p.ram 0x756 = 0) ?_ ?_ ?_
  · rintro q c ⟨h1, h2, h3, h4, h5, _, z⟩
    exact ⟨h2.ramping h1 h3 h4 h5, z⟩
  · intro q c hq p
    exact (wide_frame p.1.entry p.1.roams (p.1.nine hL hq)).1
  · intro q c n c' hq pz k hn
    obtain ⟨p, z⟩ := pz
    obtain ⟨rfl, e, h⟩ := p.frame hL hq k
    have z' := status_stays p.entry p.roams z k e
    rcases h with h | ⟨s, l, ⟨h, d⟩ | h⟩
    · exact .inl ⟨h, z'⟩
    · exact .inr ⟨s, l, .inl ⟨h, d, z'⟩⟩
    · exact .inr ⟨s, l, .inr h⟩
end

#print axioms room_leg_ramp
#print axioms room_leg_ramp_status
end Smb.Level.Room
