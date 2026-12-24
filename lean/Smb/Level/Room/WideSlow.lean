import Smb.Level.Room.WideLeg
import Smb.Level.Room.WideFar

/-!
# The bonus room, any Mario: at least 77 frames to the side pipe, by his horizontal speed alone

He starts at rest at pixel 24 and is at pixel 195 or further right when he gets into the mouth (`Went.pipe`). `Short` counts what is left.
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Stride
open Smb.Bound.SpeedLink (HC hc pos16)
open Smb.Bound.Opening33 (readX)
open Smb.Goal.BonusDP

theorem from_rest : ∀ rem, rem < 77 → Short rem 0 6144 := by unfold Short; decide

theorem RoomStart.rests {c : Plan.Core} (h : RoomStart c) : c.p.ram 0x57 = 0 ∧ pace c.p.ram = 6144 := by
  have b {a : UInt16} {v : UInt8} (e : (gAt RoomLoad.arrival.g a).sub (.set [v]) = true) : c.p.ram a = v := by
    simpa [VS.mem] using VS.sub_sound e (h.fits.glob a)
  have e6D : c.p.ram 0x6D = 0 := b (by native_decide)
  have e86 : c.p.ram 0x86 = 24 := b (by native_decide)
  have e40 : c.p.ram 0x400 = 0 := b (by native_decide)
  have eLp : c.p.ram 0x71A = 0 := b (by native_decide)
  have eLx : c.p.ram 0x71C = 0 := b (by native_decide)
  refine ⟨b (by native_decide), ?_⟩
  simp only [pace, q32, HC.D, HC.P, HC.L, hc, eLp, eLx, e6D, e86, e40]; decide

/-- `Playing`, and before frame `N` he is too far to the left. -/
structure Running (L start N q : Nat) (c : Plan.Core) : Prop extends Playing L start q c where
  short : ∀ rem, q + rem < start + N → Short rem (c.p.ram 0x57) (pace c.p.ram)

section
attribute [local irreducible] roomWide keptRoom
/-- **The bonus room, any Mario**: 77 frames at least to the side pipe. -/
theorem room_leg_slow (L T start : Nat) (hL : T + 4824 ≤ L) :
    Leg oneOne T
      (fun q c => start ≤ q ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram ∧ L ≤ Play.left c.p.ram + q)
      (fun q c => c.p.ram 0x787 ≤ 0x18 ∧ L ≤ Play.left c.p.ram + q ∧ (start + 77 ≤ q ∧ Siding c ∨ start + 1 ≤ q ∧ Dropped c)) := by
  refine Leg.of_inv (Running L start 77) ?_ ?_ ?_
  · rintro q c ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨h1, h2.entry_wide h4 h3, h2.roams.1, h2.roams.2, h5⟩, fun rem h => ?_⟩
    rw [h2.rests.1, h2.rests.2]; exact from_rest rem (by omega)
  · intro q c hq p
    exact (wide_frame p.entry p.roams (p.nine hL hq)).1
  · intro q c n c' hq p k hn
    obtain ⟨rfl, e, w, t⟩ := (wide_frame p.entry p.roams (p.nine hL hq)).2 n c' k
    have s := t.small p.clock
    have l : L ≤ Play.left c'.p.ram + (q + 1) := by have := t.left; have := p.left; omega
    have late := p.late
    have ok := p.roams.hale.firm.speed
    have next {rem : Nat} (h : q + 1 + rem < start + 77) (P : Paced (readX c.p.ram) (pace c.p.ram) (readX c'.p.ram) (pace c'.p.ram)) :
        Short rem (c'.p.ram 0x57) (pace c'.p.ram) :=
      Short.move (x := readX c.p.ram) (x' := readX c'.p.ram) ok (p.short (rem + 1) (by omega)) P
    cases w with
    | roams h P => exact .inl ⟨⟨by omega, e, h, s, l⟩, fun rem hr => next hr (P _ (.inl rfl))⟩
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
end

#print axioms room_leg_slow
end Smb.Level.Room
