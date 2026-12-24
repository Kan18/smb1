import Smb.Level.Room.StatusCheck
import Smb.Level.Room.WalkSharp

/-!
# Small Mario comes out of the bonus room with status 0

`status_stays`: a handler run in the room from normal control with `$756 = 0` leaves it 0, by the check in `StatusCheck`. With it the legs of the room keep the status.
-/
namespace Smb.Level.Room
open Smb.Bound.SpeedLink (HC hc pos16)
open Smb.Bound.Opening33 (readX)
open Smb.Goal.BonusDP
open Smb.Bound.Sweep Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Stride

private theorem status_spec : statusRoom.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
private theorem status_ext : statusRoom.ext.size = 0 := by native_decide

section
attribute [local irreducible] roomWide keptRoom

/-- **One handler run**: status 0 stays. -/
theorem status_stays {c : Plan.Core} (e : Entry roomWide.Between c) (h : Roams c.p.ram) (z : c.p.ram 0x756 = 0) {n : Nat} {c' : Plan.Core}
    (t : Tick oneOne c n c') (e' : Entry roomWide.Between c') : c'.p.ram 0x756 = 0 := by
  have k := wide_kept_entry e
  have p : statusRoom.Mem c.p.ram := by
    have m := painted (l := [(0x756, .set [0])]) k.ram.mem fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, z]
    exact ⟨m.base, m.glob, m.rel⟩
  have s : Entry statusRoom.Between c := { k with ram := ⟨p, k.ram.two, k.ram.decimal⟩ }
  rw [← status_spec] at t
  obtain ⟨_, r⟩ := (Area.handler (js := []) status_start status_frame (fun i hi => absurd hi (by rw [status_ext]; omega)) s
    (fun x hx => by rw [List.mem_singleton.1 hx]; simp [VS.mem, h.eight]) (Area.no_exit rfl c) trivial).2 n c' t
  rcases r.ram with ⟨b, _⟩ | o
  · have g := b.mem.glob 0x756
    have q : (gAt statusRoom.G 0x756).sub (.set [0]) = true := by native_decide
    simpa [VS.mem] using VS.sub_sound q g
  · have := e'.ram.mem.base.2.1
    rw [o.late.task] at this; cases this

/-- **The bonus room, small Mario with status 0**: 77 frames at least to the side pipe, and his status is still 0 there. His size and the player are not used. -/
theorem room_leg_slow_status (L T start : Nat) (hL : T + 4824 ≤ L) :
    Leg oneOne T
      (fun q c => start ≤ q ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram ∧ L ≤ Play.left c.p.ram + q ∧ Small c.p.ram ∧
        c.p.ram 0x756 = 0)
      (fun q c => c.p.ram 0x787 ≤ 0x18 ∧ L ≤ Play.left c.p.ram + q ∧ (start + 77 ≤ q ∧ Siding c ∧ c.p.ram 0x756 = 0 ∨ start + 1 ≤ q ∧ Dropped c)) := by
  refine Leg.of_inv (fun q c => Running L start 77 q c ∧ c.p.ram 0x756 = 0) ?_ ?_ ?_
  · rintro q c ⟨h1, h2, h3, h4, h5, _, z⟩
    refine ⟨⟨⟨h1, h2.entry_wide h4 h3, h2.roams.1, h2.roams.2, h5⟩, fun rem h => ?_⟩, z⟩
    rw [h2.rests.1, h2.rests.2]; exact from_rest rem (by omega)
  · intro q c hq p
    exact (wide_frame p.1.entry p.1.roams (p.1.nine hL hq)).1
  · intro q c n c' hq pz k hn
    obtain ⟨p, z⟩ := pz
    obtain ⟨rfl, e, w, t⟩ := (wide_frame p.entry p.roams (p.nine hL hq)).2 n c' k
    have z' := status_stays p.entry p.roams z k e
    have s := t.small p.clock
    have l : L ≤ Play.left c'.p.ram + (q + 1) := by have := t.left; have := p.left; omega
    have late := p.late
    have next {rem : Nat} (h : q + 1 + rem < start + 77) (P : Paced (readX c.p.ram) (pace c.p.ram) (readX c'.p.ram) (pace c'.p.ram)) :
        Short rem (c'.p.ram 0x57) (pace c'.p.ram) :=
      Short.move (x := readX c.p.ram) (x' := readX c'.p.ram) p.roams.hale.firm.speed (p.short (rem + 1) (by omega)) P
    cases w with
    | roams h P => exact .inl ⟨⟨⟨by omega, e, h, s, l⟩, fun rem hr => next hr (P _ (.inl rfl))⟩, z'⟩
    | pipe two stands high way hale far P =>
      refine .inr ⟨s, l, .inl ⟨?_, siding_of e two stands high way s (by omega), z'⟩⟩
      refine Nat.le_of_not_lt fun lt => ?_
      have sh := next (rem := 0) (by omega) P
      have q0 := shown_le (hc c'.p.ram) hale.firm.shown (wide_world e.ram.mem)
      unfold place at far
      rcases q0 with q0 | q0
      · rw [q0] at far; exact absurd far.2 (by decide)
      · have q0 := UInt32.le_iff_toNat_le.1 q0
        rw [UInt32.toNat_mul] at q0
        have r0 : rampOf (c'.p.ram 0x57) 0 = 0 := rfl
        have nd : need = 49920 := rfl
        unfold Short at sh
        rw [r0, nd] at sh
        unfold pace at sh
        simp at q0
        omega
    | fell six => exact .inr ⟨s, l, .inr ⟨by omega, dropped_of e six⟩⟩

/-- **The bonus room, small Mario with status 0, first player**: 111 frames at least to the side pipe, and his status is still 0 there. -/
theorem room_leg_status (L T start : Nat) (hL : T + 4824 ≤ L) :
    Leg oneOne T
      (fun q c => start ≤ q ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram ∧ L ≤ Play.left c.p.ram + q ∧ Small c.p.ram ∧
        c.p.ram 0x756 = 0)
      (fun q c => c.p.ram 0x787 ≤ 0x18 ∧ L ≤ Play.left c.p.ram + q ∧ (start + 111 ≤ q ∧ Siding c ∧ c.p.ram 0x756 = 0 ∨ start + 1 ≤ q ∧ Dropped c)) := by
  refine Leg.of_inv (fun q c => (Playing L start q c ∧ OnWay start q c) ∧ c.p.ram 0x756 = 0) ?_ ?_ ?_
  · rintro q c ⟨h1, h2, h3, h4, h5, h6, z⟩
    exact ⟨h2.on_way h1 h3 h4 h5 h6, z⟩
  · intro q c hq p
    exact (wide_frame p.1.1.entry p.1.1.roams (p.1.1.nine hL hq)).1
  · intro q c n c' hq pb k _
    obtain ⟨⟨p, b⟩, z⟩ := pb
    obtain ⟨rfl, e, r⟩ := b.step hL hq p k
    have z' := status_stays p.entry p.roams z k e
    rcases r with r | ⟨s, l, ⟨a, d⟩ | r⟩
    · exact .inl ⟨r, z'⟩
    · exact .inr ⟨s, l, .inl ⟨a, d, z'⟩⟩
    · exact .inr ⟨s, l, .inr r⟩
end

#print axioms room_leg_slow_status
#print axioms room_leg_status
end Smb.Level.Room
