import Smb.Level.Room.WalkExact
import Smb.Level.Room.RoomSearchRun

/-!
# The bonus room, small Mario and the first player: at least 111 frames to the side pipe

A run is in a layer of the search (`Exact`), or too far to the left (`Short`), or 110 frames are over. In all three `wide_frame` says that the
frame is safe and how it may end; it ends in the mouth of the pipe only in the third.
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Stride
open Smb.Bound.SpeedLink (HC hc pos16)
open Smb.Bound.Opening33 (readX)
open Smb.Goal.BonusDP
open Smb.Goal.BonusFaithDP (room_search_ok)

theorem go_le (n : Nat) : ∀ c, rampOf.go c n ≤ rampOf.go c (n + 1) := by
  induction n with
  | zero => intro c; exact Nat.zero_le _
  | succ n ih => intro c; simp only [rampOf.go] at *; exact Nat.add_le_add_left (ih _) _

theorem Short.less {v : UInt8} {p rem : Nat} (k : Nat) (h : Short (rem + k) v p) : Short rem v p := by
  induction k with
  | zero => exact h
  | succ k ih =>
    refine ih ?_
    have := go_le (rem + k) (pvN v)
    unfold Short at *
    have e (n : Nat) : rampOf v n = rampOf.go (pvN v) n := rfl
    rw [e] at *
    rw [show rem + (k + 1) = rem + k + 1 from rfl] at h
    omega

/-- Not in the pipe's mouth while he is short of it. -/
theorem Short.out {r : Ram} (s : Short 0 (r 0x57) (pace r)) (h : shown (hc r) = true) (m : roomWide.Mem r)
    (far : 195 ≤ place r ∧ place r < 256) : False := by
  have q0 := shown_le (hc r) h (wide_world m)
  unfold place at far
  rcases q0 with q0 | q0
  · rw [q0] at far; exact absurd far.2 (by decide)
  · have q0 := UInt32.le_iff_toNat_le.1 q0
    rw [UInt32.toNat_mul] at q0
    have z : rampOf (r 0x57) 0 = 0 := rfl
    have nd : need = 49920 := rfl
    unfold Short at s
    rw [z, nd] at s
    unfold pace at s
    simp at q0
    omega

/-- Where a run may be before frame 111. -/
def OnWay (start q : Nat) (c : Plan.Core) : Prop :=
  start + 110 ≤ q ∨ (∃ f, start + f ≤ q ∧ Exact f c) ∨ ∀ rem, q + rem < start + 111 → Short rem (c.p.ram 0x57) (pace c.p.ram)

section
attribute [local irreducible] roomWide keptRoom calm
/-- **One handler run on the way**, before the deadline. -/
theorem OnWay.step {L T start q n : Nat} {c c' : Plan.Core} (hL : T + 4824 ≤ L) (hq : q < T) (p : Playing L start q c) (b : OnWay start q c)
    (k : Tick oneOne c n c') : n = 1 ∧ Entry roomWide.Between c' ∧
      ((Playing L start (q + 1) c' ∧ OnWay start (q + 1) c') ∨
        c'.p.ram 0x787 ≤ 0x18 ∧ L ≤ Play.left c'.p.ram + (q + 1) ∧ (start + 111 ≤ q + 1 ∧ Siding c' ∨ start + 1 ≤ q + 1 ∧ Dropped c')) := by
  obtain ⟨rfl, e, w, t⟩ := (wide_frame p.entry p.roams (p.nine hL hq)).2 n c' k
  refine ⟨rfl, e, ?_⟩
  have s := t.small p.clock
  have l : L ≤ Play.left c'.p.ram + (q + 1) := by have := t.left; have := p.left; omega
  have late := p.late
  by_cases done : start + 110 ≤ q
  · cases w with
    | roams h _ => exact .inl ⟨⟨by omega, e, h, s, l⟩, .inl (by omega)⟩
    | pipe two stands high way _ _ _ => exact .inr ⟨s, l, .inl ⟨by omega, siding_of e two stands high way s (by omega)⟩⟩
    | fell six => exact .inr ⟨s, l, .inr ⟨by omega, dropped_of e six⟩⟩
  rcases b with b | ⟨f, hf, x⟩ | b
  · exact absurd b done
  · obtain ⟨eight, y⟩ := exact_frame room_search_ok (by unfold T0; omega) x p.roams (p.nine hL hq) k
    cases w with
    | roams h _ =>
      refine .inl ⟨⟨by omega, e, h, s, l⟩, .inr ?_⟩
      rcases y with y | y | y
      · exact .inl ⟨f, by omega, y⟩
      · exact .inl ⟨f + 1, by omega, y⟩
      · refine .inr fun rem hr => ?_
        have z := short_of e.ram.mem y
        have a : T0 - f - 1 = rem + (T0 - f - 1 - rem) := by unfold T0; omega
        rw [a] at z
        exact z.less _
    | pipe two => rw [eight] at two; exact absurd two (by decide)
    | fell six => rw [eight] at six; exact absurd six (by decide)
  · have next {rem : Nat} (h : q + 1 + rem < start + 111) (P : Paced (readX c.p.ram) (pace c.p.ram) (readX c'.p.ram) (pace c'.p.ram)) :
        Short rem (c'.p.ram 0x57) (pace c'.p.ram) :=
      Short.move (x := readX c.p.ram) (x' := readX c'.p.ram) p.roams.hale.firm.speed (b (rem + 1) (by omega)) P
    cases w with
    | roams h P => exact .inl ⟨⟨by omega, e, h, s, l⟩, .inr (.inr fun rem hr => next hr (P _ (.inl rfl)))⟩
    | pipe two stands high way hale far P => exact (Short.out (next (rem := 0) (by omega) P) hale.firm.shown e.ram.mem far).elim
    | fell six => exact .inr ⟨s, l, .inr ⟨by omega, dropped_of e six⟩⟩

theorem RoomStart.on_way {L start q : Nat} {c : Plan.Core} (h1 : start ≤ q) (h2 : RoomStart c) (h3 : ∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) (h4 : Decimal c.p.ram)
    (h5 : L ≤ Play.left c.p.ram + q) (h6 : Small c.p.ram) : Playing L start q c ∧ OnWay start q c :=
  ⟨⟨h1, h2.entry_wide h4 h3, h2.roams.1, h2.roams.2, h5⟩, .inr (.inl ⟨0, h1, h2.exact h4 h6⟩)⟩

/-- **The bonus room, small Mario, first player**: 111 frames at least to the side pipe. His size and the player are asked for at the start only. -/
theorem room_leg_sharp (L T start : Nat) (hL : T + 4824 ≤ L) :
    Leg oneOne T
      (fun q c => start ≤ q ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram ∧ L ≤ Play.left c.p.ram + q ∧
        c.p.ram 0x754 = 1 ∧ c.p.ram 0x753 = 0)
      (fun q c => c.p.ram 0x787 ≤ 0x18 ∧ L ≤ Play.left c.p.ram + q ∧ (start + 111 ≤ q ∧ Siding c ∨ start + 1 ≤ q ∧ Dropped c)) := by
  refine Leg.of_inv (fun q c => Playing L start q c ∧ OnWay start q c) ?_ ?_ ?_
  · rintro q c ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact h2.on_way h1 h3 h4 h5 ⟨h6, h7⟩
  · intro q c hq p
    exact (wide_frame p.1.entry p.1.roams (p.1.nine hL hq)).1
  · intro q c n c' hq pb k _
    obtain ⟨rfl, _, r⟩ := pb.2.step hL hq pb.1 k
    exact r
end

#print axioms room_leg_sharp
end Smb.Level.Room
