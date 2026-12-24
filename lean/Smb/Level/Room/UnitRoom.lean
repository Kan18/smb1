import Smb.Level.Room.UnitCheck
import Smb.Level.Room.UnitTick
import Smb.Level.Room.WalkPhased

/-!
# The game timer through the bonus room, against the moves of `$77F`

`room_leg_tied`: `room_leg_phased`, and `left + n` does not go down, `n` the number of moves of `$77F`. A paused run leaves the timer alone (`room_still_left`),
so it costs a charge and nothing of the timer.
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Stride
open Smb.Bound.SpeedLink (HC hc pos16)

theorem unit_needs (r : Ram) : Needs timerWatch unitJoints r := Needs.trivial (fun j hj r => by
  simp only [unitJoints, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl <;> trivial) _

section
attribute [local irreducible] phaseRoom roomTick
theorem unit_trail {c : Plan.Core} (he : Entry phaseRoom.Between c) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x747 = 0) {n : Nat} {c' : Plan.Core}
    (t : Tick phaseRoom.spec c n c') (play : c'.p.ram 0x772 = 3) : Trail timerWatch (effsOf unitJoints) c.p.ram c'.p.ram := by
  have h := (Area.handler (js := unitJoints) unit_start unit_frame (fun i hi => absurd hi (by rw [phaseRoom_ext]; omega)) he
    (fun d hd => by
      simp only [tickState, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · simp [VS.mem, e8]
      · simp [VS.mem, z]) (phaseRoom_stays c) (unit_needs _)).2 n c' t
  rcases h.2.ram with ⟨_, t⟩ | o
  · exact t
  · exact (o.task_ne play).elim
end

theorem timer_left {r r' : Ram} (h : timerWatch.Still r r') : Play.left r' = Play.left r := by
  unfold Play.left
  rw [count_eq ⟨h.1 0x7F8 (by decide), h.1 0x7F9 (by decide), h.1 0x7FA (by decide)⟩, h.1 0x787 (by decide)]

/-- **A run in the room that leaves `$77F` as it was leaves the timer as it was.** -/
theorem kept_still_left {c : Plan.Core} (he : Entry keptRoom.Between c) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x747 = 0) (small : c.p.ram 0x77F ≤ 0x14)
    {n : Nat} {c' : Plan.Core} (t : Tick oneOne c n c') (play : c'.p.ram 0x772 = 3) (still : c'.p.ram 0x77F = c.p.ram 0x77F) :
    Play.left c'.p.ram = Play.left c.p.ram := by
  have k := phase_entry he
  rw [← phaseRoom_spec] at t
  have solo : timerWatch.solo = false := rfl
  have rest {a : Ram} (s : timerWatch.Still c.p.ram a) (t : Trail timerWatch (effsOf (unitJoints.drop 1)) a c'.p.ram) : Play.left c'.p.ram = Play.left c.p.ram := by
    rcases t with t | ⟨a, b, s', e, t⟩
    · rw [solo] at t
      exact timer_left (s.trans t)
    · have k := s.trans s'
      obtain ⟨x, e1, e2⟩ : ∃ x, Phasing a x ∧ Counted x b := e
      refine absurd (Eq.trans ?_ still) (phaseDown_ne small)
      rw [t.1 _ (by decide), e2.2 _ (by decide), e1.phase, k.1 _ (by decide), phaseTick_eq small]
  rcases unit_trail k e8 z t play with t | ⟨a, b, s, e, t⟩
  · rw [solo] at t; exact rest (Follow.Still.refl _ _) t
  · have e : b = a := e
    subst e; exact rest s t

section
attribute [local irreducible] roomWide keptRoom calm

/-- **The bonus room, small Mario with status 0, first player**: 111 moves of `$77F` at least to the side pipe, and each takes at most 1 off the timer. -/
theorem room_leg_tied (L N E M T start : Nat) (hL : T + 4824 ≤ L) :
    Leg oneOne T
      (fun q c => start ≤ q ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram ∧ L ≤ Play.left c.p.ram + q ∧ Small c.p.ram ∧
        c.p.ram 0x756 = 0 ∧ Tied N E M q c.p.ram)
      (fun q c => c.p.ram 0x787 ≤ 0x18 ∧ L ≤ Play.left c.p.ram + q ∧
        (start + 111 ≤ q ∧ Siding c ∧ c.p.ram 0x756 = 0 ∧ c.p.ram 0x747 = 0 ∧ Tied (N + 111) E M q c.p.ram ∨ start + 1 ≤ q ∧ Dropped c)) := by
  refine Leg.of_inv (fun q c => ∃ s m n, start ≤ s ∧ s + m = q ∧ Playing L s q c ∧ OnWay s q c ∧ c.p.ram 0x756 = 0 ∧ N ≤ n ∧ n + E ≤ s ∧
    c.p.ram 0x77F = phase (n + m) ∧ M ≤ Play.left c.p.ram + (n + m)) ?_ ?_ ?_
  · rintro q c ⟨h1, h2, h3, h4, h5, h6, z, n, n1, n2, n3, n4⟩
    obtain ⟨p, b⟩ := h2.on_way (Nat.le_refl q) h3 h4 h5 h6
    exact ⟨q, 0, n, h1, rfl, p, b, z, n1, n2, n3, n4⟩
  · rintro q c hq ⟨_, _, _, _, _, p, _⟩
    exact (wide_frame p.entry p.roams (p.nine hL hq)).1
  · rintro q c k c' hq ⟨s, m, n, h1, h2, p, b, z, n1, n2, n3, n4⟩ t _
    obtain ⟨rfl, e, r⟩ := b.step hL hq p t
    have z' := status_stays p.entry p.roams z t e
    have z7 := wide_free p.entry p.roams (p.nine hL hq) t
    have small : c.p.ram 0x77F ≤ 0x14 := by rw [n3]; exact phase_le _
    obtain ⟨_, _, w, u⟩ := (wide_frame p.entry p.roams (p.nine hL hq)).2 1 c' t
    have ul := u.left
    rcases run_phase p.entry p.roams small t e with v | ⟨v, still⟩
    · have v' : c'.p.ram 0x77F = phase (n + (m + 1)) := by rw [v, n3]; rfl
      rcases r with ⟨p', b'⟩ | ⟨l1, l2, ⟨a, d⟩ | ⟨a, d⟩⟩
      · exact .inl ⟨s, m + 1, n, h1, by omega, p', b', z', n1, n2, v', by omega⟩
      · exact .inr ⟨l1, l2, .inl ⟨by omega, d, z', z7, n + (m + 1), by omega, by omega, v', by omega⟩⟩
      · exact .inr ⟨l1, l2, .inr ⟨by omega, d⟩⟩
    · have x : c'.p.ram 0x0E = 8 := (still.1 0x0E (by native_decide)).trans p.roams.eight
      have same := kept_still_left (wide_kept_entry p.entry) p.roams.eight p.roams.timer small t e.ram.mem.base.2.1 v
      have l : L ≤ Play.left c'.p.ram + (q + 1) := by have := p.left; omega
      cases w with
      | roams h _ => exact .inl ⟨s + 1, m, n, by omega, by omega, ⟨by omega, e, h, u.small p.clock, l⟩, b.paused hL hq p t e still, z', n1, by omega, v.trans n3, by omega⟩
      | pipe two => rw [x] at two; exact absurd two (by decide)
      | fell six => rw [x] at six; exact absurd six (by decide)
end

#print axioms room_leg_tied
end Smb.Level.Room
