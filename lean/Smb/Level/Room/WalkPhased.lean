import Smb.Level.Room.PhaseRun
import Smb.Level.Room.WalkStatus
import Smb.Level.Room.WideTimer

/-!
# The phase of `$77F` through the bonus room

`room_leg_phased`: small Mario's way through the room (`room_leg_status`) moves `$77F` at least 111 times. A paused run changes nothing, so the search is counted in runs that
are not paused: behind `j` paused runs the way is `OnWay (start + j)`.
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Stride
open Smb.Goal.BonusDP
open Smb.Bound.SpeedLink (HC hc pos16)
open Smb.Goal.BonusFaithDP (room_search_ok)

section
attribute [local irreducible] roomWide keptRoom calm

/-- **One run in the room** moves `$77F`, or it is paused. -/
theorem run_phase {c : Plan.Core} (e : Entry roomWide.Between c) (h : Roams c.p.ram) (small : c.p.ram 0x77F ≤ 0x14) {n : Nat} {c' : Plan.Core}
    (t : Tick oneOne c n c') (e' : Entry roomWide.Between c') :
    c'.p.ram 0x77F = phaseDown (c.p.ram 0x77F) ∨ c'.p.ram 0x77F = c.p.ram 0x77F ∧ Paused c.p.ram c'.p.ram :=
  kept_phase (wide_kept_entry e) h.eight h.timer small t e'.ram.mem.base.2.1

/-- A paused run leaves him where he is in the search. -/
theorem Exact.paused {f : Nat} {c c' : Plan.Core} (h : Exact f c) (e : Entry calm.Between c') (p : Paused c.p.ram c'.p.ram) : Exact f c' := by
  obtain ⟨p1, p2, -, -⟩ := p.same
  have s {a} (ha : a ∈ hisCells ++ stateCells) : c'.p.ram a = c.p.ram a := p.1 a (by revert ha; revert a; native_decide)
  exact ⟨e, ⟨(s (by decide)).trans h.small.size, (s (by decide)).trans h.small.player⟩, p2 ▸ h.map,
    (s (by decide)).trans h.high, p1 ▸ h.good, by rw [p1, p2]; exact h.covers⟩

theorem pace_paused {r r' : Ram} (m : roomWide.Mem r) (m' : roomWide.Mem r') (p : Paused r r') : r' 0x57 = r 0x57 ∧ pace r' = pace r := by
  have s {a} (ha : a ∈ hisCells ++ stateCells) : r' a = r a := p.1 a (by revert ha; revert a; native_decide)
  refine ⟨s (by decide), ?_⟩
  obtain ⟨l1, l2⟩ := wide_screen m
  obtain ⟨k1, k2⟩ := wide_screen m'
  unfold pace
  simp only [q32, HC.D, HC.P, HC.L, hc, l1, l2, k1, k2, s (a := 0x6D) (by decide), s (a := 0x86) (by decide), s (a := 0x400) (by decide)]

/-- A paused run costs a charge and nothing else. -/
theorem OnWay.paused {L T start q : Nat} {c c' : Plan.Core} (hL : T + 4824 ≤ L) (hq : q < T) (p : Playing L start q c) (b : OnWay start q c)
    (k : Tick oneOne c 1 c') (e : Entry roomWide.Between c') (s : Paused c.p.ram c'.p.ram) : OnWay (start + 1) (q + 1) c' := by
  by_cases done : start + 110 ≤ q
  · exact .inl (by omega)
  rcases b with b | ⟨f, hf, x⟩ | b
  · exact absurd b done
  · have r := x.ready room_search_ok (by unfold T0; omega) p.roams (p.nine hL hq)
    exact .inr (.inl ⟨f, by omega, x.paused ((calm_frame x.entry r).2 1 c' k).2.1 s⟩)
  · refine .inr (.inr fun rem hr => ?_)
    rw [(pace_paused p.entry.ram.mem e.ram.mem s).1, (pace_paused p.entry.ram.mem e.ram.mem s).2]
    exact b rem (by omega)

/-- **The bonus room, small Mario with status 0, first player**: 111 moves of `$77F` at least to the side pipe. -/
theorem room_leg_phased (L N E T start : Nat) (hL : T + 4824 ≤ L) :
    Leg oneOne T
      (fun q c => start ≤ q ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram ∧ L ≤ Play.left c.p.ram + q ∧ Small c.p.ram ∧
        c.p.ram 0x756 = 0 ∧ Phased N E q c.p.ram)
      (fun q c => c.p.ram 0x787 ≤ 0x18 ∧ L ≤ Play.left c.p.ram + q ∧
        (start + 111 ≤ q ∧ Siding c ∧ c.p.ram 0x756 = 0 ∧ c.p.ram 0x747 = 0 ∧ Phased (N + 111) E q c.p.ram ∨ start + 1 ≤ q ∧ Dropped c)) := by
  refine Leg.of_inv (fun q c => ∃ s m n, start ≤ s ∧ s + m = q ∧ Playing L s q c ∧ OnWay s q c ∧ c.p.ram 0x756 = 0 ∧ N ≤ n ∧ n + E ≤ s ∧
    c.p.ram 0x77F = phase (n + m)) ?_ ?_ ?_
  · rintro q c ⟨h1, h2, h3, h4, h5, h6, z, n, n1, n2, n3⟩
    obtain ⟨p, b⟩ := h2.on_way (Nat.le_refl q) h3 h4 h5 h6
    exact ⟨q, 0, n, h1, rfl, p, b, z, n1, n2, n3⟩
  · rintro q c hq ⟨_, _, _, _, _, p, _⟩
    exact (wide_frame p.entry p.roams (p.nine hL hq)).1
  · rintro q c k c' hq ⟨s, m, n, h1, h2, p, b, z, n1, n2, n3⟩ t _
    obtain ⟨rfl, e, r⟩ := b.step hL hq p t
    have z' := status_stays p.entry p.roams z t e
    have z7 := wide_free p.entry p.roams (p.nine hL hq) t
    rcases run_phase p.entry p.roams (by rw [n3]; exact phase_le _) t e with v | ⟨v, still⟩
    · have v' : c'.p.ram 0x77F = phase (n + (m + 1)) := by rw [v, n3]; rfl
      rcases r with ⟨p', b'⟩ | ⟨l1, l2, ⟨a, d⟩ | ⟨a, d⟩⟩
      · exact .inl ⟨s, m + 1, n, h1, by omega, p', b', z', n1, n2, v'⟩
      · exact .inr ⟨l1, l2, .inl ⟨by omega, d, z', z7, n + (m + 1), by omega, by omega, v'⟩⟩
      · exact .inr ⟨l1, l2, .inr ⟨by omega, d⟩⟩
    · have x : c'.p.ram 0x0E = 8 := (still.1 0x0E (by native_decide)).trans p.roams.eight
      obtain ⟨_, _, w, u⟩ := (wide_frame p.entry p.roams (p.nine hL hq)).2 1 c' t
      have l : L ≤ Play.left c'.p.ram + (q + 1) := by have := u.left; have := p.left; omega
      cases w with
      | roams h _ => exact .inl ⟨s + 1, m, n, by omega, by omega, ⟨by omega, e, h, u.small p.clock, l⟩, b.paused hL hq p t e still, z', n1, by omega, v.trans n3⟩
      | pipe two => rw [x] at two; exact absurd two (by decide)
      | fell six => rw [x] at six; exact absurd six (by decide)
end

#print axioms room_leg_phased
end Smb.Level.Room
