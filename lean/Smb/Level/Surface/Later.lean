import Smb.Level.Surface.Route
import Smb.Level.Pipe.Earliest
import Smb.Level.Pipe.GrownFrame

/-!
# Into the bonus pipe after a mushroom, or from a later start

`play_from`: play on the surface with the bounds of the pipe's areas (`Pipe.Stage F`) kept next to it. While `F` keeps him short of the pipe he is not in it.
`never_run`: after an interruption (a mushroom, an injury) that is so for 406 frames from the start of play, 38 more than small Mario needs. The loader is held
back by his place (`screen_place`): it is at most 384 pixels ahead of the screen, and he is on the screen. A dying Mario has no place to go by, but he goes
nowhere but down (`Area.Checks.dying`). `runner367`: from any start of the level, 367 frames.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride
open Smb.Bound.Opening33 (X readX)
open Smb.Bound.SpeedLink (HC hc pos16)

theorem Kit.dies_only {A : Area} {s0 top : Nat} {k : A.Kit s0 top} {r r' : Ram} (t : Trip true true dead (effs2 k.tailDies) r r')
    (h : (r 0x0E = 6 ∨ r 0x0E = 0xB) ∧ r 0x756 = 0) : r' 0x0E = 6 ∨ Dies r' := by
  obtain ⟨x, y, h1, ⟨h2, h3⟩, h4⟩ := Trip.must t
  have sm := shrunk_trans (shrunk dead_small h1) (shrunk_trans (.inl (h3 _ (by decide))) (shrunk dead_small h4.2))
  have go {u v : Ram} (s : dead.Still u v) (h : u 0x0E = 6 ∨ u 0x0E = 0xB) : v 0x0E = 6 ∨ v 0x0E = 0xB := by
    rcases s.2 (0x0E, .set [6, 0xB]) List.mem_cons_self with e | e
    · rw [e]; exact h
    · simpa [VS.mem] using e
  exact (go h4.2 (by rw [h3 _ (by decide)]; exact go h1 h.1)).imp id fun e => ⟨e, sm.elim (fun e => e.trans h.2) id⟩

/-- **A dying Mario goes on dying, or he is dead.** -/
theorem Area.Checks.dying {A : Area} {s0 top b l : Nat} {k : A.Kit s0 top} (K : A.Checks k) {c : Plan.Core} (he : Entry A.Between c) (h : Dies c.p.ram)
    (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top) (hl : l + 3 < 0xFF00) {m : Nat} {c' : Plan.Core} (t : Tick A.spec c m c') :
    c'.p.ram 0x0E = 6 ∨ Dies c'.p.ram := by
  have sk : Sinks c.p.ram := Sinks.of_ne (by rintro (e | e) <;> rw [h.1] at e <;> cases e)
  refine ((K.step (P := fun r => r 0x0E = 6 ∨ Dies r) (Q := fun s => (s 0x0E = 6 ∨ s 0x0E = 0xB) ∧ s 0x756 = 0) K.hB K.tDies (by decide) he ?_ dies_needs
    (fun r' t => ?_) (fun s kn t => ⟨Kit.dies_head t T hl, knows_dies kn⟩) (fun s T => Kit.need_dies hb T)
    (fun s r' _ t T q => Kit.dies_only t q) keep_dies keep_tdies sk).2 m c' t).2.ram.2.1
  · simp only [stB, List.mem_cons, List.not_mem_nil, or_false]; rintro d (rfl | rfl) <;> simp [VS.mem, h.1, h.2]
  · have e := gate_end t (by simp)
    exact .inr ⟨(e.1 0x0E (by decide)).trans h.1, (e.1 0x756 (by decide)).trans h.2⟩

set_option maxHeartbeats 4000000 in
private theorem left_edge (a : HC) (s : shown a = true) (world : a.L < 0xFF00) : a.L.toUInt32 * 256 ≤ q32 a + 256 ∧ q32 a ≤ 0x1800000 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [shown, HC.L, HC.P, HC.D, pos16, q32] at *
  bv_decide

/-- **The screen is not past him.** -/
theorem screen_place {r : Ram} (s : shown (hc r) = true) (world : (hc r).L < 0xFF00) : Scroll.screen r * 256 ≤ pace r + 256 := by
  have ⟨e, q⟩ := left_edge (hc r) s world
  have e := UInt32.le_iff_toNat_le.1 e
  have q : (q32 (hc r)).toNat ≤ 0x1800000 := UInt32.le_iff_toNat_le.1 q
  have l := (hc r).L.toNat_lt
  rw [UInt32.toNat_mul, UInt32.toNat_add, show (256 : UInt32).toNat = 256 from rfl] at e
  have e1 : ((hc r).L.toUInt32).toNat = (hc r).L.toNat := by simp
  rw [e1] at e
  rw [screen_L]
  unfold pace
  omega

/-- How far he can be, whatever has happened, while he is neither dying nor gone. -/
theorem Before.pace_le {F : Nat → X → Nat → Prop} {lane N n : Nat} {r : Ram} (R : Runner lane N F) (h : Before F n r) (up : ¬ Down r) (d : ¬ Dies r) :
    Hale r ∧ pace r ≤ 40 * 256 + 640 * n := by
  rcases h with h | h | ⟨g, h | ⟨_, h⟩ | ⟨_, h⟩⟩
  · exact absurd h up
  · exact absurd h d
  · refine ⟨g, ?_⟩
    rcases h with ⟨_, _, p, _⟩ | ⟨_, _, p, _⟩ | ⟨_, _, p, _⟩ <;> (unfold Pot at p; omega)
  · have p := h.pot; unfold Pot at p; exact ⟨g, by omega⟩
  · exact ⟨g, R.slow (h.run _ (.inl rfl))⟩
end Smb.Level.Play

namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride
open Smb.Bound.Opening33 (X readX)
open Smb.Bound.SpeedLink (HC hc pos16)

variable {F : Nat → X → Nat → Prop} {N : Nat}

/-- The loader by his place. -/
theorem Going.load_place {A : Area} {s0 n : Nat} {c : Plan.Core} (R : Runner 916 N F) (g : Going A F s0 n c) (up : ¬ Down c.p.ram) (d : ¬ Dies c.p.ram)
    (hl : 40 + 3 * n < 0xFF00) : 256 * ahead c.p.ram ≤ 425 * 256 + 640 * n := by
  obtain ⟨h, p⟩ := g.phase.pace_le R up d
  have w : (hc c.p.ram).L < 0xFF00 := UInt16.lt_iff_toNat_lt.2 (by rw [← screen_L]; have := g.high; exact Nat.lt_of_le_of_lt this hl)
  have s := screen_place h.firm.shown w
  have l := g.lead
  unfold Lead at l
  omega

/-- `Stage.next` for longer: until he may be at the pipe, or is dying. -/
theorem Stage.next_far (K1 : blank.Checks blankKit) (K2 : cap.Checks capKit) (R : Runner 916 N F) (hN : N ≤ 406) {n : Nat} (hn : n < N) {c : Plan.Core}
    (h : Stage F n c) (d : ¬ Dies c.p.ram) : Safe pipeSpec c ∧ ∀ m c', Tick pipeSpec c m c' → m = 1 ∧ (Stage F (n + 1) c' ∨ Fell (n + 1) c') := by
  obtain ⟨e6, ⟨g, ld⟩ | g⟩ := h
  · have x := g.next K1 blank_flags trivial R (by show _ ≤ 37120 + 916 * 256; omega) hn (up blank_up g.entry.ram.mem e6) (by omega) ld (by decide)
    rw [blank_spec] at x
    refine ⟨x.1, fun m c' t => ?_⟩
    obtain ⟨m1, g', ld'⟩ := x.2 m c' t
    refine ⟨m1, ?_⟩
    by_cases h6 : c'.p.ram 0x0E = 6
    · exact .inr ⟨g'.entry.widen blank_cap, g'.aligned, h6, g'.high⟩
    by_cases h8 : ahead c'.p.ram ≤ 812
    · exact .inl ⟨h6, .inl ⟨g', h8⟩⟩
    · refine .inl ⟨h6, .inr ⟨g'.entry.widen blank_cap, g'.aligned, g'.phase, by rw [cap_end, ← blank_end]; exact g'.load, g'.lead, ?_, g'.high⟩⟩
      have := g'.lead; unfold Lead at this; omega
  · have u := up cap_up g.entry.ram.mem e6
    have x := g.next K2 cap_flags trivial R (by show _ ≤ 37120 + 916 * 256; omega) hn u (by omega) (b := 1597)
      (by have := g.load_place R u d (by omega); omega) (by decide)
    rw [cap_spec] at x
    refine ⟨x.1, fun m c' t => ?_⟩
    obtain ⟨m1, g', _⟩ := x.2 m c' t
    refine ⟨m1, ?_⟩
    by_cases h6 : c'.p.ram 0x0E = 6
    · exact .inr ⟨g'.entry, g'.aligned, h6, g'.high⟩
    · exact .inl ⟨h6, .inr g'⟩

/-- He is not in the pipe while the stage goes on. -/
theorem Stage.out {n : Nat} {c : Plan.Core} (h : Stage F n c ∨ Fell n c) : c.p.ram 0x0E ≠ 3 := by
  intro h3
  rcases h with ⟨_, ⟨g, _⟩ | g⟩ | f
  · exact absurd (.inr h3) (up blank_up g.entry.ram.mem (by rw [h3]; decide))
  · exact absurd (.inr h3) (up cap_up g.entry.ram.mem (by rw [h3]; decide))
  · have := f.engine; rw [h3] at this; cases this

/-- Nothing is known of him in normal control from the start: he has been interrupted. -/
def Never (_ : Nat) (_ : X) (_ : Nat) : Prop := False
theorem never_run : Runner 916 406 Never := ⟨fun _ h _ => h.elim, fun _ h => h.elim, fun h => h.elim⟩
end Smb.Level.Pipe

namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level
open Smb.Bound.Sweep (Aligned HalfRestart PageStart)
open Smb.Bound.Opening33 (X readX)
open Smb.Level.Room (Sinking)

theorem level_pipe {c c' : Plan.Core} {n : Nat} (t : Tick oneOne c n c') : Tick Pipe.pipeSpec c n c' := by
  obtain ⟨δ, i, t, k, e, done, clean, rest⟩ := t
  exact ⟨δ, i, t, k, e, done, Title.clean_weaken (fun _ h => h) clean, rest⟩

/-- Dying on the surface. -/
theorem Stage.dying (K1 : walk.Checks walkKit) (K2 : Surface.near.Checks nearKit) {n : Nat} (hn : n ≤ 1301) {c c' : Plan.Core} (h : Stage Fast n c)
    (d : Dies c.p.ram) {m : Nat} (t : Tick oneOne c m c') : c'.p.ram 0x0E = 6 ∨ Dies c'.p.ram := by
  rcases h with ⟨g, ld, le⟩ | g
  · rw [← walk_spec] at t
    exact K1.dying g.entry d ⟨fun _ => ld, fun _ => le, g.low, g.high⟩ (fun _ => by decide) (by omega) t
  · rw [← near_spec] at t
    exact K2.dying (b := 0) g.entry d ⟨fun i => i.elim, fun i => i.elim, g.low, g.high⟩ (fun i => i.elim) (by omega) t

/-- Growing on the surface. -/
theorem Stage.growing (K1 : walk.Checks walkKit) (K2 : Surface.near.Checks nearKit) {n u : Nat} (hn : n ≤ 1301) {c c' : Plan.Core} (h : Stage Fast n c)
    (d : Grows u c.p.ram) (hu : 0xC6 ≤ u) {m : Nat} (t : Tick oneOne c m c') : c'.p.ram 0x0E = 6 ∨ Grows (u - 1) c'.p.ram := by
  rcases d with ⟨e9, l⟩ | d
  · right
    rcases h with ⟨g, ld, le⟩ | g
    · rw [← walk_spec] at t
      exact (K1.growing g.entry g.phase e9 (by omega) ⟨fun _ => ld, fun _ => le, g.low, g.high⟩ (fun _ => by decide) t).mono (by omega)
    · rw [← near_spec] at t
      exact (K2.growing (b := 0) g.entry g.phase e9 (by omega) ⟨fun i => i.elim, fun i => i.elim, g.low, g.high⟩ (fun i => i.elim) t).mono (by omega)
  · exact (h.dying K1 K2 hn d t).imp id .inr

/-- **Play on the surface next to the bounds of the pipe's areas**, from frame `k₀` of play, at charge `start + k₀` or later. The
bounds are `d₀` frames behind. -/
theorem play_from (P1 : Pipe.blank.Checks Pipe.blankKit) (P2 : Pipe.cap.Checks Pipe.capKit) (K1 : walk.Checks walkKit) (K2 : near.Checks nearKit)
    {F : Nat → X → Nat → Prop} {N : Nat} (R : Runner 916 N F) (hN : N ≤ 406) (d₀ : Nat) (o : UInt8) (T start k₀ : Nat) (h0 : k₀ < 1261) :
    Leg oneOne T (fun q c => start + k₀ ≤ q ∧ Stage Fast k₀ c ∧ ¬ Down c.p.ram ∧ Clocked o k₀ c.p.ram ∧ (N + d₀ ≤ k₀ ∨ d₀ ≤ k₀ ∧ Pipe.Stage F (k₀ - d₀) c ∨ ∃ u, 198 + N + d₀ ≤ u + k₀ ∧ Grows u c.p.ram)) fun q c => ∃ k, start + k ≤ q ∧ k ≤ 1261 ∧
      Clocked o k c.p.ram ∧ (k = 1261 ∧ Stage Fast 1261 c ∧ ¬ Down c.p.ram ∨ Fell k c ∨ N + d₀ < k ∧ Piped k c) := by
  refine Leg.of_inv (fun q c => ∃ k, start + k ≤ q ∧ k < 1261 ∧ Stage Fast k c ∧ ¬ Down c.p.ram ∧ Clocked o k c.p.ram ∧ (N + d₀ ≤ k ∨ d₀ ≤ k ∧ Pipe.Stage F (k - d₀) c ∨ ∃ u, 198 + N + d₀ ≤ u + k ∧ Grows u c.p.ram))
    (fun q c ⟨h, s, d, p, x⟩ => ⟨k₀, h, h0, s, d, p, x⟩)
    (fun q c _ ⟨n, _, hn, s, d, _⟩ => (s.next K1 K2 fast (by decide) hn d).1) fun q c m c' _ ⟨k, hq, hn, s, d, p, x⟩ t _ => ?_
  obtain ⟨m1, y⟩ := (s.next K1 K2 fast (by decide) hn d).2 m c' t
  have p' := s.clocked p (by omega) d t y
  have next : N + d₀ ≤ k ∨ d₀ ≤ k ∧ (Pipe.Stage F (k - d₀ + 1) c' ∨ Pipe.Fell (k - d₀ + 1) c') ∨ c'.p.ram 0x0E = 6 ∨ ∃ u, 198 + N + d₀ ≤ u + (k + 1) ∧ Grows u c'.p.ram := by
    rcases x with h | h
    · exact .inl h
    by_cases l : k < N + d₀
    · by_cases dy : Dies c.p.ram
      · exact .inr (.inr ((s.dying K1 K2 (by omega) dy t).imp id fun d => ⟨198 + N + d₀, by omega, .inr d⟩))
      rcases h with ⟨le, h⟩ | ⟨u, hu, h⟩
      · exact .inr (.inl ⟨le, ((h.next_far P1 P2 R hN (by omega) dy).2 m c' (level_pipe t)).2⟩)
      · exact .inr (.inr ((s.growing K1 K2 (by omega) h (by omega) t).imp id fun h => ⟨u - 1, by omega, h⟩))
    · exact .inl (by omega)
  subst m1
  rcases y with ⟨d', s'⟩ | f | f
  · by_cases e : k + 1 = 1261
    · exact .inr ⟨k + 1, by omega, by omega, p', .inl ⟨e, e ▸ s', d'⟩⟩
    · refine .inl ⟨k + 1, by omega, by omega, s', d', p', ?_⟩
      rcases next with h | ⟨le, h | h⟩ | h | h
      · exact .inl (by omega)
      · exact .inr (.inl ⟨by omega, by rw [show k + 1 - d₀ = k - d₀ + 1 by omega]; exact h⟩)
      · exact absurd (.inl h.engine) d'
      · exact absurd (.inl h) d'
      · exact .inr (.inr h)
  · exact .inr ⟨k + 1, by omega, by omega, p', .inr (.inl f)⟩
  · refine .inr ⟨k + 1, by omega, by omega, p', .inr (.inr ⟨?_, f⟩)⟩
    have e3 := f.engine
    rcases next with h | ⟨_, h⟩ | h | h
    · omega
    · exact absurd e3 (Pipe.Stage.out h)
    · rw [h] at e3; cases e3
    · obtain ⟨_, _, h⟩ := h
      rcases h.engine with h | h <;> (rw [h] at e3; cases e3)

#print axioms play_from
end Smb.Level.Surface
