import Smb.Level.Surface.Approach
import Smb.Level.Pipe.PipePhase

/-!
# From the exit pipe to the flagpole's lane, with the phase of `$77F`

`approach_phased`: as `approach`, but the 231 frames are runs that are not paused, so each of them moves `$77F`. A paused run leaves his stage and
its index as they are (`Stage.paused`). There are two counts: `k`, the runs that are not paused, for his place and the phase, and `j`, all runs, for the
game timer; a deadline bounds `j`. The first run after which he is out of normal control, but not dead or in a pipe, ends the leg: behind it `$747` stops the timers.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Room Stride
open Smb.Bound.Opening33 (X readX)
open Smb.Level.Pipe (up_one)

section
variable {F : Nat → X → Nat → Prop} {N n : Nat} {c c' : Plan.Core}

theorem Going.paused {A : Area} {s0 top b : Nat} {k : A.Kit s0 top} (K : A.Checks k) (hf : idleFlags A = true) (R : Runner k.lane N F)
    (hN : 40 * 256 + 640 * N + 1024 ≤ 37120 + k.lane * 256) (hn : n < N) (g : Going A F s0 n c) (e8 : c.p.ram 0x0E = 8)
    (hl : 40 + 3 * n + 3 < 0xFF00) (load : k.watch → Behind A.listEnd b c.p.ram) (lead : k.watch → Lead 384 c.p.ram) (hb : k.watch → b + 3 ≤ top)
    {m : Nat} (t : Tick A.spec c m c') (nine : c'.p.ram 0x09 = c.p.ram 0x09) :
    Going A F s0 n c' ∧ ∀ a ∈ loading.held, c'.p.ram a = c.p.ram a := by
  have B := g.phase.inPlay e8
  obtain ⟨safe, h⟩ := K.counted R hN hn g.entry B (b := b) (l := 40 + 3 * n) ⟨load, lead, g.low, g.high⟩ hb hl
  obtain ⟨_, e⟩ := h m c' t
  rcases e.ram.2.1 with s | ⟨⟨up, _⟩, _⟩
  · have q := waiting_quiet s
    have sc := screen_congr q.load
    exact ⟨⟨{ e with ram := e.ram.1 }, e.aligned safe t (flags_a5 hf e.ram.1.mem), (B.still s).before, by rw [sc]; exact g.low, by rw [sc]; exact g.high⟩, q.load⟩
  · exact (up_one nine up).elim

/-- **A paused run leaves the stage as it is.** -/
theorem Stage.paused (K1 : walk.Checks walkKit) (K2 : Surface.near.Checks nearKit) (R : Runner 3155 N F) (hN : N ≤ 1302) (hn : n < N) (h : Stage F n c)
    (e8 : c.p.ram 0x0E = 8) {m : Nat} (t : Tick oneOne c m c') (nine : c'.p.ram 0x09 = c.p.ram 0x09) : Stage F n c' := by
  rcases h with ⟨g, ld, le⟩ | g
  · rw [← walk_spec] at t
    obtain ⟨g', s⟩ := g.paused K1 walk_flags R (by show _ ≤ 37120 + 3155 * 256; omega) hn e8 (by omega) (fun _ => ld) (fun _ => le) (fun _ => by decide) t nine
    exact .first g' (ld.congr s) (le.congr s)
  · rw [← near_spec] at t
    exact .second (g.paused K2 near_flags R (by show _ ≤ 37120 + 3155 * 256; omega) hn e8 (by omega) (b := 0) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) t nine).1

/-- `Stage.phase` for any bound on his place. -/
theorem Stage.phase_any {k q : Nat} {o : UInt8} (h : Stage F n c) (e8 : c.p.ram 0x0E = 8) (p : Clocked o k c.p.ram) {M E : Nat}
    (ph : Phased M E q c.p.ram) {m : Nat} (t : Tick oneOne c m c') (play : c'.p.ram 0x772 = 3) :
    Phased (M + 1) E (q + 1) c'.p.ram ∨ c'.p.ram 0x09 = c.p.ram 0x09 ∧ Phased M E (q + 1) c'.p.ram := by
  have he : Entry Surface.near.Between c := by
    rcases h with ⟨g, _, _⟩ | g
    · exact g.entry.widen walk_near
    · exact g.entry
  have f := surface_facts near_surface he.ram.mem
  rcases (Area.clock_phase f.1 he p.ticking.timer.toTimed f.2.1 f.2.2 ph.small (tick_of main_spec t) play).2 with a | ⟨a, b⟩ | ⟨_, _, two⟩
  · exact .inl (ph.moved a 0)
  · exact .inr ⟨b, (ph.stayed a 1).mono (Nat.le_refl _) (by omega)⟩
  · rw [h.timer e8] at two; exact absurd two (by decide)

theorem next_play (h : ¬ Down c.p.ram ∧ Stage F n c ∨ Fell n c ∨ Piped n c) : c.p.ram 0x772 = 3 := by
  rcases h with ⟨_, ⟨g, _, _⟩ | g⟩ | g | g
  · exact g.entry.ram.mem.base.2.1
  · exact g.entry.ram.mem.base.2.1
  · exact g.entry.ram.mem.base.2.1
  · rcases g.entry with e | e
    · exact e.1.ram.mem.base.2.1
    · exact e.ram.mem.base.2.1
end

/-- `k` runs that are not paused after he came out of the exit pipe, and `j` runs in all. The ways the leg ends: he is short of the lane after 231 of them, in normal
control and small, or he has just begun to grow or to die; he is dead; he goes into a pipe; or he has just begun to grow or to die before that. -/
def Approached (k : Nat) (c : Plan.Core) : Prop :=
  (k = 231 ∧ Stage Approach 1262 c ∧ ¬ Down c.p.ram ∧ (c.p.ram 0x0E = 8 ∧ c.p.ram 0x756 = 0 ∨ Grows 255 c.p.ram)) ∨ Fell (1031 + k) c ∨ Piped (1031 + k) c ∨
    (k < 231 ∧ Stage Approach (1031 + k) c ∧ ¬ Down c.p.ram ∧ Grows 255 c.p.ram)

theorem approach_phased_of (K1 : walk.Checks walkKit) (K2 : near.Checks nearKit) (S1 : walk.SizeChecks walkKit) (S2 : near.SizeChecks nearKit) (o : UInt8)
    (T start k₀ N E : Nat) (hT : k₀ + T ≤ start + 9000) :
    Leg oneOne T (fun q c => start ≤ q ∧ Risen c ∧ c.p.ram 0x756 = 0 ∧ c.p.ram 0x762 = o ∧ 9624 ≤ left c.p.ram + k₀ ∧ Phased N E q c.p.ram)
      fun q c => ∃ k j, k ≤ j ∧ start + j ≤ q ∧ k ≤ 231 ∧ Clocked o (k₀ + j) c.p.ram ∧ Phased (N + k) E q c.p.ram ∧ Approached k c := by
  refine Leg.of_inv (fun q c => ∃ k j, k ≤ j ∧ start + j ≤ q ∧ k < 231 ∧ Stage Approach (1031 + k) c ∧ c.p.ram 0x0E = 8 ∧ c.p.ram 0x756 = 0 ∧
      Clocked o (k₀ + j) c.p.ram ∧ Phased (N + k) E q c.p.ram)
    (fun q c ⟨hq, h, s, e, t, ph⟩ => ?_) (fun q c _ ⟨k, j, _, _, hk, s, e8, _⟩ => ?_) fun q c m c' lt ⟨k, j, kj, hq, hk, s, e8, z, p, ph⟩ t _ => ?_
  · obtain ⟨s', _, p⟩ := h.surface s t
    exact ⟨0, 0, Nat.le_refl _, hq, by decide, s', h.cells (by decide), s, e ▸ p, ph⟩
  · exact (s.next K1 K2 approaching (by decide) (by omega) (by rintro (e | e) <;> rw [e8] at e <;> cases e)).1
  have d : ¬ Down c.p.ram := by rintro (e | e) <;> rw [e8] at e <;> cases e
  obtain ⟨rfl, x⟩ := (s.next K1 K2 approaching (by decide) (by omega) d).2 m c' t
  have p' := s.clocked p (by omega) d t x
  have ph' := s.phase_any e8 p ph t (next_play x)
  obtain ⟨_, _, z6⟩ := s.size S1 S2 K1 K2 approaching (by decide) (by omega) e8 z t
  have z' (h : c'.p.ram 0x0E = 8) : c'.p.ram 0x756 = 0 := z6.resolve_right (by rw [h]; decide)
  rcases s.turn K1 K2 approaching (by decide) (by omega) e8 t with ⟨h9, e8'⟩ | ⟨h9, _⟩
  · -- paused
    exact .inl ⟨k, j + 1, by omega, by omega, hk, s.paused K1 K2 approaching (by decide) (by omega) e8 t h9, e8', z' e8', p',
      ph'.elim (fun h => h.mono (by omega) (Nat.le_refl _)) (·.2)⟩
  have ph' : Phased (N + (k + 1)) E (q + 1) c'.p.ram := ph'.resolve_right fun h => up_one h.1 h9
  have out (h : Approached (k + 1) c') : ∃ k j, k ≤ j ∧ start + j ≤ q + 1 ∧ k ≤ 231 ∧ Clocked o (k₀ + j) c'.p.ram ∧ Phased (N + k) E (q + 1) c'.p.ram ∧ Approached k c' :=
    ⟨k + 1, j + 1, by omega, by omega, by omega, p', ph', h⟩
  rcases x with ⟨d', s'⟩ | f | f
  · by_cases e8' : c'.p.ram 0x0E = 8
    · by_cases last : k + 1 = 231
      · obtain rfl : k = 230 := by omega
        exact .inr (out (.inl ⟨rfl, s', d', .inl ⟨e8', z' e8'⟩⟩))
      · exact .inl ⟨k + 1, j + 1, by omega, by omega, by omega, s', e8', z' e8', p', ph'⟩
    · have gr := (s.begun K1 K2 approaching (by decide) (by omega) e8 z t).grows s'.before d' e8'
      by_cases last : k + 1 = 231
      · obtain rfl : k = 230 := by omega
        exact .inr (out (.inl ⟨rfl, s', d', .inr gr⟩))
      · exact .inr (out (.inr (.inr (.inr ⟨by omega, s', d', gr⟩))))
  · exact .inr (out (.inr (.inl f)))
  · exact .inr (out (.inr (.inr (.inl f))))

/-- **From the exit pipe, with the phase**, for a small Mario. -/
theorem approach_phased (o : UInt8) (T start k₀ N E : Nat) (hT : k₀ + T ≤ start + 9000) :
    Leg oneOne T (fun q c => start ≤ q ∧ Risen c ∧ c.p.ram 0x756 = 0 ∧ c.p.ram 0x762 = o ∧ 9624 ≤ left c.p.ram + k₀ ∧ Phased N E q c.p.ram)
      fun q c => ∃ k j, k ≤ j ∧ start + j ≤ q ∧ k ≤ 231 ∧ Clocked o (k₀ + j) c.p.ram ∧ Phased (N + k) E q c.p.ram ∧ Approached k c :=
  approach_phased_of walk_checks near_checks walk_sizes near_sizes o T start k₀ N E hT

#print axioms approach_phased
end Smb.Level.Surface
