import Smb.Level.Surface.ApproachPhase
import Smb.Level.Room.UnitTick

/-!
# The game timer on the surface, against the moves of `$77F`

`to_pipe_tied` and `approach_tied`: `to_pipe` and `approach_phased`, and `left + n` does not go down, `n` the number of moves of `$77F` (`Tied`). A paused run
moves nothing and takes nothing off the timer (`Area.still_left`).
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Room Stride
open Smb.Bound.Opening33 (X readX)
open Smb.Bound.Sweep (Aligned FreshStart Arrived Seed initialLayer PageStart)
open Smb.Level.Pipe (up_one)

section
variable {F : Nat → X → Nat → Prop} {n : Nat} {c c' : Plan.Core}

/-- **What a run in normal control does to `$77F` and the timer.** -/
theorem Stage.tied {k q : Nat} {o : UInt8} (h : Stage F n c) (e8 : c.p.ram 0x0E = 8) (p : Clocked o k c.p.ram) (hk : k ≤ 7200) {N E M : Nat}
    (ph : Tied N E M q c.p.ram) {m : Nat} (t : Tick oneOne c m c') (play : c'.p.ram 0x772 = 3) :
    Tied (N + 1) E M (q + 1) c'.p.ram ∨ c'.p.ram 0x09 = c.p.ram 0x09 ∧ Tied N E M (q + 1) c'.p.ram := by
  have he : Entry Surface.near.Between c := by
    rcases h with ⟨g, _, _⟩ | g
    · exact g.entry.widen walk_near
    · exact g.entry
  have f := surface_facts near_surface he.ram.mem
  have small := ph.phased.small
  have T := p.ticking.timer
  have l := (Area.clock_runs f.1 he T f.2.1 f.2.2 (tick_of main_spec t) play).2.2.2
  rcases (Area.clock_phase f.1 he T.toTimed f.2.1 f.2.2 small (tick_of main_spec t) play).2 with a | ⟨a, b⟩ | ⟨_, _, two⟩
  · exact .inl (ph.moved a l)
  · refine .inr ⟨b, ph.stayed a (Area.still_left f.1 he T.toTimed ?_ f.2.1 (h.timer e8) small (by have := p.count; omega) t play a)⟩
    rintro (e | e) <;> rw [e8] at e <;> cases e
  · rw [h.timer e8] at two; exact absurd two (by decide)
end

/-! ## To the bonus pipe -/

/-- `Entered` with the timer: 9770 is 400 units and 24 at the first control, 146 moves in. -/
def EnteredTied (q : Nat) (c : Plan.Core) : Prop :=
  531 ≤ q ∧ Sinking c ∧ c.p.ram 0x747 = 0 ∧ Tied 514 17 9770 q c.p.ram ∧ Little c.p.ram ∧ ∃ k, 163 + k ≤ q ∧ Clocked 0 k c.p.ram

theorem to_pipe_tied_of (P1 : Pipe.blank.Checks Pipe.blankKit) (P2 : Pipe.cap.Checks Pipe.capKit) (K1 : walk.Checks walkKit) (K2 : Surface.near.Checks nearKit)
    (S1 : walk.SizeChecks walkKit) (S2 : Surface.near.SizeChecks nearKit) (T : Nat) :
    Leg oneOne T (Arrived 163 fun c => FreshStart c ∧ Pipe.Wide.Landed c) fun q c => EnteredTied q c ∨ Interrupted q c ∨ Lasted q c := by
  refine Leg.of_inv (fun q c => ∃ k n, 163 + k ≤ q ∧ k < 1261 ∧ Stage Fast k c ∧ c.p.ram 0x0E = 8 ∧ Clocked 0 k c.p.ram ∧ Pipe.Far n c ∧ Tied (146 + n) 17 9770 q c.p.ram ∧
      n ≤ k ∧ Little c.p.ram)
    (fun q c ⟨lo, f, e, one⟩ => ?_) (fun q c _ ⟨k, n, _, hk, s, e8, _⟩ => ?_) fun q c m c' _ ⟨k, n, hq, hk, s, e8, p, far, ph, nk, li⟩ t _ => ?_
  · obtain ⟨s, _, p⟩ := (fresh_page f).surface (.inl rfl)
    exact ⟨0, 0, lo, by decide, s, f.landing.controls.2.2, p, .inl ⟨by decide, e, 0, f.sky e⟩, Play.Phased.tied (Title.phased_one lo one) (by have := p.ticking.left; omega),
      Nat.le_refl _, little_start e⟩
  · exact (s.next K1 K2 fast (by decide) hk (by rintro (e | e) <;> rw [e8] at e <;> cases e)).1
  have d : ¬ Down c.p.ram := by rintro (e | e) <;> rw [e8] at e <;> cases e
  obtain ⟨rfl, x⟩ := (s.next K1 K2 fast (by decide) hk d).2 m c' t
  have p' := s.clocked p (by omega) d t x
  have turn := s.turn K1 K2 fast (by decide) hk e8 t
  obtain ⟨f1, f2, f3, f4⟩ := far.next P1 P2 e8 li.2.1 (tick_pipe t)
  have ph' := s.tied e8 p (by omega) ph t (GoesOn.play x)
  obtain ⟨z3, z4, z6⟩ := s.size S1 S2 K1 K2 fast (by decide) hk e8 li.2.1 t
  have li' (h : c'.p.ram 0x0E ∉ [6, 9, 0xB]) : Little c'.p.ram := ⟨z4.trans li.1, z6.resolve_right h, z3.trans li.2.2⟩
  by_cases e3 : c'.p.ram 0x0E = 3
  · -- into the pipe
    rcases turn with ⟨_, h⟩ | ⟨h9, z⟩
    · rw [e3] at h; cases h
    have l := f3 e3
    have ph' : Tied 514 17 9770 (q + 1) c'.p.ram := by
      rcases ph' with h | ⟨h, _⟩
      · exact h.mono (by omega) (Nat.le_refl _)
      · exact (Pipe.up_one h h9).elim
    refine .inr (.inl ⟨?_, ?_, z.resolve_right (fun h => h e3), ph', li' (by rw [e3]; decide), k + 1, by omega, p'⟩)
    · obtain ⟨i, h1, h2, _⟩ := ph'; omega
    · rcases x with ⟨h, _⟩ | h | h
      · exact absurd (.inr e3) h
      · have := h.engine; rw [e3] at this; cases this
      · exact h.sinking p' (by omega)
  have y : ¬ Down c'.p.ram ∧ Stage Fast (k + 1) c' ∨ Fell (k + 1) c' := by
    rcases x with h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd h.engine e3
  by_cases e8' : c'.p.ram 0x0E = 8
  · have s' : ¬ Down c'.p.ram ∧ Stage Fast (k + 1) c' := y.resolve_right fun f => by have := f.engine; rw [e8'] at this; cases this
    by_cases last : k + 1 = 1261
    · exact .inr (.inr (.inr ⟨by omega, last ▸ s'.2, s'.1, last ▸ p'⟩))
    refine .inl ?_
    rcases turn with ⟨h9, _⟩ | ⟨h9, _⟩
    · exact ⟨k + 1, n, by omega, by omega, s'.2, e8', p', f1 h9, ph'.elim (fun h => h.mono (by omega) (Nat.le_refl _)) (·.2), by omega, li' (by rw [e8']; decide)⟩
    · exact ⟨k + 1, n + 1, by omega, by omega, s'.2, e8', p', f2 h9 e8', ph'.resolve_right fun h => Pipe.up_one h.1 h9, by omega, li' (by rw [e8']; decide)⟩
  · refine .inr (.inr (.inl ⟨e8', k + 1, by omega, by omega, p', y, fun h => ?_,
      y.symm.imp id fun h => (s.begun K1 K2 fast (by decide) hk e8 li.2.1 t).grows h.2.before h.1 e8'⟩))
    by_cases e6 : c'.p.ram 0x0E = 6
    · exact .inr (y.resolve_left fun h => h.1 (.inl e6))
    · have ⟨lo, h⟩ := f4 e8' e6 (by omega)
      exact .inl ⟨by omega, h.halted e8' (by omega)⟩

/-- **From the seeds of a new game to the bonus pipe, with the phase and the timer.** -/
theorem to_pipe_tied (T : Nat) : Leg oneOne T (Seed initialLayer) fun q c => EnteredTied q c ∨ Interrupted q c ∨ Lasted q c :=
  ((Pipe.Wide.first_control T).mono (fun _ _ h => h) fun _ _ _ h => .inl h).comp
    (to_pipe_tied_of Pipe.blank_checks Pipe.cap_checks walk_checks near_checks walk_sizes near_sizes T)

/-! ## From the exit pipe to the flagpole's lane -/

theorem approach_tied_of (K1 : walk.Checks walkKit) (K2 : near.Checks nearKit) (S1 : walk.SizeChecks walkKit) (S2 : near.SizeChecks nearKit) (o : UInt8)
    (T start k₀ N E M : Nat) (hT : k₀ + T ≤ start + 7000) :
    Leg oneOne T (fun q c => start ≤ q ∧ Risen c ∧ c.p.ram 0x756 = 0 ∧ c.p.ram 0x762 = o ∧ 9624 ≤ left c.p.ram + k₀ ∧ Tied N E M q c.p.ram)
      fun q c => ∃ k j, k ≤ j ∧ start + j ≤ q ∧ k ≤ 231 ∧ Clocked o (k₀ + j) c.p.ram ∧ Tied (N + k) E M q c.p.ram ∧ Approached k c := by
  refine Leg.of_inv (fun q c => ∃ k j, k ≤ j ∧ start + j ≤ q ∧ k < 231 ∧ Stage Approach (1031 + k) c ∧ c.p.ram 0x0E = 8 ∧ c.p.ram 0x756 = 0 ∧
      Clocked o (k₀ + j) c.p.ram ∧ Tied (N + k) E M q c.p.ram)
    (fun q c ⟨hq, h, s, e, t, ph⟩ => ?_) (fun q c _ ⟨k, j, _, _, hk, s, e8, _⟩ => ?_) fun q c m c' lt ⟨k, j, kj, hq, hk, s, e8, z, p, ph⟩ t _ => ?_
  · obtain ⟨s', _, p⟩ := h.surface s t
    exact ⟨0, 0, Nat.le_refl _, hq, by decide, s', h.cells (by decide), s, e ▸ p, ph⟩
  · exact (s.next K1 K2 approaching (by decide) (by omega) (by rintro (e | e) <;> rw [e8] at e <;> cases e)).1
  have d : ¬ Down c.p.ram := by rintro (e | e) <;> rw [e8] at e <;> cases e
  obtain ⟨rfl, x⟩ := (s.next K1 K2 approaching (by decide) (by omega) d).2 m c' t
  have p' := s.clocked p (by omega) d t x
  have ph' := s.tied e8 p (by omega) ph t (next_play x)
  obtain ⟨_, _, z6⟩ := s.size S1 S2 K1 K2 approaching (by decide) (by omega) e8 z t
  have z' (h : c'.p.ram 0x0E = 8) : c'.p.ram 0x756 = 0 := z6.resolve_right (by rw [h]; decide)
  rcases s.turn K1 K2 approaching (by decide) (by omega) e8 t with ⟨h9, e8'⟩ | ⟨h9, _⟩
  · -- paused
    exact .inl ⟨k, j + 1, by omega, by omega, hk, s.paused K1 K2 approaching (by decide) (by omega) e8 t h9, e8', z' e8', p',
      ph'.elim (fun h => h.mono (by omega) (Nat.le_refl _)) (·.2)⟩
  have ph' : Tied (N + (k + 1)) E M (q + 1) c'.p.ram := ph'.resolve_right fun h => up_one h.1 h9
  have out (h : Approached (k + 1) c') : ∃ k j, k ≤ j ∧ start + j ≤ q + 1 ∧ k ≤ 231 ∧ Clocked o (k₀ + j) c'.p.ram ∧ Tied (N + k) E M (q + 1) c'.p.ram ∧ Approached k c' :=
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

/-- **From the exit pipe, with the phase and the timer**, for a small Mario. -/
theorem approach_tied (o : UInt8) (T start k₀ N E M : Nat) (hT : k₀ + T ≤ start + 7000) :
    Leg oneOne T (fun q c => start ≤ q ∧ Risen c ∧ c.p.ram 0x756 = 0 ∧ c.p.ram 0x762 = o ∧ 9624 ≤ left c.p.ram + k₀ ∧ Tied N E M q c.p.ram)
      fun q c => ∃ k j, k ≤ j ∧ start + j ≤ q ∧ k ≤ 231 ∧ Clocked o (k₀ + j) c.p.ram ∧ Tied (N + k) E M q c.p.ram ∧ Approached k c :=
  approach_tied_of walk_checks near_checks walk_sizes near_sizes o T start k₀ N E M hT

#print axioms to_pipe_tied
#print axioms approach_tied
end Smb.Level.Surface
