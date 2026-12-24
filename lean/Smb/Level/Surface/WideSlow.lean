import Smb.Level.Surface.WideStrides
import Smb.Level.Surface.ApproachStill

/-!
# Too far back to reach the pole in 9 frames

`slow_leg`: from the node at pixel 3155, 231 frames behind the exit pipe, but below pixel 3132.5: 9 more frames that are not paused, by the same steps as before (`walk`, then `near`), and
he is still below pixel 3155. So he holds nothing yet, whatever he did, and a grab from there on is the 10th frame or later. Nothing is asked of his height, the map or the enemies, and he may
still stand by the exit pipe.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level Smb.Level.Surface Smb.Level.Surface.Unit
open Smb.Bound.Sweep (Aligned)
open Smb.Bound.Opening33 (X)
open Smb.Level.Pipe (up_one)

/-- Below pixel 3132.5 (801920 / 256) at frame 1262, and 640/256 pixels a frame. -/
def Slower (n : Nat) (_ : X) (p : Nat) : Prop := 1262 ≤ n ∧ p < 801920 + 640 * (n - 1262)

theorem slower : Runner 3155 1271 Slower where
  move {n x p x' p'} hn h s := by
    obtain ⟨d, _, hp, hd⟩ := s.succ
    obtain ⟨a, b⟩ := h
    exact ⟨by omega, by omega⟩
  short _ h := by obtain ⟨a, b⟩ := h; omega
  slow h := by obtain ⟨a, b⟩ := h; omega

variable {X : Cls} {q : Nat} {c : Plan.Core}

/-- `halted_rest`, `j` frames later. -/
theorem stopped_rest (A : CarriedOn X) (j : Nat) (hj : j ≤ 9) :
    Leg oneOne 1910 (fun q c => 1246 ≤ q ∧ 1246 + j ≤ q ∧ Timely q c ∧ Stage Never (1262 + j) c ∧ ¬ Down c.p.ram ∧ X q c ∧ 38793 + 23 * j ≤ left c.p.ram + 24 * q) (Rest X) := by
  refine Leg.before ?_
  rintro q₀ c₀ ⟨lt, _, hq, t, s, dn, x, b⟩
  have a := t.clock
  refine (onward_never walk_checks near_checks A (c₀.p.ram 0x762) 1910 q₀ (1262 + j) (9624 - left c₀.p.ram) (by omega) (by omega)).mono (fun _ _ h => h)
    (fun q c hq ⟨k, h1, h2, p, y⟩ => ?_) q₀ c₀ ⟨Nat.le_refl _, s, dn, ⟨⟨t.untouched.timer, t.untouched.task, by omega⟩, t.up, rfl, t.untouched⟩, x⟩
  have l := p.ticking.left
  rcases y with ⟨e, s, dn, y⟩ | f | f
  · exact ⟨.late, s.near.1, s.near.2, by omega, p.pole, p.up, dn, y, s.timer, by omega, by omega, s.hither dn (by decide)⟩
  · exact ⟨.dead, by show 163 ≤ q; omega, f.fallen p.up, .inr (by omega)⟩
  · exact sink_node (f.sinking p (by omega)) p.ticking.timer (by omega) (by omega)

/-- What the free frames start from: 8 moves of `$77F` or more since the start, he holds nothing, and nothing else is known of him. -/
structure Loose (N E M q : Nat) (c : Plan.Core) : Prop extends Nearing q c where
  since : 1254 ≤ q
  moves : Tied (N + 8) E M q c.p.ram

theorem stage_timely {n : Nat} {F : Nat → Smb.Bound.Opening33.X → Nat → Prop} (s : Stage F n c) (u : Untouched c.p.ram) (up : c.p.ram 0x759 = 0) (l : 10000 ≤ left c.p.ram + q)
    (v : 38793 ≤ left c.p.ram + 24 * q) : Timely q c := ⟨s.near.1.widen near_last_area, s.near.2, up, u, l, v⟩

/-- **Below pixel 3132.5.** -/
theorem slow_leg (A : CarriedOn X) (N E M : Nat) :
    Leg oneOne 1910 (fun q c => ShortWith X q c ∧ pace c.p.ram < 801920 ∧ Tied N E M q c.p.ram) fun q c => (Loose (N + 1) E M q c ∧ X q c) ∨ Rest X q c := by
  have K1 := walk_checks
  have K2 := near_checks
  let I : Cls := fun q c => ∃ k, k < 9 ∧ 1246 + k ≤ q ∧ Stage Slower (1262 + k) c ∧ Calm8 c.p.ram ∧ Untouched c.p.ram ∧ c.p.ram 0x759 = 0 ∧ 10000 ≤ left c.p.ram + q ∧
    38793 + 23 * k ≤ left c.p.ram + 24 * q ∧ Tied (N + k) E M q c.p.ram ∧ X q c
  let B : Cls := fun q c => ∃ j, j ≤ 9 ∧ 1246 ≤ q ∧ 1246 + j ≤ q ∧ Timely q c ∧ Stage Never (1262 + j) c ∧ ¬ Down c.p.ram ∧ X q c ∧ 38793 + 23 * j ≤ left c.p.ram + 24 * q
  have tail : Leg oneOne 1910 B (Rest X) := by
    rintro q₀ c₀ ⟨j, hj, h⟩
    exact stopped_rest A j hj q₀ c₀ h
  refine Leg.comp (B := B) (E := fun q c => (Loose (N + 1) E M q c ∧ X q c) ∨ Rest X q c) ?_ (tail.mono (fun _ _ h => h) fun _ _ _ h => .inr h)
  refine Leg.of_inv I (fun q c ⟨s, p, ph⟩ => ?_) (fun q c _ ⟨k, hk, _, s, ca, _⟩ => ?_) fun q c m c' lt ⟨k, hk, hq, s, ca, u, up, l, v, ph, x⟩ t _ => ?_
  · obtain ⟨lo, h⟩ := short_nearing s
    refine ⟨0, by decide, lo, s.2.1.swap fun _ _ => ⟨Nat.le_refl _, by omega⟩, h.calm, h.untouched, h.up, h.clock, h.units, ph, s.2.2⟩
  · exact (s.next K1 K2 slower (by decide) (by omega) (by rintro (e | e) <;> rw [ca.engine] at e <;> cases e)).1
  have d : ¬ Down c.p.ram := by rintro (e | e) <;> rw [ca.engine] at e <;> cases e
  have N0 : Nearing q c := ⟨stage_timely s u up l (by omega), ca⟩
  obtain ⟨_, T, sk⟩ := (N0.next (by omega)).2 m c' t
  obtain ⟨rfl, y⟩ := (s.next K1 K2 slower (by decide) (by omega) d).2 m c' t
  have play := T.entry.ram.mem.base.2.1
  have runs := (Area.clock_runs last_fits N0.entry u.timer u.task (by rw [ca.engine]; decide) (tick_of main_spec t) play).2.2.2
  have v' : 38793 + 23 * (k + 1) ≤ left c'.p.ram + 24 * (q + 1) := by unfold Play.left at v ⊢; omega
  have x' : X (q + 1) c' := A.next x (by unfold Gone Leaves; rw [ca.engine]; decide) t
  have ph' := Area.tied last_fits N0.entry u.timer N0.idle u.task ca.timer (N0.toTimely.hundred (by omega)) ph t play
  obtain ⟨_, _, z6⟩ := s.size walk_sizes near_sizes K1 K2 slower (by decide) (by omega) ca.engine ca.small t
  rcases y with ⟨d', s'⟩ | f | f
  · by_cases e8 : c'.p.ram 0x0E = 8
    · have ca' : Calm8 c'.p.ram := ⟨e8, s'.timer e8, z6.resolve_right (by rw [e8]; decide)⟩
      rcases s.turn K1 K2 slower (by decide) (by omega) ca.engine t with ⟨h9, _⟩ | ⟨h9, _⟩
      · exact .inl ⟨k, hk, by omega, s.paused K1 K2 slower (by decide) (by omega) ca.engine t h9, ca', T.untouched, T.up, T.clock, by omega,
          ph'.elim (fun h => h.mono (by omega) (Nat.le_refl _)) (·.2), x'⟩
      have ph' : Tied (N + (k + 1)) E M (q + 1) c'.p.ram := ph'.resolve_right fun h => up_one h.1 h9
      by_cases last : k + 1 = 9
      · obtain rfl : k = 8 := by omega
        exact .inr (.inr (.inl ⟨⟨⟨T, ca'⟩, by omega, by rw [show N + 1 + 8 = N + (8 + 1) by omega]; exact ph'⟩, x'⟩))
      · exact .inl ⟨k + 1, by omega, by omega, s', ca', T.untouched, T.up, T.clock, v', ph', x'⟩
    · exact .inr (.inl ⟨k + 1, by omega, by omega, by omega, T, s'.stopped e8, d', x', v'⟩)
  · exact .inr (.inr (.inr (T.dead (by omega) f.engine)))
  · exact .inr (.inr (.inr (T.sunk (by omega) (sk f.engine))))

#print axioms slow_leg
end Smb.Level.Surface.Wide
