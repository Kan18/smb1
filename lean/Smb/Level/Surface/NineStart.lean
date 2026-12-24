import Smb.Level.Surface.NinthLeg
import Smb.Level.Surface.EightFree
import Smb.Level.Surface.WideFree

/-!
# Small Mario's first nine moves behind pixel 3155's node, all cases

`far_leg`: from below pixel 3132.5 nine moves go by without a grab, as in `slow_leg`; `Free` holds behind them, from what is known in front of the last one and short of pixel 3155 behind it.
`nine_start`: this and `nine_leg_short` together, in the form of `Ends.start` in `WideClose`: `Loosed P`, or a grab with its cost (`Took`), or `Rest`.

The number of moves in `Tied` is a lower bound: `$77F` may have moved more often than he. So `Loosed` asks for `P d` for every `d` from 9 on, not for `P 9` alone.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Smb.Level.Surface.Unit Stride
open Smb.Level.Surface.Steer (Fitted)

variable {X Y Z Free : Smb.Level.Cls} {P Hold U : Nat → Smb.Level.Cls} {N E M q k w : Nat} {c c' : Plan.Core} {r : Ram}

theorem GrippedBy.took (h : GrippedBy w N E M q r) (e : w + 125 ≤ k) : Took k N E M q r := by
  obtain ⟨n, h1, h2⟩ := h
  exact ⟨n, by omega, h2⟩

/-! ## Far back -/

/-- **What the ninth move says of one far back**: he is short of pixel 3152.5 in front of it and of 3155 behind it. -/
def GoesFar (X Free : Smb.Level.Cls) : Prop := ∀ {q c c'}, Nearing q c → X q c → pace c.p.ram < 807040 → X (q + 1) c' → Tick oneOne c 1 c' → Nearing (q + 1) c' →
  pace c'.p.ram < 807680 → Free (q + 1) c'

theorem slower_place {k : Nat} (hk : k ≤ 9) (s : Stage Slower (1262 + k) c) (e8 : c.p.ram 0x0E = 8) : pace c.p.ram < 801920 + 640 * k := by
  rcases s.phase_of.unjolted e8 with u | u
  · have := u.run _ (.inl rfl); unfold Slower at this; omega
  · have := u.run _ (.inl rfl); unfold Behind58 at this; omega

/-- **Below pixel 3132.5**: `slow_leg`, with `Free` behind it. -/
theorem far_leg (A : CarriedOn X) (goes : GoesFar X Free) (N E M : Nat) :
    Leg oneOne 1910 (fun q c => ShortWith X q c ∧ pace c.p.ram < 801920 ∧ Tied N E M q c.p.ram) fun q c => (Loose (N + 1) E M q c ∧ X q c ∧ Free q c) ∨ Rest X q c := by
  have K1 := walk_checks
  have K2 := near_checks
  let I : Smb.Level.Cls := fun q c => ∃ k, k < 9 ∧ 1246 + k ≤ q ∧ Stage Slower (1262 + k) c ∧ Calm8 c.p.ram ∧ Untouched c.p.ram ∧ c.p.ram 0x759 = 0 ∧ 10000 ≤ left c.p.ram + q ∧
    38793 + 23 * k ≤ left c.p.ram + 24 * q ∧ Tied (N + k) E M q c.p.ram ∧ X q c
  let B : Smb.Level.Cls := fun q c => ∃ j, j ≤ 9 ∧ 1246 ≤ q ∧ 1246 + j ≤ q ∧ Timely q c ∧ Stage Never (1262 + j) c ∧ ¬ Down c.p.ram ∧ X q c ∧ 38793 + 23 * j ≤ left c.p.ram + 24 * q
  have tail : Leg oneOne 1910 B (Rest X) := by
    rintro q₀ c₀ ⟨j, hj, h⟩
    exact stopped_rest A j hj q₀ c₀ h
  refine Leg.comp (B := B) (E := fun q c => (Loose (N + 1) E M q c ∧ X q c ∧ Free q c) ∨ Rest X q c) ?_ (tail.mono (fun _ _ h => h) fun _ _ _ h => .inr h)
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
      have ph' : Tied (N + (k + 1)) E M (q + 1) c'.p.ram := ph'.resolve_right fun h => Smb.Level.Pipe.up_one h.1 h9
      by_cases last : k + 1 = 9
      · obtain rfl : k = 8 := by omega
        exact .inr (.inr (.inl ⟨⟨⟨T, ca'⟩, by omega, by rw [show N + 1 + 8 = N + (8 + 1) by omega]; exact ph'⟩, x',
          goes N0 x (slower_place (k := 8) (by decide) s ca.engine) x' t ⟨T, ca'⟩ (slower_place (k := 9) (by decide) s' e8)⟩))
      · exact .inl ⟨k + 1, by omega, by omega, s', ca', T.untouched, T.up, T.clock, v', ph', x'⟩
    · exact .inr (.inl ⟨k + 1, by omega, by omega, by omega, T, s'.stopped e8, d', x', v'⟩)
  · exact .inr (.inr (.inr (T.dead (by omega) f.engine)))
  · exact .inr (.inr (.inr (T.sunk (by omega) (sk f.engine))))

/-! ## Together -/

/-- `P d` for every `d` from 9 on: the exact number of moves is not known. -/
def From9 (P : Nat → Smb.Level.Cls) (q : Nat) (c : Plan.Core) : Prop := ∀ d, 9 ≤ d → P d q c

theorem Loose.loosed (h : Loose (N + 1) E M q c) (p : From9 P q c) : Loosed P N E M q c := by
  obtain ⟨n, n1, n2, n3, n4⟩ := h.moves
  exact ⟨h.toNearing, h.since, n - N, by omega, by omega, by rw [show N + (n - N) = n by omega]; exact n3, by omega, p _ (by omega)⟩

/-- **What the first nine moves ask.** `Y`: the map and what else is known of him in them. -/
structure Nine (X Y : Smb.Level.Cls) (U P Hold : Nat → Smb.Level.Cls) : Prop where
  maps : Maps9 X Y
  /-- At the node, from pixel 3132.5 on. -/
  start : ∀ {q c}, ShortAt X U q c → q ≤ 1282 → 801920 ≤ pace c.p.ram → Y q c ∧ ∃ n, 1015 + n ≤ q ∧ Fitted 0 n c
  high : Takes8 X Y (Hold 133)
  ninth : Takes9 X Y fun q c => ∃ k, 125 ≤ k ∧ Hold k q c
  goes : Goes9 X Y (From9 P)
  far : GoesFar X (From9 P)

/-- **The first nine moves**: `Ends.start`. -/
theorem nine_start (A : CarriedOn X) (F : Nine X Y U P Hold) (N E M : Nat) :
    Leg oneOne 1910 (fun q c => (ShortAt X U q c ∧ q ≤ 1282) ∧ Tied N E M q c.p.ram)
      fun q c => Loosed P N E M q c ∨ (∃ k, Hold k q c ∧ Took k N E M q c.p.ram) ∨ Rest X q c := by
  rintro q₀ c₀ ⟨⟨s, hq⟩, ph⟩
  rcases Nat.lt_or_ge (pace c₀.p.ram) 801920 with l | l
  · exact (far_leg A F.far N E M).mono (fun _ _ h => h) (fun _ _ _ h => h.imp (fun h => h.1.loosed h.2.2) .inr) q₀ c₀ ⟨s.1, l, ph⟩
  · exact (nine_leg_short (Z := fun q c => ShortAt X U q c ∧ q ≤ 1282 ∧ 801920 ≤ pace c.p.ram) A F.maps grab_free F.high F.ninth F.goes (fun _ z => F.start z.1 z.2.1 z.2.2) N E M).mono
      (fun _ _ h => h) (fun _ _ _ h => h.imp (fun h => h.1.loosed h.2.2) (.imp (fun ⟨k, _, e, o, g⟩ => ⟨k, o, g.took e⟩) id)) q₀ c₀ ⟨⟨s.1, s, hq, l⟩, ph⟩

#print axioms far_leg
#print axioms nine_start
end Smb.Level.Surface.Wide
