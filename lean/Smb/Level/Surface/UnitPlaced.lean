import Smb.Level.Surface.UnitClose
import Smb.Level.Surface.LatePath

/-!
# More about small Mario at pixel 3155

`approach_with` is `approach_tied` with anything carried along that a run from normal control keeps (`Carried X`). The enemies are such a thing (`herd_carried`): `Herd n n`
for the number `n` of runs since the exit pipe that were not paused, up to 400 of them; behind that it is so late that the end of the level is too far away anyway
(`last_leg`). `placed_way` is `small_way` with his place and `X` at pixel 3155, the hypothesis `way` of `bound_1943_of_ways`.
-/
namespace Smb.Level.Surface.Unit
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level Smb.Level.Surface
open Smb.Bound.Sweep (Aligned)
open Smb.Level.Room (Risen)
open Smb.Level.Pipe (up_one)

/-- **What the clocks say at the exit pipe**, at charge `q`. -/
structure Departs (q : Nat) (r : Ram) : Prop where
  /-- There is time enough on the timer for all that follows. -/
  time : 3500 ≤ left r
  /-- It is 40 charges later than at best, or `n` moves of `$77F` have gone by, 996 at least, and `left + n` is at least 10043: so a grab `m` moves later is known by the moves and by the timer at once. -/
  paced : 1055 ≤ q ∨ ∃ n, 996 ≤ n ∧ n + 19 ≤ q ∧ r 0x77F = phase n ∧ 10043 ≤ left r + n
  /-- He is small, unless it is 40 charges later than at best. -/
  small : 1055 ≤ q ∨ r 0x756 = 0

theorem Tied.departs {start N E M q : Nat} {r : Ram} (h : Tied N E M q r) (hs : start ≤ q) (hP : 1055 ≤ start ∨ 996 ≤ N ∧ 19 ≤ E ∧ 10043 ≤ M) (l : 3500 ≤ left r) (z : 1055 ≤ start ∨ r 0x756 = 0) : Departs q r :=
  ⟨l, hP.imp (fun h => by omega) fun ⟨a, b, d⟩ => by obtain ⟨n, n1, n2, n3, n4⟩ := h; exact ⟨n, by omega, by omega, n3, by omega⟩, z.imp (fun h => by omega) id⟩

/-- It holds when he comes out of the exit pipe, and a run from normal control keeps it. -/
structure Carried (X : Cls) : Prop where
  start : ∀ {q : Nat} {c : Plan.Core}, 1015 ≤ q → Departs q c.p.ram → Risen c → X q c
  next : ∀ {q c c'}, X q c → c.p.ram 0x0E = 8 → Tick oneOne c 1 c' → X (q + 1) c'

theorem Carried.and {X Y : Cls} (h : Carried X) (h' : Carried Y) : Carried fun q c => X q c ∧ Y q c :=
  ⟨fun a l b => ⟨h.start a l b, h'.start a l b⟩, fun x e t => ⟨h.next x.1 e t, h'.next x.2 e t⟩⟩

/-! ## From the exit pipe -/

/-- `approach_tied`, with `X` at every exit. -/
theorem approach_with_of {X : Cls} (C : Carried X) (K1 : walk.Checks walkKit) (K2 : near.Checks nearKit) (S1 : walk.SizeChecks walkKit) (S2 : near.SizeChecks nearKit)
    (o : UInt8) (T start k₀ N E M : Nat) (h0 : 1015 ≤ start) (hT : k₀ + T ≤ start + 7000) (hk₀ : k₀ ≤ 6124) (hP : 1055 ≤ start ∨ 996 ≤ N ∧ 19 ≤ E ∧ 10043 ≤ M) :
    Leg oneOne T (fun q c => start ≤ q ∧ Risen c ∧ c.p.ram 0x756 = 0 ∧ c.p.ram 0x762 = o ∧ 9624 ≤ left c.p.ram + k₀ ∧ Tied N E M q c.p.ram)
      fun q c => X q c ∧ ∃ k j, k ≤ j ∧ start + j ≤ q ∧ k ≤ 231 ∧ Clocked o (k₀ + j) c.p.ram ∧ Tied (N + k) E M q c.p.ram ∧ Approached k c := by
  refine Leg.of_inv (fun q c => X q c ∧ ∃ k j, k ≤ j ∧ start + j ≤ q ∧ k < 231 ∧ Stage Approach (1031 + k) c ∧ c.p.ram 0x0E = 8 ∧ c.p.ram 0x756 = 0 ∧
      Clocked o (k₀ + j) c.p.ram ∧ Tied (N + k) E M q c.p.ram)
    (fun q c ⟨hq, h, s, e, t, ph⟩ => ?_) (fun q c _ ⟨_, k, j, _, _, hk, s, e8, _⟩ => ?_) fun q c m c' lt ⟨x0, k, j, kj, hq, hk, s, e8, z, p, ph⟩ t _ => ?_
  · obtain ⟨s', _, p⟩ := h.surface s t
    exact ⟨C.start (by omega) (Tied.departs ph hq hP (by omega) (.inr s)) h, 0, 0, Nat.le_refl _, hq, by decide, s', h.cells (by decide), s, e ▸ p, ph⟩
  · exact (s.next K1 K2 approaching (by decide) (by omega) (by rintro (e | e) <;> rw [e8] at e <;> cases e)).1
  have d : ¬ Down c.p.ram := by rintro (e | e) <;> rw [e8] at e <;> cases e
  obtain ⟨rfl, x⟩ := (s.next K1 K2 approaching (by decide) (by omega) d).2 m c' t
  have x1 := C.next x0 e8 t
  have p' := s.clocked p (by omega) d t x
  have ph' := s.tied e8 p (by omega) ph t (next_play x)
  obtain ⟨_, _, z6⟩ := s.size S1 S2 K1 K2 approaching (by decide) (by omega) e8 z t
  have z' (h : c'.p.ram 0x0E = 8) : c'.p.ram 0x756 = 0 := z6.resolve_right (by rw [h]; decide)
  rcases s.turn K1 K2 approaching (by decide) (by omega) e8 t with ⟨h9, e8'⟩ | ⟨h9, _⟩
  · exact .inl ⟨x1, k, j + 1, by omega, by omega, hk, s.paused K1 K2 approaching (by decide) (by omega) e8 t h9, e8', z' e8', p',
      ph'.elim (fun h => h.mono (by omega) (Nat.le_refl _)) (·.2)⟩
  have ph' : Tied (N + (k + 1)) E M (q + 1) c'.p.ram := ph'.resolve_right fun h => up_one h.1 h9
  have out (h : Approached (k + 1) c') : X (q + 1) c' ∧ ∃ k j, k ≤ j ∧ start + j ≤ q + 1 ∧ k ≤ 231 ∧ Clocked o (k₀ + j) c'.p.ram ∧ Tied (N + k) E M (q + 1) c'.p.ram ∧
      Approached k c' := ⟨x1, k + 1, j + 1, by omega, by omega, by omega, p', ph', h⟩
  rcases x with ⟨d', s'⟩ | f | f
  · by_cases e8' : c'.p.ram 0x0E = 8
    · by_cases last : k + 1 = 231
      · obtain rfl : k = 230 := by omega
        exact .inr (out (.inl ⟨rfl, s', d', .inl ⟨e8', z' e8'⟩⟩))
      · exact .inl ⟨x1, k + 1, j + 1, by omega, by omega, by omega, s', e8', z' e8', p', ph'⟩
    · have gr := (s.begun K1 K2 approaching (by decide) (by omega) e8 z t).grows s'.before d' e8'
      by_cases last : k + 1 = 231
      · obtain rfl : k = 230 := by omega
        exact .inr (out (.inl ⟨rfl, s', d', .inr gr⟩))
      · exact .inr (out (.inr (.inr (.inr ⟨by omega, s', d', gr⟩))))
  · exact .inr (out (.inr (.inl f)))
  · exact .inr (out (.inr (.inr (.inl f))))

theorem approach_with {X : Cls} (C : Carried X) (o : UInt8) (T start k₀ N E M : Nat) (h0 : 1015 ≤ start) (hT : k₀ + T ≤ start + 7000) (hk₀ : k₀ ≤ 6124) (hP : 1055 ≤ start ∨ 996 ≤ N ∧ 19 ≤ E ∧ 10043 ≤ M) :
    Leg oneOne T (fun q c => start ≤ q ∧ Risen c ∧ c.p.ram 0x756 = 0 ∧ c.p.ram 0x762 = o ∧ 9624 ≤ left c.p.ram + k₀ ∧ Tied N E M q c.p.ram)
      fun q c => X q c ∧ ∃ k j, k ≤ j ∧ start + j ≤ q ∧ k ≤ 231 ∧ Clocked o (k₀ + j) c.p.ram ∧ Tied (N + k) E M q c.p.ram ∧ Approached k c :=
  approach_with_of C walk_checks near_checks walk_sizes near_sizes o T start k₀ N E M h0 hT hk₀ hP

/-! ## At pixel 3155 -/

/-- His place is one that 231 frames from the exit pipe allow, and `X`. -/
def Placed (X : Cls) (q : Nat) (c : Plan.Core) : Prop := Stage Approach 1262 c ∧ X q c

variable {b T : Nat} {X : Cls}

theorem to_placed (C : Carried X) (hT : T ≤ 1910) : Leg oneOne T Risen1 fun q c => (Short1 q c ∧ Placed X q c) ∨ Aside b q c := by
  refine Leg.before ?_
  rintro q₀ c₀ ⟨lt, a, l₀, s, w, n, n1, n2, n3, n4⟩
  refine (approach_with C (c₀.p.ram 0x762) T q₀ (9624 - left c₀.p.ram) n 19 (left c₀.p.ram + n) a (by omega) (by omega) (by omega)).mono (A' := fun q c => q₀ ≤ q ∧ Risen c ∧ c.p.ram 0x756 = 0 ∧
      c.p.ram 0x762 = c₀.p.ram 0x762 ∧ left c₀.p.ram ≤ left c.p.ram ∧ Tied n 19 (left c₀.p.ram + n) q c.p.ram)
    (fun q c h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by have := h.2.2.2.2.1; omega, h.2.2.2.2.2⟩)
    (fun q c hq ⟨xq, k, j, h0, h1, h2, p, ph, x⟩ => ?_) q₀ c₀ ⟨Nat.le_refl _, s, w, rfl, Nat.le_refl _, n, Nat.le_refl _, n2, n3, Nat.le_refl _⟩
  have l := p.ticking.left
  have gr (n : Nat) (hn : n = 1031 + k) (s : Stage Approach n c) (dn : ¬ Down c.p.ram) (g : Grows 255 c.p.ram) : Aside b q c :=
    ⟨.grown, by simp, n, 9624 - left c₀.p.ram + j, by omega, by omega, by omega, by omega,
      s.stopped (by rcases g.engine with e | e <;> rw [e] <;> decide), dn, _, p⟩
  rcases x with ⟨e, s, dn, ⟨e8, z⟩ | g⟩ | f | f | ⟨_, s, dn, g⟩
  · obtain ⟨n', m1, m2, m3, m4⟩ := ph
    exact .inl ⟨⟨by omega, s.near.1, s.near.2, p.pole, p.up, e8, s.timer e8, z, ⟨n', by omega, by omega, m3, by omega⟩, by omega⟩, s, xq⟩
  · exact .inr (gr _ (by omega) s dn g)
  · exact .inr ⟨.dead, by simp, by show 163 ≤ q; omega, f.fallen p.up, .inr (by omega)⟩
  · exact .inr ⟨.sink, by simp, .inl ⟨by omega, by omega⟩, f.sinking p (by omega), p.ticking.timer⟩
  · exact .inr (gr _ rfl s dn g)

/-- **`small_way` with his place and `X`.** -/
theorem placed_way (C : Carried X) (hT : T ≤ 1910) :
    Leg oneOne T (fun q c => q = 0 ∧ Boot.Start c) fun q c => (Short1 q c ∧ Placed X q c) ∨ Aside b q c :=
  onward (onward (onward (onward to_pipe1 to_room1) (to_side1 hT)) to_risen1) (to_placed C hT)

/-! ## The enemies -/

/-- At most 400 runs were not paused since he came out of the exit pipe at charge 1015 or later, and the enemies are where that allows; or it is late. -/
def Herded (q : Nat) (c : Plan.Core) : Prop := (∃ n, n ≤ 400 ∧ Roamed 1015 n q c) ∨ 1416 ≤ q

/-- One more run, from normal control or from the pole. -/
theorem Herded.next {q : Nat} {c c' : Plan.Core} (h : Herded q c) (e : ¬ Leaves c.p.ram) (t : Tick oneOne c 1 c') : Herded (q + 1) c' := by
  rcases h with ⟨n, hn, R⟩ | h
  · have s := (roam_or_leaves R.entry.ram).resolve_left e
    obtain ⟨n', _, R', _⟩ := Roaming.next ⟨R, s⟩ (by omega) t
    by_cases le : n' ≤ 400
    · exact .inl ⟨n', le, R'⟩
    · exact .inr (by have := R'.clock; omega)
  · exact .inr (by omega)

theorem herd_carried : Carried Herded where
  start hq _ h := .inl ⟨0, by decide, (h.roaming hq).toRoamed⟩
  next h e t := h.next (by unfold Leaves; rw [e]; decide) t

/-- **So late the end is far enough away**, whatever he does: 1416 + 354 + 140 = 1910. -/
theorem late_short : Leg oneOne 1910 (fun q c => Short1 q c ∧ 1416 ≤ q) (Aside b) := by
  refine ((closing_leg (L := 10000) (by decide) ending_bides (Nat.le_refl _)).since (start := 1246)).mono
    (fun q c ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, l⟩ => by
      have dn : ¬ Down c.p.ram := by rintro (e | e) <;> rw [h6] at e <;> cases e
      have tm : 1770 ≤ q + count c.p.ram := by
        have k := UInt8.le_iff_toNat_le.1 h4.timer.clock
        simp only [show (0x18 : UInt8).toNat = 24 from rfl] at k
        unfold Play.left at h10
        omega
      exact ⟨h1, h2, h3, h4, h5, dn, ⟨Area.ending_entry near_fits h2 h4.timer.toTimed, fun _ => h4.timer.clock, tm, h4.stage q⟩, h10⟩)
    fun q c hq ⟨h1, h2⟩ => ?_
  rcases h2 with p | ⟨s, u, l⟩
  · exact ⟨.dead, by simp, by show 163 ≤ q; omega, ⟨p.entry, p.aligned, p.engine, p.up⟩, .inr (by omega)⟩
  · exact ⟨.sink, by simp, .inl ⟨by omega, by omega⟩, s, u.timer⟩

/-- The enemies, at most 400 runs from the exit pipe. -/
def Herd400 (q : Nat) (c : Plan.Core) : Prop := ∃ n, n ≤ 400 ∧ Roamed 1015 n q c

/-- **From boot to pixel 3155**, with his place, the enemies, and whatever else is carried. -/
theorem herded_way (C : Carried X) : Leg oneOne 1910 (fun q c => q = 0 ∧ Boot.Start c)
    fun q c => (Short1 q c ∧ Placed (fun q c => Herd400 q c ∧ X q c) q c) ∨ Aside b q c := by
  refine Leg.comp (B := fun q c => Short1 q c ∧ 1416 ≤ q) ((placed_way (b := b) (herd_carried.and C) (Nat.le_refl _)).mono (fun _ _ h => h) fun q c _ h => ?_)
    (late_short.mono (fun _ _ h => h) fun _ _ _ h => .inr h)
  rcases h with ⟨s, p, h | h, x⟩ | h
  · exact .inr (.inl ⟨s, p, h, x⟩)
  · exact .inl ⟨s, h⟩
  · exact .inr (.inr h)

#print axioms placed_way
#print axioms herded_way
end Smb.Level.Surface.Unit
