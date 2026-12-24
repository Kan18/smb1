import Smb.Level.Surface.UnitLeg

/-!
# The graph of 1-1 with the last unit of the game timer on small Mario's way

`CloseUnit T` is what is asked of the ending: `Lattice.Close` with `Geared 1227 19 38337` in place of `Phased 1227 19` and `369 ≤ count`. `bound_of_ways` joins
`small_way` and an ending with any graph that has all the other ways (`Aside`). `others` is such a graph up to `T` = 1763: the nodes of `Lattice` without small Mario's.
-/
namespace Smb.Level.Surface.Unit
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level Smb.Level.Surface
open Smb.Bound.Sweep (Aligned carried PageStart HalfRestart)
open Smb.Level.Room (Sinking RoomStart Siding Risen Small)

/-! ## Small Mario, and anyone else -/

/-- An invariant of the ending that lasts until `T` from small Mario's earliest place short of the pole, with the sharp bound on the timer. -/
def CloseUnit (T : Nat) : Prop := ∃ I, Bides T I ∧ ∀ q c, 1246 ≤ q → Entry near.Between c → Untouched c.p.ram → c.p.ram 0x0E = 8 → c.p.ram 0x747 = 0 →
  c.p.ram 0x756 = 0 → Geared 1227 19 38337 q c.p.ram → 10000 ≤ left c.p.ram + q → I q c

theorem short_leg {b T : Nat} (C : CloseUnit T) (hT : T ≤ 1910) : Leg oneOne T Short1 (Aside b) := by
  obtain ⟨I, B, enter⟩ := C
  refine ((closing_leg (L := 10000) (by decide) B hT).since (start := 1246)).mono
    (fun q c ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => by
      have dn : ¬ Down c.p.ram := by rintro (e | e) <;> rw [h6] at e <;> cases e
      exact ⟨h1, h2, h3, h4, h5, dn, enter q c h1 h2 h4 h6 h7 h8 h9 h10, h10⟩)
    fun q c hq ⟨h1, h2⟩ => ?_
  rcases h2 with p | ⟨s, u, l⟩
  · exact ⟨.dead, by simp, by show 163 ≤ q; omega, ⟨p.entry, p.aligned, p.engine, p.up⟩, .inr (by omega)⟩
  · exact ⟨.sink, by simp, .inl ⟨by omega, by omega⟩, s, u.timer⟩

/-- **The bound from the ending and a graph for the other ways.** -/
theorem bound_of_ways {b T : Nat} {ι : Type} (A : ι → Cls) (C : CloseUnit T) (hT : T ≤ 1910) (aside : ∀ q c, Aside b q c → ∃ i, A i q c)
    (legs : ∀ i, Leg oneOne T (A i) fun q c => ∃ j, A j q c) : oneOne.Bound (32 + T + 1) := by
  let N : Option ι → Cls := fun i => i.elim (fun q c => q = 0 ∧ Boot.Start c) A
  have some {q : Nat} {c : Plan.Core} (h : ∃ i, A i q c) : ∃ j, N j q c := h.elim fun i h => ⟨.some i, h⟩
  refine bound_of_graph oneOne T N (fun c h => ⟨.none, rfl, h⟩) fun i => ?_
  match i with
  | .none =>
    refine Leg.comp (B := Short1) ((small_way (b := b) hT).mono (fun _ _ h => h) fun q c _ h => h.imp id fun h => some (aside q c h)) ?_
    exact (short_leg C hT).mono (fun _ _ h => h) fun q c _ h => some (aside q c h)
  | .some i => exact (legs i).mono (fun _ _ h => h) fun _ _ _ h => some h

/-! ## The other ways: the nodes of `Lattice` without small Mario's -/

inductive Spot
  | hurt | page | page5 | half | dead | over | last | grown | sink | room | fallout | side | risen | late

def spots (b T : Nat) : Spot → Cls
  | .hurt => Hurt
  | .page => fun q c => 318 ≤ q ∧ PageStart 0 c
  | .page5 => nodes .page5
  | .half => nodes .half
  | .dead => nodes .dead
  | .over => nodes .over
  | .last => nodes .last
  | .grown => fun q c => ∃ n k, n ≤ 1262 ∧ n ≤ q + 16 ∧ 1015 ≤ q ∧ k + 488 ≤ q ∧ Stage Never n c ∧ ¬ Down c.p.ram ∧ ∃ o, Clocked o k c.p.ram
  | .sink => fun q c => Early 586 (b + 586) 0 q c.p.ram ∧ Sinking c ∧ Timer c.p.ram
  | .room => fun q c => Early 677 (b + 677) 67 q c.p.ram ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram
  | .fallout => fun q c => 622 ≤ q ∧ Fallout c
  | .side => fun q c => Early (b + 91) (b + 754) 67 q c.p.ram ∧ Siding c ∧ c.p.ram 0x787 ≤ 0x18
  | .risen => fun q c => Early (b + 373) (b + 1036) 325 q c.p.ram ∧ Risen c
  | .late => fun q c => b + 586 ≤ q ∧ Entry near.Between c ∧ Aligned c ∧ Untouched c.p.ram ∧ c.p.ram 0x759 = 0 ∧ ¬ Down c.p.ram ∧
      T ≤ q + count c.p.ram + 140 ∧ 9600 ≤ left c.p.ram + q

variable {b T : Nat}

/-- How play from a start of the level ends. -/
theorem play_ends {start N k q : Nat} {c : Plan.Core} (hs : 163 ≤ start) (hN : 585 ≤ start + N) (hq : start + k ≤ q) (p : Clocked 0 k c.p.ram)
    (hk : k ≤ 1261) (x : k = 1261 ∧ Stage Fast 1261 c ∧ ¬ Down c.p.ram ∨ Fell k c ∨ N < k ∧ Piped k c) : ∃ j, spots b T j q c := by
  have hc := p.count
  have hl := p.ticking.left
  rcases x with ⟨e, s, d⟩ | f | ⟨l, f⟩
  · exact ⟨.last, by show 1424 ≤ q; omega, s.near.1, s.near.2, p.pole, p.up, d, by omega, by omega⟩
  · refine ⟨.dead, by show 163 ≤ q; omega, f.fallen p.up, ?_⟩
    have := f.screen
    by_cases e : 577 ≤ q
    · exact .inr e
    · exact .inl ⟨p.other, screen_page (by omega)⟩
  · exact ⟨.sink, .inl ⟨by omega, by omega⟩, f.sinking p (by omega), p.ticking.timer⟩

section
variable (P1 : Pipe.blank.Checks Pipe.blankKit) (P2 : Pipe.cap.Checks Pipe.capKit) (K1 : walk.Checks walkKit) (K2 : near.Checks nearKit)
include P1 P2 K1 K2

theorem hurt_spot : Leg oneOne T (spots b T .hurt) fun q c => ∃ j, spots b T j q c := by
  rintro q₀ c₀ ⟨k, hq, hk, p, dn, s, g⟩
  exact (play_from P1 P2 K1 K2 Pipe.never_run (by decide) 16 0 T 163 k hk).mono (E' := fun q c => ∃ j, spots b T j q c) (fun _ _ h => h)
    (fun q c _ ⟨k, h1, h2, h3, h4⟩ => play_ends (by decide) (by decide) h1 h3 h2 h4) q₀ c₀ ⟨hq, s, dn, p, .inr (g.imp id fun g => ⟨255, by omega, g.2⟩)⟩

theorem page_spot : Leg oneOne T (spots b T .page) fun q c => ∃ j, spots b T j q c := by
  rintro q₀ c₀ ⟨hq, h⟩
  obtain ⟨s, dn, p⟩ := h.surface (.inl rfl)
  exact (play_from P1 P2 K1 K2 Pipe.runner366 (by decide) 0 0 T 318 0 (by decide)).mono (E' := fun q c => ∃ j, spots b T j q c) (fun _ _ h => h)
    (fun q c _ ⟨k, h1, h2, h3, h4⟩ => play_ends (by decide) (by decide) h1 h3 h2 h4) q₀ c₀ ⟨hq, s, dn, p, .inr (.inl ⟨Nat.le_refl _, Lattice.page_stage h⟩)⟩

omit P1 P2
/-- Play that starts at charge 732 or later, `n₀` frames further in. -/
theorem play_late {o : UInt8} {F n₀ N} (R : Runner 3155 N F) (hN : N ≤ 1302) (h0 : n₀ < N) (hl : 1424 ≤ 732 + (N - n₀)) :
    Leg oneOne T (fun q c => 732 ≤ q ∧ Stage F n₀ c ∧ ¬ Down c.p.ram ∧ Clocked o 0 c.p.ram) fun q c => ∃ j, spots b T j q c := by
  refine (through K1 K2 o T 732 n₀ R hN h0).mono (fun _ _ h => h) ?_
  rintro q c _ ⟨k, hq, hk, p, x⟩
  have hc := p.count
  have hl := p.ticking.left
  rcases x with ⟨e, s, d⟩ | f | f
  · exact ⟨.last, by show 1424 ≤ q; omega, s.near.1, s.near.2, p.pole, p.up, d, by omega, by omega⟩
  · exact ⟨.dead, by show 163 ≤ q; omega, f.fallen p.up, .inr (by omega)⟩
  · exact ⟨.sink, .inl ⟨by omega, by omega⟩, f.sinking p (by omega), p.ticking.timer⟩

theorem page5_spot : Leg oneOne T (spots b T .page5) fun q c => ∃ j, spots b T j q c :=
  (play_late K1 K2 fast (by decide) (by decide) (by decide)).mono (fun _ _ h => ⟨h.1, h.2.surface (.inr rfl)⟩) fun _ _ _ h => h

theorem half_spot : Leg oneOne T (spots b T .half) fun q c => ∃ j, spots b T j q c := by
  intro q₀ c₀ h
  exact (play_late (o := c₀.p.ram 0x762) K1 K2 halfway (by decide) (by decide) (by decide)).mono (fun _ _ h => h) (fun _ _ _ h => h) q₀ c₀ ⟨h.1, h.2.surface⟩
end

/-! ## A death, the end of a game -/

theorem dead_spot : Leg oneOne T (spots b T .dead) fun q c => ∃ j, spots b T j q c := by
  rintro q₀ c₀ ⟨hq, f, h | h⟩
  · refine (fell_leg_early T 163).mono (A' := fun q c => 163 ≤ q ∧ Fallen c ∧ c.p.ram 0x762 = 0 ∧ c.p.ram 0x71A < 5) (fun _ _ h => h)
      (fun q c _ h => ?_) q₀ c₀ ⟨hq, f, h⟩
    rcases h with ⟨h, s⟩ | ⟨h, p, hp, s⟩
    · exact ⟨.page, h, s⟩
    · exact ⟨.over, by show 163 ≤ q; omega, 0, p, .inl rfl, hp, s⟩
  · refine (fell_leg T 577).mono (A' := fun q c => 577 ≤ q ∧ Fallen c) (fun _ _ h => h) (fun q c _ h => ?_) q₀ c₀ ⟨h, f⟩
    rcases h with ⟨h, s | s | s⟩ | ⟨h, v, p, hv, hp, s⟩
    · exact ⟨.page, by show 318 ≤ q; omega, s⟩
    · exact ⟨.page5, by show 732 ≤ q; omega, s⟩
    · exact ⟨.half, by show 732 ≤ q; omega, s⟩
    · exact ⟨.over, by show 163 ≤ q; omega, v, p, hv.imp id fun e => ⟨e, by omega⟩, hp, s⟩

theorem over_spot : Leg oneOne T (spots b T .over) fun q c => ∃ j, spots b T j q c := by
  rintro q₀ c₀ ⟨hq, v, p, hv, hp, s⟩
  rcases hv with rfl | ⟨rfl, h⟩
  · exact (over_from (.inl rfl) hp T 163).mono (A' := fun q c => 163 ≤ q ∧ Finished 0 p c) (fun _ _ h => h)
      (fun q c _ h => ⟨.page, h.1, h.2.resolve_right fun x => absurd x.1 (by decide)⟩) q₀ c₀ ⟨hq, s⟩
  · refine (over_from (.inr rfl) hp T 577).mono (A' := fun q c => 577 ≤ q ∧ Finished 5 p c) (fun _ _ h => h) (fun q c _ ⟨h, x⟩ => ?_) q₀ c₀ ⟨h, s⟩
    rcases x with s | ⟨_, s⟩
    · exact ⟨.page, by show 318 ≤ q; omega, s⟩
    · exact ⟨.half, by show 732 ≤ q; omega, s⟩

theorem fallout_spot : Leg oneOne T (spots b T .fallout) fun q c => ∃ j, spots b T j q c :=
  (drop_leg T 622).mono (fun _ _ h => h) fun q c _ ⟨le, h⟩ => by
    rcases h with h | h | h
    · exact ⟨.page, by show 318 ≤ q; omega, h⟩
    · exact ⟨.page5, by show 732 ≤ q; omega, h⟩
    · exact ⟨.half, by show 732 ≤ q; omega, h⟩

/-! ## The other ways through the bonus pipe -/

/-- He grew or was hit behind the exit pipe: 1302 less the index is left, since the count from 1031 was his start from rest. -/
theorem grown_spot (K1 : walk.Checks walkKit) (K2 : near.Checks nearKit) (hT : T ≤ 1910) (hb : b + 586 ≤ 1256)
    (total : ∀ q n, b + 586 ≤ q → 10088 ≤ q + 24 * n → T ≤ q + n + 140) :
    Leg oneOne T (spots b T .grown) fun q c => ∃ j, spots b T j q c := by
  refine Leg.before ?_
  rintro q₀ c₀ ⟨lt, n, k₀, h1, h2, h3, h4, s, dn, o, p⟩
  refine (through_from K1 K2 o T q₀ n k₀ never (by decide) (by omega) (by omega)).mono (fun _ _ h => h)
    (fun q c hq ⟨k, h5, h6, p, x⟩ => ?_) q₀ c₀ ⟨Nat.le_refl _, s, dn, p⟩
  have l := p.ticking.left
  have cl : (c.p.ram 0x787).toNat ≤ 24 := UInt8.le_iff_toNat_le.1 p.ticking.timer.clock
  rcases x with ⟨e, s, dn⟩ | f | f
  · exact ⟨.late, by omega, s.near.1, s.near.2, p.pole, p.up, dn, total q _ (by omega) (by unfold Play.left at *; omega), by omega⟩
  · exact ⟨.dead, by show 163 ≤ q; omega, f.fallen p.up, .inr (by omega)⟩
  · exact ⟨.sink, .inl ⟨by omega, by omega⟩, f.sinking p (by omega), p.ticking.timer⟩

theorem sink_spot : Leg oneOne T (spots b T .sink) fun q c => ∃ j, spots b T j q c := by
  rintro q₀ c₀ ⟨a, s, t⟩
  rcases a with ⟨a, l⟩ | ⟨a, l⟩
  · exact (Room.into_room_left 9787 T 586).mono (E' := fun q c => ∃ j, spots b T j q c) (fun _ _ h => h)
      (fun q c _ ⟨h1, h2, h3, h4, h5⟩ => ⟨.room, .inl ⟨h1, h5⟩, h2, h3, h4⟩) q₀ c₀ ⟨a, s, t.digits, t.clock, l⟩
  · exact (Room.into_room_left 9000 T (b + 586)).mono (E' := fun q c => ∃ j, spots b T j q c) (fun _ _ h => h)
      (fun q c _ ⟨h1, h2, h3, h4, h5⟩ => ⟨.room, .inr ⟨by omega, by omega⟩, h2, h3, h4⟩) q₀ c₀ ⟨a, s, t.digits, t.clock, l⟩

theorem room_spot (R : RoomLeg 82) (hb : b ≤ 668) (hT : T ≤ 1910) : Leg oneOne T (spots b T .room) fun q c => ∃ j, spots b T j q c := by
  rintro q₀ c₀ ⟨a, s, k, t⟩
  rcases a with ⟨a, l⟩ | ⟨a, l⟩
  · exact (R (9787 + 67) T 677 (by omega)).mono (E' := fun q c => ∃ j, spots b T j q c) (fun _ _ h => h)
      (fun q c _ h => h.elim (fun ⟨h1, h2, h3, h4⟩ => ⟨.side, .inl ⟨by omega, h4⟩, h2, h3⟩) fun ⟨h1, h2⟩ => ⟨.fallout, by show 622 ≤ q; omega, h2⟩) q₀ c₀ ⟨a, s, k, t, l⟩
  · refine (R 9000 T (max 622 (b + 677)) (by omega)).mono (E' := fun q c => ∃ j, spots b T j q c) (fun _ _ h => h)
      (fun q c _ h => h.elim (fun ⟨h1, h2, h3, h4⟩ => ⟨.side, .inr ⟨by omega, h4⟩, h2, h3⟩) fun ⟨h1, h2⟩ => ⟨.fallout, by show 622 ≤ q; omega, h2⟩) q₀ c₀ ⟨by omega, s, k, t, l⟩

theorem side_spot : Leg oneOne T (spots b T .side) fun q c => ∃ j, spots b T j q c := by
  rintro q₀ c₀ ⟨a, s, k⟩
  have k' : (c₀.p.ram 0x787).toNat ≤ 24 := UInt8.le_iff_toNat_le.1 k
  refine (Room.rise_count T q₀ (count c₀.p.ram)).mono (A' := fun q c => q₀ ≤ q ∧ Siding c ∧ count c.p.ram = count c₀.p.ram) (fun _ _ h => h)
    (fun q c _ ⟨h1, h2, h3⟩ => ⟨.risen, ?_, h2⟩) q₀ c₀ ⟨Nat.le_refl _, s, rfl⟩
  have e : left c.p.ram = 24 * count c.p.ram + 24 := by unfold Play.left; rw [h2.timer.2.2]; rfl
  unfold Early at a ⊢
  rw [e]
  unfold Play.left at a
  omega

theorem risen_spot (K1 : walk.Checks walkKit) (K2 : near.Checks nearKit) (hT : T ≤ 1910) (low : 531 ≤ b)
    (total : ∀ q n, b + 586 ≤ q → 10088 ≤ q + 24 * n → T ≤ q + n + 140) (late : T ≤ b + 1249) :
    Leg oneOne T (spots b T .risen) fun q c => ∃ j, spots b T j q c := by
  refine Leg.before ?_
  rintro q₀ c₀ ⟨lt, a, s⟩
  have a' : 9000 ≤ left c₀.p.ram + q₀ := by unfold Early at a; omega
  refine (approach_any K1 K2 (c₀.p.ram 0x762) T q₀ (9624 - left c₀.p.ram) (by omega)).mono (A' := fun q c => q₀ ≤ q ∧ Risen c ∧
      c.p.ram 0x762 = c₀.p.ram 0x762 ∧ left c₀.p.ram ≤ left c.p.ram) (fun q c h => ⟨h.1, h.2.1, h.2.2.1, by have := h.2.2.2; omega⟩)
    (fun q c hq ⟨k, h1, h2, p, x⟩ => ?_) q₀ c₀ ⟨Nat.le_refl _, s, rfl, Nat.le_refl _⟩
  have l := p.ticking.left
  have cl : (c.p.ram 0x787).toNat ≤ 24 := UInt8.le_iff_toNat_le.1 p.ticking.timer.clock
  rcases x with ⟨e, s, dn⟩ | f | f
  · refine ⟨.late, ?_, s.near.1, s.near.2, p.pole, p.up, dn, ?_, by rcases a with a | a <;> omega⟩
    · rcases a with a | a <;> omega
    · rcases a with a | a
      · refine total q _ (by omega) ?_
        unfold Play.left at *; omega
      · omega
  · exact ⟨.dead, by show 163 ≤ q; rcases a with a | a <;> omega, f.fallen p.up, .inr (by rcases a with a | a <;> omega)⟩
  · refine ⟨.sink, ?_, f.sinking p (by omega), p.ticking.timer⟩
    rcases a with a | a
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩

theorem late_spot (hT : T ≤ 1910) (low : 531 ≤ b) (high : b ≤ 668) (hl : 1310 ≤ T) : Leg oneOne T (spots b T .late) fun q c => ∃ j, spots b T j q c := by
  have e : T + (1910 - T) = 1910 := by omega
  have h := last_leg
  rw [← e] at h
  refine ((h.ahead (1910 - T)).since (start := b + 586)).mono (fun q c ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, by omega, by omega⟩)
    fun q c hq ⟨h1, h2⟩ => ?_
  rcases h2 with p | ⟨s, u, l⟩
  · exact ⟨.dead, by show 163 ≤ q; omega, ⟨p.entry, p.aligned, p.engine, p.up⟩, .inr (by omega)⟩
  · exact ⟨.sink, .inr ⟨by omega, by omega⟩, s, u.timer⟩

theorem last_spot (hT : T ≤ 1910) (high : b ≤ 668) : Leg oneOne T (spots b T .last) fun q c => ∃ j, spots b T j q c := by
  refine ((from_late.since (start := 1424)).mono (fun _ _ h => h) fun q c _ ⟨h1, h2⟩ => ?_).deadline hT
  rcases h2 with f | ⟨s, u, l⟩
  · exact ⟨.dead, by show 163 ≤ q; omega, f, .inr (by omega)⟩
  · exact ⟨.sink, .inr ⟨by omega, by omega⟩, s, u.timer⟩

/-! ## The bound -/

theorem aside_spot {q : Nat} {c : Plan.Core} (h : Aside b q c) : ∃ j, spots b T j q c := by
  obtain ⟨j, hj, h⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.hurt, h⟩
  · exact ⟨.last, h⟩
  · exact ⟨.dead, h⟩
  · exact ⟨.sink, h⟩
  · exact ⟨.fallout, h⟩
  · exact ⟨.grown, h⟩

/-- **The other ways**, up to `T`. -/
theorem others (R : RoomLeg 82) (hb : b + 586 ≤ 1256) (hb' : b ≤ 668) (low : 531 ≤ b) (hT : T ≤ 1910) (hl : 1310 ≤ T)
    (total : ∀ q n, b + 586 ≤ q → 10088 ≤ q + 24 * n → T ≤ q + n + 140) (late : T ≤ b + 1249) (i : Spot) :
    Leg oneOne T (spots b T i) fun q c => ∃ j, spots b T j q c := by
  have P1 := Pipe.blank_checks
  have P2 := Pipe.cap_checks
  match i with
  | .hurt => exact hurt_spot P1 P2 walk_checks near_checks
  | .page => exact page_spot P1 P2 walk_checks near_checks
  | .page5 => exact page5_spot walk_checks near_checks
  | .half => exact half_spot walk_checks near_checks
  | .dead => exact dead_spot
  | .over => exact over_spot
  | .last => exact last_spot hT hb'
  | .grown => exact grown_spot walk_checks near_checks hT hb total
  | .sink => exact sink_spot
  | .room => exact room_spot R hb' hT
  | .fallout => exact fallout_spot
  | .side => exact side_spot
  | .risen => exact risen_spot walk_checks near_checks hT low total late
  | .late => exact late_spot hT low hb' hl

/-- 1796 frames, from the ending with the sharper timer. -/
theorem any_1796_of_unit (C : CloseUnit 1763) : Plan.CpuCleanBound 1796 :=
  (bound_oneOne 1796).1 (bound_of_ways (b := 668) (spots 668 1763) C (by decide) (fun _ _ => aside_spot)
    (others room_leg_82 (by decide) (by decide) (by decide) (by decide) (by decide) (fun q n h1 h2 => by omega) (by decide)))

#print axioms short_leg
#print axioms bound_of_ways
#print axioms any_1796_of_unit
end Smb.Level.Surface.Unit
