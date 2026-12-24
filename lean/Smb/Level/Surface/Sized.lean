import Smb.Level.Surface.Later
import Smb.Level.Surface.Whole
import Smb.Level.Room.WideSlow
import Smb.Level.Room.WalkStep
import Smb.Level.Surface.Approach
import Smb.Level.Room.RiseCount

/-!
# A bound for every way through 1-1, with small Mario told apart

The graph of `Whole` with two ways through the bonus room. Small Mario of the first game goes into the pipe at charge 531 or later and is `d` frames in the
room. Everyone else is late: after a mushroom Mario is not in the pipe before charge 586 (`Later`), after a death not before 686. For them the 77 frames
of `room_leg_slow` are enough. `b` is the earlier of the two at the side pipe, less the 91 frames of the way down.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level
open Smb.Bound.Sweep (Aligned carried PageStart HalfRestart)
open Smb.Level.Room (Sinking RoomStart Siding Risen Small)

/-! ## What is taken from elsewhere -/

/-- Play from the first control went on for `k` frames without a stop, and then he is hurt or grows. From frame 368 on he may be at the pipe, but he has
just begun to grow. -/
def Hurt (q : Nat) (c : Plan.Core) : Prop :=
  ∃ k, 163 + k ≤ q ∧ k < 1261 ∧ Clocked 0 k c.p.ram ∧ ¬ Down c.p.ram ∧ Stage Fast k c ∧ (16 ≤ k ∧ Pipe.Stage Pipe.Never (k - 16) c ∨ 368 ≤ k ∧ Grows 255 c.p.ram)

/-- Play from the first control is over: 1261 frames, or he is dead. -/
def Ends (q : Nat) (c : Plan.Core) : Prop :=
  ∃ k, 163 + k ≤ q ∧ k ≤ 1261 ∧ Clocked 0 k c.p.ram ∧ (k = 1261 ∧ Stage Fast 1261 c ∧ ¬ Down c.p.ram ∨ Fell k c)

/-- Small Mario goes into the pipe for the first time. -/
def First (q : Nat) (c : Plan.Core) : Prop := 531 ≤ q ∧ Sinking c ∧ c.p.ram 0x747 = 0 ∧ Small c.p.ram ∧ c.p.ram 0x756 = 0 ∧ ∃ k, 163 + k ≤ q ∧ Clocked 0 k c.p.ram

/-- From boot to one of these. -/
def FirstLeg : Prop := ∀ T, Leg oneOne T (fun q c => q = 0 ∧ Boot.Start c)
  fun q c => First q c ∨ Hurt q c ∨ Ends q c

/-- Down the pipe and into the room he stays small. -/
def DownLeg : Prop := ∀ L T start, Leg oneOne T
  (fun q c => start ≤ q ∧ Sinking c ∧ Decimal c.p.ram ∧ c.p.ram 0x787 ≤ 0x18 ∧ L ≤ left c.p.ram + q ∧ c.p.ram 0x747 = 0 ∧ Small c.p.ram ∧ c.p.ram 0x756 = 0)
  fun q c => start + 91 ≤ q ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram ∧ L + 67 ≤ left c.p.ram + q ∧ Small c.p.ram ∧
    c.p.ram 0x756 = 0

/-- `RoomLeg` for small Mario, whose status `$756` stays 0. -/
def SmallLeg (d : Nat) : Prop := ∀ L T start : Nat, T + 4824 ≤ L → Leg oneOne T
  (fun q c => start ≤ q ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram ∧ L ≤ left c.p.ram + q ∧ Small c.p.ram ∧
    c.p.ram 0x756 = 0)
  fun q c => (start + d ≤ q ∧ (Siding c ∧ c.p.ram 0x756 = 0) ∧ c.p.ram 0x787 ≤ 0x18 ∧ L ≤ left c.p.ram + q) ∨ (start ≤ q ∧ Fallout c)

/-! ## The graph -/

/-- At charge `s` or later with 9787 + `e` on the timer and the charge together; or at charge `f` or later, when he went into the pipe at the very end. -/
def Early (s f e q : Nat) (r : Ram) : Prop := s ≤ q ∧ 9787 + e ≤ left r + q ∨ f ≤ q ∧ 9000 ≤ left r + q

inductive Spot
  | boot | hurt | page | page5 | half | dead | over | last | first | roomS | sideS | risenS | sink | room | fallout | side | risen | late

def spots (d b T : Nat) : Spot → Cls
  | .boot => fun q c => q = 0 ∧ Boot.Start c
  | .hurt => Hurt
  | .page => fun q c => 318 ≤ q ∧ PageStart 0 c
  | .page5 => nodes .page5
  | .half => nodes .half
  | .dead => nodes .dead
  | .over => nodes .over
  | .last => nodes .last
  | .first => First
  | .roomS => fun q c => 622 ≤ q ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram ∧ 9787 + 67 ≤ left c.p.ram + q ∧ Small c.p.ram ∧
      c.p.ram 0x756 = 0
  | .sideS => fun q c => 622 + d ≤ q ∧ (Siding c ∧ c.p.ram 0x756 = 0) ∧ c.p.ram 0x787 ≤ 0x18 ∧ 9787 + 67 ≤ left c.p.ram + q
  | .risenS => fun q c => 904 + d ≤ q ∧ 9787 + 325 ≤ left c.p.ram + q ∧ Risen c ∧ c.p.ram 0x756 = 0
  | .sink => fun q c => Early 586 (b + 586) 0 q c.p.ram ∧ Sinking c ∧ Timer c.p.ram
  | .room => fun q c => Early 677 (b + 677) 67 q c.p.ram ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram
  | .fallout => fun q c => 622 ≤ q ∧ Fallout c
  | .side => fun q c => Early (b + 91) (b + 754) 67 q c.p.ram ∧ Siding c ∧ c.p.ram 0x787 ≤ 0x18
  | .risen => fun q c => Early (b + 373) (b + 1036) 325 q c.p.ram ∧ Risen c
  | .late => fun q c => b + 586 ≤ q ∧ Entry near.Between c ∧ Aligned c ∧ Untouched c.p.ram ∧ c.p.ram 0x759 = 0 ∧ ¬ Down c.p.ram ∧
      T ≤ q + count c.p.ram + 140 ∧ 9600 ≤ left c.p.ram + q

variable {b d T : Nat}

/-- How play from a start of the level ends. -/
theorem play_ends {start N k q : Nat} {c : Plan.Core} (hs : 163 ≤ start) (hN : 585 ≤ start + N) (hq : start + k ≤ q) (p : Clocked 0 k c.p.ram)
    (hk : k ≤ 1261) (x : k = 1261 ∧ Stage Fast 1261 c ∧ ¬ Down c.p.ram ∨ Fell k c ∨ N < k ∧ Piped k c) : ∃ j, spots d b T j q c := by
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

/-- The start of a level, for the bounds of the pipe's areas. -/
theorem page_stage {c : Plan.Core} (h : PageStart 0 c) : Pipe.Stage Pace366 0 c := by
  have r := h.restart
  rw [Smb.Bound.Sweep.withOther_self h.half] at r
  obtain ⟨g, e8⟩ := Pipe.Restart.going r
  exact ⟨by rw [e8]; decide, .inl ⟨g, by have := g.load.2; omega⟩⟩

section
variable (P1 : Pipe.blank.Checks Pipe.blankKit) (P2 : Pipe.cap.Checks Pipe.capKit) (K1 : walk.Checks walkKit) (K2 : near.Checks nearKit)
include P1 P2 K1 K2

theorem hurt_spot : Leg oneOne T (spots d b T .hurt) fun q c => ∃ j, spots d b T j q c := by
  rintro q₀ c₀ ⟨k, hq, hk, p, dn, s, g⟩
  exact (play_from P1 P2 K1 K2 Pipe.never_run (by decide) 16 0 T 163 k hk).mono (E' := fun q c => ∃ j, spots d b T j q c) (fun _ _ h => h)
    (fun q c _ ⟨k, h1, h2, h3, h4⟩ => play_ends (by decide) (by decide) h1 h3 h2 h4) q₀ c₀ ⟨hq, s, dn, p, .inr (g.imp id fun g => ⟨255, by omega, g.2⟩)⟩

theorem page_spot : Leg oneOne T (spots d b T .page) fun q c => ∃ j, spots d b T j q c := by
  rintro q₀ c₀ ⟨hq, h⟩
  obtain ⟨s, dn, p⟩ := h.surface (.inl rfl)
  exact (play_from P1 P2 K1 K2 Pipe.runner366 (by decide) 0 0 T 318 0 (by decide)).mono (E' := fun q c => ∃ j, spots d b T j q c) (fun _ _ h => h)
    (fun q c _ ⟨k, h1, h2, h3, h4⟩ => play_ends (by decide) (by decide) h1 h3 h2 h4) q₀ c₀ ⟨hq, s, dn, p, .inr (.inl ⟨Nat.le_refl _, page_stage h⟩)⟩

omit P1 P2
/-- Play that starts at charge 732 or later, `n₀` frames further in. -/
theorem play_late {o : UInt8} {F n₀ N} (R : Runner 3155 N F) (hN : N ≤ 1302) (h0 : n₀ < N) (hl : 1424 ≤ 732 + (N - n₀)) :
    Leg oneOne T (fun q c => 732 ≤ q ∧ Stage F n₀ c ∧ ¬ Down c.p.ram ∧ Clocked o 0 c.p.ram) fun q c => ∃ j, spots d b T j q c := by
  refine (through K1 K2 o T 732 n₀ R hN h0).mono (fun _ _ h => h) ?_
  rintro q c _ ⟨k, hq, hk, p, x⟩
  have hc := p.count
  have hl := p.ticking.left
  rcases x with ⟨e, s, d⟩ | f | f
  · exact ⟨.last, by show 1424 ≤ q; omega, s.near.1, s.near.2, p.pole, p.up, d, by omega, by omega⟩
  · exact ⟨.dead, by show 163 ≤ q; omega, f.fallen p.up, .inr (by omega)⟩
  · exact ⟨.sink, .inl ⟨by omega, by omega⟩, f.sinking p (by omega), p.ticking.timer⟩

theorem page5_spot : Leg oneOne T (spots d b T .page5) fun q c => ∃ j, spots d b T j q c :=
  (play_late K1 K2 fast (by decide) (by decide) (by decide)).mono (fun _ _ h => ⟨h.1, h.2.surface (.inr rfl)⟩) fun _ _ _ h => h

theorem half_spot : Leg oneOne T (spots d b T .half) fun q c => ∃ j, spots d b T j q c := by
  intro q₀ c₀ h
  exact (play_late (o := c₀.p.ram 0x762) K1 K2 halfway (by decide) (by decide) (by decide)).mono (fun _ _ h => h) (fun _ _ _ h => h) q₀ c₀ ⟨h.1, h.2.surface⟩
end

/-! ## A death, the end of a game -/

theorem dead_spot : Leg oneOne T (spots d b T .dead) fun q c => ∃ j, spots d b T j q c := by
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

theorem over_spot : Leg oneOne T (spots d b T .over) fun q c => ∃ j, spots d b T j q c := by
  rintro q₀ c₀ ⟨hq, v, p, hv, hp, s⟩
  rcases hv with rfl | ⟨rfl, h⟩
  · exact (over_from (.inl rfl) hp T 163).mono (A' := fun q c => 163 ≤ q ∧ Finished 0 p c) (fun _ _ h => h)
      (fun q c _ h => ⟨.page, h.1, h.2.resolve_right fun x => absurd x.1 (by decide)⟩) q₀ c₀ ⟨hq, s⟩
  · refine (over_from (.inr rfl) hp T 577).mono (A' := fun q c => 577 ≤ q ∧ Finished 5 p c) (fun _ _ h => h) (fun q c _ ⟨h, x⟩ => ?_) q₀ c₀ ⟨h, s⟩
    rcases x with s | ⟨_, s⟩
    · exact ⟨.page, by show 318 ≤ q; omega, s⟩
    · exact ⟨.half, by show 732 ≤ q; omega, s⟩

theorem fallout_spot : Leg oneOne T (spots d b T .fallout) fun q c => ∃ j, spots d b T j q c :=
  (drop_leg T 622).mono (fun _ _ h => h) fun q c _ ⟨le, h⟩ => by
    rcases h with h | h | h
    · exact ⟨.page, by show 318 ≤ q; omega, h⟩
    · exact ⟨.page5, by show 732 ≤ q; omega, h⟩
    · exact ⟨.half, by show 732 ≤ q; omega, h⟩

/-! ## The bonus pipe's way -/

theorem first_spot (D : DownLeg) : Leg oneOne T (spots d b T .first) fun q c => ∃ j, spots d b T j q c := by
  rintro q₀ c₀ ⟨hq, s, z, m, w, k, hk, p⟩
  have t := p.ticking.timer
  have l := p.ticking.left
  exact (D 9787 T 531).mono (E' := fun q c => ∃ j, spots d b T j q c) (fun _ _ h => h) (fun q c _ h => ⟨.roomS, h⟩) q₀ c₀
    ⟨hq, s, t.digits, t.clock, by omega, z, m, w⟩

theorem roomS_spot (R : SmallLeg d) (hT : T ≤ 1910) : Leg oneOne T (spots d b T .roomS) fun q c => ∃ j, spots d b T j q c :=
  (R (9787 + 67) T 622 (by omega)).mono (fun _ _ h => h) fun q c _ h =>
    h.elim (fun ⟨h1, h2, h3, h4⟩ => ⟨.sideS, h1, h2, h3, h4⟩) fun h => ⟨.fallout, h⟩

theorem sideS_spot : Leg oneOne T (spots d b T .sideS) fun q c => ∃ j, spots d b T j q c := by
  rintro q₀ c₀ ⟨a, ⟨s, w⟩, k, l⟩
  have k' : (c₀.p.ram 0x787).toNat ≤ 24 := UInt8.le_iff_toNat_le.1 k
  refine (Room.rise_count_as s.sizes.1 (w := 0) (by decide) T q₀ (count c₀.p.ram)).mono
    (A' := fun q c => q₀ ≤ q ∧ Siding c ∧ Room.Sized (c₀.p.ram 0x754) 0 c ∧ count c.p.ram = count c₀.p.ram) (fun _ _ h => h)
    (fun q c _ ⟨h1, h2, h3, h4⟩ => ⟨.risenS, by omega, ?_, h2, h3.2⟩) q₀ c₀ ⟨Nat.le_refl _, s, ⟨rfl, w⟩, rfl⟩
  have e : left c.p.ram = 24 * count c.p.ram + 24 := by unfold Play.left; rw [h2.timer.2.2]; rfl
  rw [e]
  unfold Play.left at l
  omega

theorem risenS_spot (K1 : walk.Checks walkKit) (K2 : near.Checks nearKit) (hT : T ≤ 1910) (hb : b ≤ 549 + d)
    (total : ∀ q n, b + 586 ≤ q → 10088 ≤ q + 24 * n → T ≤ q + n + 140) :
    Leg oneOne T (spots d b T .risenS) fun q c => ∃ j, spots d b T j q c := by
  refine Leg.before ?_
  rintro q₀ c₀ ⟨lt, a, l₀, s, w⟩
  refine (approach K1 K2 (c₀.p.ram 0x762) T q₀ (9624 - left c₀.p.ram) (by omega)).mono (A' := fun q c => q₀ ≤ q ∧ Risen c ∧ c.p.ram 0x756 = 0 ∧
      c.p.ram 0x762 = c₀.p.ram 0x762 ∧ left c₀.p.ram ≤ left c.p.ram) (fun q c h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by have := h.2.2.2.2; omega⟩)
    (fun q c hq ⟨k, h1, h2, p, x⟩ => ?_) q₀ c₀ ⟨Nat.le_refl _, s, w, rfl, Nat.le_refl _⟩
  have l := p.ticking.left
  have cl : (c.p.ram 0x787).toNat ≤ 24 := UInt8.le_iff_toNat_le.1 p.ticking.timer.clock
  rcases x with ⟨e, s, dn⟩ | f | f
  · refine ⟨.late, by omega, s.near.1, s.near.2, p.pole, p.up, dn, total q _ (by omega) ?_, by omega⟩
    unfold Play.left at *; omega
  · exact ⟨.dead, by show 163 ≤ q; omega, f.fallen p.up, .inr (by omega)⟩
  · exact ⟨.sink, .inl ⟨by omega, by omega⟩, f.sinking p (by omega), p.ticking.timer⟩

theorem sink_spot : Leg oneOne T (spots d b T .sink) fun q c => ∃ j, spots d b T j q c := by
  rintro q₀ c₀ ⟨a, s, t⟩
  rcases a with ⟨a, l⟩ | ⟨a, l⟩
  · exact (Room.into_room_left 9787 T 586).mono (E' := fun q c => ∃ j, spots d b T j q c) (fun _ _ h => h)
      (fun q c _ ⟨h1, h2, h3, h4, h5⟩ => ⟨.room, .inl ⟨h1, h5⟩, h2, h3, h4⟩) q₀ c₀ ⟨a, s, t.digits, t.clock, l⟩
  · exact (Room.into_room_left 9000 T (b + 586)).mono (E' := fun q c => ∃ j, spots d b T j q c) (fun _ _ h => h)
      (fun q c _ ⟨h1, h2, h3, h4, h5⟩ => ⟨.room, .inr ⟨by omega, by omega⟩, h2, h3, h4⟩) q₀ c₀ ⟨a, s, t.digits, t.clock, l⟩

theorem room_spot (R : RoomLeg 77) (hb : b ≤ 663) (hT : T ≤ 1910) : Leg oneOne T (spots d b T .room) fun q c => ∃ j, spots d b T j q c := by
  rintro q₀ c₀ ⟨a, s, k, t⟩
  rcases a with ⟨a, l⟩ | ⟨a, l⟩
  · exact (R (9787 + 67) T 677 (by omega)).mono (E' := fun q c => ∃ j, spots d b T j q c) (fun _ _ h => h)
      (fun q c _ h => h.elim (fun ⟨h1, h2, h3, h4⟩ => ⟨.side, .inl ⟨by omega, h4⟩, h2, h3⟩) fun ⟨h1, h2⟩ => ⟨.fallout, by show 622 ≤ q; omega, h2⟩) q₀ c₀ ⟨a, s, k, t, l⟩
  · refine (R 9000 T (max 622 (b + 677)) (by omega)).mono (E' := fun q c => ∃ j, spots d b T j q c) (fun _ _ h => h)
      (fun q c _ h => h.elim (fun ⟨h1, h2, h3, h4⟩ => ⟨.side, .inr ⟨by omega, h4⟩, h2, h3⟩) fun ⟨h1, h2⟩ => ⟨.fallout, by show 622 ≤ q; omega, h2⟩) q₀ c₀ ⟨by omega, s, k, t, l⟩

theorem side_spot : Leg oneOne T (spots d b T .side) fun q c => ∃ j, spots d b T j q c := by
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
    Leg oneOne T (spots d b T .risen) fun q c => ∃ j, spots d b T j q c := by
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

theorem late_spot (hT : T ≤ 1910) (low : 531 ≤ b) (high : b ≤ 663) (hl : 1310 ≤ T) : Leg oneOne T (spots d b T .late) fun q c => ∃ j, spots d b T j q c := by
  have e : T + (1910 - T) = 1910 := by omega
  have h := last_leg
  rw [← e] at h
  refine ((h.ahead (1910 - T)).since (start := b + 586)).mono (fun q c ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, by omega, by omega⟩)
    fun q c hq ⟨h1, h2⟩ => ?_
  rcases h2 with p | ⟨s, u, l⟩
  · exact ⟨.dead, by show 163 ≤ q; omega, ⟨p.entry, p.aligned, p.engine, p.up⟩, .inr (by omega)⟩
  · exact ⟨.sink, .inr ⟨by omega, by omega⟩, s, u.timer⟩

theorem last_spot (hT : T ≤ 1910) (high : b ≤ 663) : Leg oneOne T (spots d b T .last) fun q c => ∃ j, spots d b T j q c := by
  refine ((from_late.since (start := 1424)).mono (fun _ _ h => h) fun q c _ ⟨h1, h2⟩ => ?_).deadline hT
  rcases h2 with f | ⟨s, u, l⟩
  · exact ⟨.dead, by show 163 ≤ q; omega, f, .inr (by omega)⟩
  · exact ⟨.sink, .inr ⟨by omega, by omega⟩, s, u.timer⟩

/-! ## The bound -/

/-- **Every way through 1-1.** -/
theorem sized (B : FirstLeg) (D : DownLeg) (Rs : SmallLeg d) (R : RoomLeg 77) (hb : b ≤ 549 + d) (hb' : b ≤ 663) (low : 531 ≤ b) (hT : T ≤ 1910)
    (hl : 1310 ≤ T) (total : ∀ q n, b + 586 ≤ q → 10088 ≤ q + 24 * n → T ≤ q + n + 140) (late : T ≤ b + 1249) : oneOne.Bound (32 + T + 1) := by
  have P1 := Pipe.blank_checks
  have P2 := Pipe.cap_checks
  refine bound_of_graph oneOne T (spots d b T) (fun c h => ⟨.boot, rfl, h⟩) fun i => ?_
  match i with
  | .boot =>
    exact (B T).mono (fun _ _ h => h) fun q c _ h => by
      rcases h with h | h | ⟨k, h1, h2, h3, h4⟩
      · exact ⟨.first, h⟩
      · exact ⟨.hurt, h⟩
      · exact play_ends (N := 1261) (by decide) (by decide) h1 h3 h2 (h4.imp id .inl)
  | .hurt => exact hurt_spot P1 P2 walk_checks near_checks
  | .page => exact page_spot P1 P2 walk_checks near_checks
  | .page5 => exact page5_spot walk_checks near_checks
  | .half => exact half_spot walk_checks near_checks
  | .dead => exact dead_spot
  | .over => exact over_spot
  | .last => exact last_spot hT (by omega)
  | .first => exact first_spot D
  | .roomS => exact roomS_spot Rs hT
  | .sideS => exact sideS_spot
  | .risenS => exact risenS_spot walk_checks near_checks hT hb total
  | .sink => exact sink_spot
  | .room => exact room_spot R hb' hT
  | .fallout => exact fallout_spot
  | .side => exact side_spot
  | .risen => exact risen_spot walk_checks near_checks hT low total late
  | .late => exact late_spot hT low (by omega) hl

/-- With 111 frames for small Mario in the room: 1788 frames. -/
theorem sized_1788 (B : FirstLeg) (D : DownLeg) (Rs : SmallLeg 111) (R : RoomLeg 77) : Plan.CpuCleanBound 1788 :=
  (bound_oneOne 1788).1 (sized (b := 660) (T := 1755) B D Rs R (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q n h1 h2 => by omega) (by decide))

/-- With the 77 frames that are proved for any Mario: 1754 frames. -/
theorem sized_1754 (B : FirstLeg) (D : DownLeg) (Rs : SmallLeg 77) (R : RoomLeg 77) : Plan.CpuCleanBound 1754 :=
  (bound_oneOne 1754).1 (sized (b := 626) (T := 1721) B D Rs R (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q n h1 h2 => by omega) (by decide))

#print axioms sized_1788
end Smb.Level.Surface
