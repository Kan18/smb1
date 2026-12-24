import Smb.Level.Surface.ApproachWide
import Smb.Level.Surface.UnitOpen
import Smb.Level.Surface.WidePlunge

/-!
# The graph for 1943, with everyone but small Mario

The ways of `UnitGraph.others` up to charge 1910, with `X` carried along from the exit pipe (`CarriedOn X`). Behind a load the game timer starts a new unit, so the
bounds are on the charge and the count together there. `q`: the least charge; `q + count`: its least value, reached at the least charge. `grown` and
`late` bound `left + 24 * q` instead, which grows by 23 or more a frame while the timer runs.

| node | q | count | q + count | who |
|---|---:|---:|---:|---|
| `sink` | 586 | 383 | 969 | into the bonus pipe, grown or later |
| `room` | 677 | 382 | 1059 | the first control in the room |
| `side` | 773 | 378 | 1151 | the side pipe, 96 frames later (`room_leg_96`) |
| `risen` | 1055 | 377 | 1432 | control on the exit pipe |
| `grown` | 1015 | 379 | 1394 | interrupted from normal control, 271 frames or less from `late` |
| `late`, hurt on the way | 1278 | 368 | 1646 | |
| `late`, nothing happened | 1286 | 368 | 1654 | |
| `late`, grown | 1286 | 367 | 1653 | |

`late` (`LateWide`) keeps only what all three have: charge 1278 and `39504 ≤ left + 24 * q`, so `q + count` is 1645 or more there and in every later frame. The end is 125 + 140 frames
behind the frame of the grab, and the digits stand still from there: 1645 + 265 = 1910. So any grab from `late` on is late enough, wherever he is and whatever has happened to him.

`bound_1943_of_legs` is the bound from two legs, small Mario's and `LateWide`; `short_stretch` and `wide_stretch` make them from the grab and the walk, `any_1943` from
invariants.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level Smb.Level.Surface Smb.Level.Surface.Unit
open Smb.Bound.Sweep (Aligned carried boot_seed PageStart HalfRestart)
open Smb.Level.Room (Sinking RoomStart Siding Risen Small)

/-! ## The nodes -/

/-- At charge `a` or later, `m` with the count, `l` with the timer (it stands still in the pipes, so `l` grows there); or at charge `f` or later, when he went into the pipe at the very end. -/
def Due (l a m f q : Nat) (r : Ram) : Prop := a ≤ q ∧ m ≤ q + count r ∧ l ≤ left r + q ∨ f ≤ q ∧ 9000 ≤ left r + q

/-- **Where he can be at the node `late`**, by his task `$0E`; 844160 is `10240 + 640 * 1303`.

* 8: left of pixel 3155. `$A`: at pixel 3155 or left of it.
* 9 or `$C`: what he is short of pixel 3297.5 is at least 640/256 pixels for each frame that `$747` has counted. So `$747` is 198 or more if he is at pixel 3155 or beyond (`Hither.beyond`).
* `$B`, dying: nothing is said of his place. -/
def Hither (r : Ram) : Prop :=
  r 0x0E = 8 ∧ pace r < 3155 * 256 ∨ r 0x0E = 0xA ∧ pace r ≤ 3155 * 256 ∨
  (r 0x0E = 9 ∨ r 0x0E = 0xC) ∧ pace r + 640 * (255 - (r 0x747).toNat) ≤ 844160 ∨ r 0x0E = 0xB ∧ r 0x756 = 0

/-- **Anyone but small Mario, 223 frames or more behind the exit pipe**: nothing is said of his size. -/
structure LateWide (X : Cls) (q : Nat) (c : Plan.Core) : Prop where
  entry : Entry near.Between c
  aligned : Aligned c
  clock : 10000 ≤ left c.p.ram + q
  untouched : Untouched c.p.ram
  up : c.p.ram 0x759 = 0
  still : ¬ Down c.p.ram
  along : X q c
  timer : c.p.ram 0x0E = 8 → c.p.ram 0x747 = 0
  late : 1278 ≤ q
  /-- 24 * 1645 + 24. -/
  units : 39504 ≤ left c.p.ram + 24 * q
  place : Hither c.p.ram

/-- Interrupted, `i` frames from rest, with the 58 of the interruption still to come. -/
structure GrownAt (X : Cls) (i q : Nat) (c : Plan.Core) : Prop where
  stage : Stage Never (1031 + i) c
  still : ¬ Down c.p.ram
  along : X q c
  sum : 1015 + i ≤ q ∧ 33457 + 23 * i ≤ left c.p.ram + 24 * q ∧ 10000 ≤ left c.p.ram + q ∨ 1712 + i ≤ q ∧ 9000 ≤ left c.p.ram + q
  clock : ∃ o, Clocked o (9624 - left c.p.ram) c.p.ram

def wides (X : Cls) : Unit.Spot → Cls
  | .hurt => Hurt
  | .page => fun q c => 318 ≤ q ∧ PageStart 0 c
  | .page5 => nodes .page5
  | .half => nodes .half
  | .dead => nodes .dead
  | .over => nodes .over
  | .last => nodes .last
  | .grown => fun q c => ∃ i ≤ 231, GrownAt X i q c
  | .sink => fun q c => Due 9700 586 969 1254 q c.p.ram ∧ Sinking c ∧ Timer c.p.ram
  | .room => fun q c => Due 9767 677 1059 1345 q c.p.ram ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram ∧ c.p.ram 0x787 = 0x18
  | .fallout => fun q c => 622 ≤ q ∧ Fallout c
  | .side => fun q c => Due 9767 773 1151 1441 q c.p.ram ∧ Siding c ∧ c.p.ram 0x787 ≤ 0x18
  | .risen => fun q c => Due 10000 1055 1432 1723 q c.p.ram ∧ Risen c
  | .late => LateWide X

/-- Any of them. -/
def Rest (X : Cls) : Cls := fun q c => ∃ j, wides X j q c

/-- Small Mario at pixel 3155, as in `placed_way`. -/
def ShortWith (X : Cls) : Cls := fun q c => Short1 q c ∧ Placed X q c

variable {X : Cls} {T : Nat}

theorem clock24 {r : Ram} (h : r 0x787 ≤ 0x18) : (r 0x787).toNat ≤ 24 := UInt8.le_iff_toNat_le.1 h
theorem left_full {r : Ram} (h : r 0x787 = 0x18) : left r = 24 * count r + 24 := by unfold Play.left; rw [h]; rfl

/-- An interrupted Mario, 1303 frames from the start or less. -/
theorem _root_.Smb.Level.Play.Before.hither {n : Nat} {r : Ram} (h : Before Never n r) (d : ¬ Down r) (hn : n ≤ 1303) : Hither r := by
  have lt := (r 0x747).toNat_lt
  rcases h with h | h | ⟨_, (⟨e, _, p, _⟩ | ⟨e, _, p, _⟩ | ⟨e, u, p, _⟩) | ⟨e, b⟩ | ⟨_, o⟩⟩
  · exact absurd h d
  · exact .inr (.inr (.inr h))
  · unfold Pot at p; exact .inr (.inr (.inl ⟨.inl e, by omega⟩))
  · unfold Pot at p; exact .inr (.inr (.inl ⟨.inr e, by omega⟩))
  · have := hurt_least u (by omega)
    unfold Pot at p; exact .inr (.inl ⟨e, by omega⟩)
  · have p := b.pot
    unfold Pot at p; exact .inl ⟨e, by omega⟩
  · exact (o.run _ (.inl rfl)).elim

theorem _root_.Smb.Level.Surface.Stage.hither {n : Nat} {c : Plan.Core} (h : Stage Never n c) (d : ¬ Down c.p.ram) (hn : n ≤ 1303) : Hither c.p.ram := by
  rcases h with ⟨g, _, _⟩ | g
  · exact g.phase.hither d hn
  · exact g.phase.hither d hn

/-- Hurt in frame 1304. -/
theorem _root_.Smb.Level.Surface.Stage.struck_place {c : Plan.Core} (h : Stage Never 1304 c) (e : c.p.ram 0x0E = 0xA) : Hither c.p.ram := by
  have b : Before Never 1304 c.p.ram := by
    rcases h with ⟨g, _, _⟩ | g
    · exact g.phase
    · exact g.phase
  have lt := (c.p.ram 0x747).toNat_lt
  rcases b with (b | b) | b | ⟨_, (b | b | ⟨_, u, p, _⟩) | b | b⟩
  · rw [e] at b; cases b
  · rw [e] at b; cases b
  · rw [e] at b; cases b.1
  · rw [e] at b; cases b.1
  · rw [e] at b; cases b.1
  · have := hurt_least u (by omega)
    unfold Pot at p; exact .inr (.inl ⟨e, by omega⟩)
  · rw [e] at b; cases b.1
  · rw [e] at b; cases b.1

/-- **Right of the pole he is stopped**: dying, or he grows or takes a flower and `$747` is 198 or more. -/
theorem Hither.beyond {r : Ram} (h : Hither r) (p : 3155 * 256 < pace r) : (r 0x0E = 9 ∨ r 0x0E = 0xC) ∧ 198 ≤ (r 0x747).toNat ∨ r 0x0E = 0xB ∧ r 0x756 = 0 := by
  have lt := (r 0x747).toNat_lt
  rcases h with h | h | ⟨e, h⟩ | h
  · omega
  · omega
  · exact .inl ⟨e, by omega⟩
  · exact .inr h

theorem LateWide.sum {q : Nat} {c : Plan.Core} (h : LateWide X q c) : 1645 ≤ q + count c.p.ram := by
  have := clock24 h.untouched.timer.clock
  have := h.units
  unfold Play.left at this; omega

/-- The bound on the clock need not say more than the clock does. -/
theorem _root_.Smb.Level.Surface.Clocked.now {o : UInt8} {k : Nat} {r : Ram} (h : Clocked o k r) : Clocked o (9624 - left r) r :=
  ⟨⟨h.ticking.timer, h.ticking.star, by omega⟩, h.up, h.other, h.pole⟩

theorem sink_node {q : Nat} {c : Plan.Core} (s : Sinking c) (t : Timer c.p.ram) (hq : 586 ≤ q) (l : 9787 ≤ left c.p.ram + q) : Rest X q c := by
  have := clock24 t.clock
  refine ⟨.sink, .inl ⟨hq, ?_, by omega⟩, s, t⟩
  unfold Play.left at l; omega

/-- How play from a start of the level ends. -/
theorem play_ends {start N k q : Nat} {c : Plan.Core} (hs : 163 ≤ start) (hN : 585 ≤ start + N) (hq : start + k ≤ q) (p : Clocked 0 k c.p.ram)
    (hk : k ≤ 1261) (x : k = 1261 ∧ Stage Fast 1261 c ∧ ¬ Down c.p.ram ∨ Fell k c ∨ N < k ∧ Piped k c) : ∃ j, wides X j q c := by
  have hc := p.count
  have hl := p.ticking.left
  rcases x with ⟨e, s, d⟩ | f | ⟨l, f⟩
  · exact ⟨.last, by show 1424 ≤ q; omega, s.near.1, s.near.2, p.pole, p.up, d, by omega, by omega⟩
  · refine ⟨.dead, by show 163 ≤ q; omega, f.fallen p.up, ?_⟩
    have := f.screen
    by_cases e : 577 ≤ q
    · exact .inr e
    · exact .inl ⟨p.other, screen_page (by omega)⟩
  · exact sink_node (f.sinking p (by omega)) p.ticking.timer (by omega) (by omega)

section
variable (P1 : Pipe.blank.Checks Pipe.blankKit) (P2 : Pipe.cap.Checks Pipe.capKit) (K1 : walk.Checks walkKit) (K2 : near.Checks nearKit)
include P1 P2 K1 K2

theorem hurt_spot : Leg oneOne T (wides X .hurt) fun q c => ∃ j, wides X j q c := by
  rintro q₀ c₀ ⟨k, hq, hk, p, dn, s, g⟩
  exact (play_from P1 P2 K1 K2 Pipe.never_run (by decide) 16 0 T 163 k hk).mono (E' := fun q c => ∃ j, wides X j q c) (fun _ _ h => h)
    (fun q c _ ⟨k, h1, h2, h3, h4⟩ => play_ends (by decide) (by decide) h1 h3 h2 h4) q₀ c₀ ⟨hq, s, dn, p, .inr (g.imp id fun g => ⟨255, by omega, g.2⟩)⟩

theorem page_spot : Leg oneOne T (wides X .page) fun q c => ∃ j, wides X j q c := by
  rintro q₀ c₀ ⟨hq, h⟩
  obtain ⟨s, dn, p⟩ := h.surface (.inl rfl)
  exact (play_from P1 P2 K1 K2 Pipe.runner366 (by decide) 0 0 T 318 0 (by decide)).mono (E' := fun q c => ∃ j, wides X j q c) (fun _ _ h => h)
    (fun q c _ ⟨k, h1, h2, h3, h4⟩ => play_ends (by decide) (by decide) h1 h3 h2 h4) q₀ c₀ ⟨hq, s, dn, p, .inr (.inl ⟨Nat.le_refl _, Lattice.page_stage h⟩)⟩

omit P1 P2
/-- Play that starts at charge 732 or later, `n₀` frames further in. -/
theorem play_late {o : UInt8} {F n₀ N} (R : Runner 3155 N F) (hN : N ≤ 1302) (h0 : n₀ < N) (hl : 1424 ≤ 732 + (N - n₀)) :
    Leg oneOne T (fun q c => 732 ≤ q ∧ Stage F n₀ c ∧ ¬ Down c.p.ram ∧ Clocked o 0 c.p.ram) fun q c => ∃ j, wides X j q c := by
  refine (through K1 K2 o T 732 n₀ R hN h0).mono (fun _ _ h => h) ?_
  rintro q c _ ⟨k, hq, hk, p, x⟩
  have hc := p.count
  have hl := p.ticking.left
  rcases x with ⟨e, s, d⟩ | f | f
  · exact ⟨.last, by show 1424 ≤ q; omega, s.near.1, s.near.2, p.pole, p.up, d, by omega, by omega⟩
  · exact ⟨.dead, by show 163 ≤ q; omega, f.fallen p.up, .inr (by omega)⟩
  · exact sink_node (f.sinking p (by omega)) p.ticking.timer (by omega) (by omega)

theorem page5_spot : Leg oneOne T (wides X .page5) fun q c => ∃ j, wides X j q c :=
  (play_late K1 K2 fast (by decide) (by decide) (by decide)).mono (fun _ _ h => ⟨h.1, h.2.surface (.inr rfl)⟩) fun _ _ _ h => h

theorem half_spot : Leg oneOne T (wides X .half) fun q c => ∃ j, wides X j q c := by
  intro q₀ c₀ h
  exact (play_late (o := c₀.p.ram 0x762) K1 K2 halfway (by decide) (by decide) (by decide)).mono (fun _ _ h => h) (fun _ _ _ h => h) q₀ c₀ ⟨h.1, h.2.surface⟩
end

/-! ## A death, the end of a game -/

theorem dead_spot : Leg oneOne T (wides X .dead) fun q c => ∃ j, wides X j q c := by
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

theorem over_spot : Leg oneOne T (wides X .over) fun q c => ∃ j, wides X j q c := by
  rintro q₀ c₀ ⟨hq, v, p, hv, hp, s⟩
  rcases hv with rfl | ⟨rfl, h⟩
  · exact (over_from (.inl rfl) hp T 163).mono (A' := fun q c => 163 ≤ q ∧ Finished 0 p c) (fun _ _ h => h)
      (fun q c _ h => ⟨.page, h.1, h.2.resolve_right fun x => absurd x.1 (by decide)⟩) q₀ c₀ ⟨hq, s⟩
  · refine (over_from (.inr rfl) hp T 577).mono (A' := fun q c => 577 ≤ q ∧ Finished 5 p c) (fun _ _ h => h) (fun q c _ ⟨h, x⟩ => ?_) q₀ c₀ ⟨h, s⟩
    rcases x with s | ⟨_, s⟩
    · exact ⟨.page, by show 318 ≤ q; omega, s⟩
    · exact ⟨.half, by show 732 ≤ q; omega, s⟩

theorem fallout_spot : Leg oneOne T (wides X .fallout) fun q c => ∃ j, wides X j q c :=
  (drop_leg T 622).mono (fun _ _ h => h) fun q c _ ⟨le, h⟩ => by
    rcases h with h | h | h
    · exact ⟨.page, by show 318 ≤ q; omega, h⟩
    · exact ⟨.page5, by show 732 ≤ q; omega, h⟩
    · exact ⟨.half, by show 732 ≤ q; omega, h⟩

/-! ## The other ways through the bonus pipe -/

theorem grown_spot (A : CarriedOn X) (hT : T ≤ 1910) : Leg oneOne T (wides X .grown) (Rest X) := by
  refine Leg.before ?_
  rintro q₀ c₀ ⟨lt, i, h1, s, dn, y, a, o, p⟩
  have lo : 1015 + i ≤ q₀ ∧ 9000 ≤ left c₀.p.ram + q₀ := by rcases a with a | a <;> omega
  refine (onward_never walk_checks near_checks A o T q₀ (1031 + i) (9624 - left c₀.p.ram) (by omega) (by omega)).deadline (Nat.le_refl _) |>.mono (fun _ _ h => h)
    (fun q c hq ⟨k, h5, h6, p, x⟩ => ?_) q₀ c₀ ⟨Nat.le_refl _, s, dn, p, y⟩
  have l := p.ticking.left
  rcases x with ⟨e, s, dn, y⟩ | f | f
  · obtain ⟨a1, a2, a3⟩ := a.resolve_right (by omega)
    exact ⟨.late, s.near.1, s.near.2, by omega, p.pole, p.up, dn, y, s.timer, by omega, by omega, s.hither dn (by decide)⟩
  · exact ⟨.dead, by show 163 ≤ q; omega, f.fallen p.up, .inr (by omega)⟩
  · have k24 := clock24 p.ticking.timer.clock
    refine ⟨.sink, ?_, f.sinking p (by omega), p.ticking.timer⟩
    rcases a with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩
    · refine .inl ⟨by omega, ?_, by omega⟩
      simp only [Play.left] at l a2; omega
    · exact .inr ⟨by omega, by omega⟩

theorem sink_spot : Leg oneOne T (wides X .sink) (Rest X) := by
  rintro q₀ c₀ ⟨a, s, t⟩
  refine (Room.into_room_with c₀.p.ram t.digits T q₀).mono (A' := fun q c => q₀ ≤ q ∧ Sinking c ∧ Room.Untold c₀.p.ram c) (fun _ _ h => h)
    (fun q c _ ⟨h1, h2, h3⟩ => ⟨.room, ?_, h2, h3.cells, h3.digits, h3.clock⟩) q₀ c₀ ⟨Nat.le_refl _, s, fun _ _ => rfl⟩
  have k := clock24 t.clock
  have one := h3.one
  have e := left_full h3.clock
  simp only [Due, Play.left] at a
  rcases a with ⟨a1, a2, a3⟩ | ⟨a1, a3⟩
  · exact .inl ⟨by omega, by omega, by omega⟩
  · exact .inr ⟨by omega, by omega⟩

theorem room_to_side (hT : T ≤ 1910) : Leg oneOne T (wides X .room) fun q c => wides X .side q c ∨ wides X .fallout q c := by
  rintro q₀ c₀ ⟨a, s, k, t, w⟩
  have e := left_full w
  have lo : 9000 ≤ left c₀.p.ram + q₀ := by rcases a with a | a <;> omega
  have hi : 622 ≤ q₀ := by rcases a with a | a <;> omega
  refine (room_leg_96 (left c₀.p.ram + q₀) T q₀ (by omega)).mono (fun _ _ h => h) (fun q c _ h => ?_) q₀ c₀ ⟨Nat.le_refl _, s, k, t, Nat.le_refl _⟩
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · refine .inl ⟨?_, h2, h3⟩
    have k := clock24 h3
    rcases a with ⟨a1, a2, a3⟩ | ⟨a1, a3⟩
    · refine .inl ⟨by omega, ?_, by omega⟩
      rw [e] at h4
      unfold Play.left at h4; omega
    · exact .inr ⟨by omega, by omega⟩
  · exact .inr ⟨by omega, h2⟩

theorem room_spot (hT : T ≤ 1910) : Leg oneOne T (wides X .room) (Rest X) :=
  (room_to_side hT).mono (fun _ _ h => h) fun _ _ _ h => h.elim (⟨_, ·⟩) (⟨_, ·⟩)

theorem side_to_risen : Leg oneOne T (wides X .side) (wides X .risen) := by
  rintro q₀ c₀ ⟨a, s, k⟩
  have k' := clock24 k
  refine (Room.rise_count T q₀ (count c₀.p.ram)).mono (A' := fun q c => q₀ ≤ q ∧ Siding c ∧ count c.p.ram = count c₀.p.ram) (fun _ _ h => h)
    (fun q c _ ⟨h1, h2, h3⟩ => ⟨?_, h2⟩) q₀ c₀ ⟨Nat.le_refl _, s, rfl⟩
  have e := left_full h2.timer.2.2
  simp only [Due, Play.left] at a
  rcases a with ⟨a1, a2, a3⟩ | ⟨a1, a3⟩
  · exact .inl ⟨by omega, by omega, by omega⟩
  · exact .inr ⟨by omega, by omega⟩

theorem side_spot : Leg oneOne T (wides X .side) (Rest X) := side_to_risen.mono (fun _ _ h => h) fun _ _ _ h => ⟨_, h⟩

/-- Where the way from the exit pipe ends. -/
def Late96 (X : Cls) : Cls := fun q c => LateWide X q c ∨ wides X .grown q c ∨ wides X .dead q c ∨ wides X .sink q c

theorem risen_to_late (A : CarriedOn X) (hT : T ≤ 1910) : Leg oneOne T (wides X .risen) (Late96 X) := by
  refine Leg.before ?_
  rintro q₀ c₀ ⟨lt, a, s⟩
  have e := left_full s.timer.2.2
  have a' : 1055 ≤ q₀ ∧ 9000 ≤ left c₀.p.ram + q₀ := by rcases a with a | a <;> omega
  refine ((approach_ways walk_checks near_checks A lasting_nothing (c₀.p.ram 0x762) T q₀ (9624 - left c₀.p.ram) (by omega) (by omega)).deadline (Nat.le_refl _)).mono
    (A' := fun q c => q₀ ≤ q ∧ Risen c ∧ c.p.ram 0x762 = c₀.p.ram 0x762 ∧ left c₀.p.ram ≤ left c.p.ram) (fun q c h => ⟨h.1, h.2.1, h.2.2.1, by have := h.2.2.2; omega⟩)
    (fun q c hq ⟨k, h1, h2, p, x⟩ => ?_) q₀ c₀ ⟨Nat.le_refl _, s, rfl, Nat.le_refl _⟩
  have l := p.ticking.left
  rcases x with ⟨dn, y, ⟨rfl, r⟩ | m | s⟩ | f | f
  · obtain ⟨a1, a2, a3⟩ := a.resolve_right (by omega)
    exact .inl ⟨r.near.1, r.near.2, by omega, p.pole, p.up, dn, y, fun _ => r.holds.timer, by omega, by omega, .inl ⟨r.holds.engine, setting_out.short (Nat.le_refl _) (r.holds.run _ (.inl rfl))⟩⟩
  · have late := m.late
    obtain ⟨a1, a2, a3⟩ := a.resolve_right (by omega)
    rcases m.stage with s | ⟨rfl, s, eA, _⟩
    · exact .inl ⟨s.near.1, s.near.2, by omega, p.pole, p.up, dn, y, s.timer, by omega, by omega, s.hither dn (Nat.le_refl _)⟩
    · exact .inl ⟨s.near.1, s.near.2, by omega, p.pole, p.up, dn, y, s.timer, by omega, by omega, s.struck_place eA⟩
  · refine .inr (.inl ⟨k, h2, s, dn, y, ?_, _, p.now⟩)
    rcases a with a | a
    · exact .inl ⟨by omega, by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
  · exact .inr (.inr (.inl ⟨by show 163 ≤ q; omega, f.fallen p.up, .inr (by omega)⟩))
  · have k24 := clock24 p.ticking.timer.clock
    refine .inr (.inr (.inr ⟨?_, f.sinking p (by omega), p.ticking.timer⟩))
    rcases a with a | a
    · refine .inl ⟨by omega, ?_, by omega⟩
      simp only [Play.left] at l; omega
    · exact .inr ⟨by omega, by omega⟩

theorem risen_spot (A : CarriedOn X) (hT : T ≤ 1910) : Leg oneOne T (wides X .risen) (Rest X) :=
  (risen_to_late A hT).mono (fun _ _ h => h) fun _ _ _ h => by
    rcases h with h | h | h | h
    · exact ⟨.late, h⟩
    · exact ⟨.grown, h⟩
    · exact ⟨.dead, h⟩
    · exact ⟨.sink, h⟩

/-- **From the first control in the room**, for everyone but small Mario who was never hurt. -/
theorem room_to_late (A : CarriedOn X) (hT : T ≤ 1910) : Leg oneOne T (wides X .room) fun q c => Late96 X q c ∨ wides X .fallout q c :=
  Unit.onward (Unit.onward (room_to_side hT) (side_to_risen.mono (fun _ _ h => h) fun _ _ _ h => .inl h))
    ((risen_to_late A hT).mono (fun _ _ h => h) fun _ _ _ h => .inl h)

theorem last_spot (hT : T ≤ 1910) : Leg oneOne T (wides X .last) (Rest X) := by
  refine ((from_late.since (start := 1424)).mono (fun _ _ h => h) fun q c _ ⟨h1, h2⟩ => ?_).deadline hT
  rcases h2 with f | ⟨s, u, l⟩
  · exact ⟨.dead, by show 163 ≤ q; omega, f, .inr (by omega)⟩
  · exact ⟨.sink, .inr ⟨by omega, by omega⟩, s, u.timer⟩

/-! ## Small Mario's way, as in `UnitLeg` -/

theorem to_pipe1' : Leg oneOne T (fun q c => q = 0 ∧ Boot.Start c) fun q c => Pipe1 q c ∨ Rest X q c :=
  (to_pipe_tied T).mono (fun q c h => by obtain ⟨rfl, h⟩ := h; exact boot_seed h) fun q c _ h => by
  rcases h with ⟨h1, h2, h3, h4, h5, k, h6, h7⟩ | ⟨_, k, h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩
  · exact .inl ⟨⟨h1, h2, h3, ⟨h5.1, h5.2.2⟩, h5.2.1, k, h6, h7⟩, h4.geared (by decide)⟩
  all_goals right
  · have hl := h3.ticking.left
    have hc := h3.count
    by_cases f : Fell k c
    · refine ⟨.dead, by show 163 ≤ q; omega, f.fallen h3.up, ?_⟩
      have := f.screen
      by_cases e : 577 ≤ q
      · exact .inr e
      · exact .inl ⟨h3.other, screen_page (by omega)⟩
    have s := h4.resolve_right f
    by_cases e : k = 1261
    · subst e
      exact ⟨.last, by show 1424 ≤ q; omega, s.2.near.1, s.2.near.2, h3.pole, h3.up, s.1, by omega, by omega⟩
    refine ⟨.hurt, k, h1, by omega, h3, s.1, s.2, ?_⟩
    by_cases l : k ≤ 367
    · have := (h5 l).resolve_right fun g => s.1 (.inl g.engine)
      exact .inl ⟨by omega, this.2⟩
    · exact .inr ⟨by omega, h6.resolve_left f⟩
  · have hl := h4.ticking.left
    have hc := h4.count
    exact ⟨.last, h1, h2.near.1, h2.near.2, h4.pole, h4.up, h3, by omega, by omega⟩

/-- Down the pipe: one unit is gone, and `$787` starts again. -/
theorem to_room1' : Leg oneOne T Pipe1 fun q c => Room1 q c ∨ Rest X q c := by
  rintro q₀ c₀ ⟨⟨hq, s, z, m, w, k, hk, p⟩, n, n1, n2, n3, n4⟩
  have t := p.ticking.timer
  have l := p.ticking.left
  have small := UInt8.le_iff_toNat_le.1 t.clock
  simp only [show (0x18 : UInt8).toNat = 24 from rfl] at small
  refine (Room.into_room_turn_with c₀.p.ram t.digits 0 True n 17 T q₀).mono
    (A' := fun q c => q₀ ≤ q ∧ Sinking c ∧ Room.Untold c₀.p.ram c ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x753 = 0 ∧ (True → Phased n 17 q c.p.ram)) (fun _ _ h => h)
    (fun q c _ ⟨h1, h2, h3, h4, h5⟩ => .inl ?_) q₀ c₀ ⟨Nat.le_refl _, s, fun _ _ => rfl, z, m.player, fun _ => ⟨n, Nat.le_refl _, n2, n3⟩⟩
  obtain ⟨n', m1, m2, m3⟩ := h5 trivial
  have one := h3.one
  have e : left c.p.ram = 24 * count c.p.ram + 24 := by unfold Play.left; rw [h3.clock]; rfl
  unfold Play.left at l n4
  exact ⟨by omega, h2, h3.cells, h3.digits, by omega, ⟨h3.size.1.trans m.size, h4⟩, h3.size.2.trans w, n', by omega, by omega, m3, by omega⟩

theorem to_side1' (hT : T ≤ 1910) : Leg oneOne T Room1 fun q c => Side1 q c ∨ Rest X q c := by
  rintro q₀ c₀ ⟨h1, h2, h3, h4, h5, h6, h7, n, n1, n2, n3, n4⟩
  refine (Room.room_leg_tied (9787 + 67) n 18 (left c₀.p.ram + n) T q₀ (by omega)).mono (fun _ _ h => h) (fun q c _ ⟨a1, a2, a⟩ => ?_)
    q₀ c₀ ⟨Nat.le_refl _, h2, h3, h4, h5, h6, h7, n, Nat.le_refl _, n2, n3, Nat.le_refl _⟩
  rcases a with ⟨b1, b2, b3, b4, n', m1, m2, m3, m4⟩ | ⟨b1, b2⟩
  · exact .inl ⟨by omega, b2, b3, b4, a1, a2, n', by omega, by omega, m3, by omega⟩
  · exact .inr ⟨.fallout, by show 622 ≤ q; omega, fallout_of b2⟩

/-- The side pipe, the load and the way up: one unit is gone, and `$787` starts again. -/
theorem to_risen1' : Leg oneOne T Side1 fun q c => Risen1 q c ∨ Rest X q c := by
  rintro q₀ c₀ ⟨a, s, w, z, k, l, n, n1, n2, n3, n4⟩
  have k' : (c₀.p.ram 0x787).toNat ≤ 24 := UInt8.le_iff_toNat_le.1 k
  refine (Room.rise_phased_as s.sizes.1 (w := 0) (by decide) T q₀ (count c₀.p.ram) n 18).mono
    (A' := fun q c => q₀ ≤ q ∧ Siding c ∧ Room.Sized (c₀.p.ram 0x754) 0 c ∧ count c.p.ram = count c₀.p.ram ∧ c.p.ram 0x747 = 0 ∧ Phased n 18 q c.p.ram) (fun _ _ h => h)
    (fun q c _ ⟨h1, h2, h3, h4, n', m1, m2, m3⟩ => .inl ?_) q₀ c₀ ⟨Nat.le_refl _, s, ⟨rfl, w⟩, rfl, z, n, Nat.le_refl _, n2, n3⟩
  have e : left c.p.ram = 24 * count c.p.ram + 24 := by unfold Play.left; rw [h2.timer.2.2]; rfl
  unfold Play.left at l n4
  exact ⟨by omega, by omega, h2, h3.2, n', by omega, by omega, m3, by omega⟩

theorem to_short1' (A : CarriedOn X) (hT : T ≤ 1910) : Leg oneOne T Risen1 fun q c => ShortWith X q c ∨ Rest X q c := by
  refine Leg.before ?_
  rintro q₀ c₀ ⟨lt, a, l₀, s, w, n, n1, n2, n3, n4⟩
  refine (approach_with A.carried (c₀.p.ram 0x762) T q₀ (9624 - left c₀.p.ram) n 19 (left c₀.p.ram + n) a (by omega) (by omega) (by omega)).mono (A' := fun q c => q₀ ≤ q ∧ Risen c ∧ c.p.ram 0x756 = 0 ∧
      c.p.ram 0x762 = c₀.p.ram 0x762 ∧ left c₀.p.ram ≤ left c.p.ram ∧ Tied n 19 (left c₀.p.ram + n) q c.p.ram)
    (fun q c h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by have := h.2.2.2.2.1; omega, h.2.2.2.2.2⟩)
    (fun q c hq ⟨xq, k, j, h0, h1, h2, p, ph, x⟩ => ?_) q₀ c₀ ⟨Nat.le_refl _, s, w, rfl, Nat.le_refl _, n, Nat.le_refl _, n2, n3, Nat.le_refl _⟩
  have l := p.ticking.left
  have gr (n : Nat) (hn : n = 1031 + k) (s : Stage Approach n c) (dn : ¬ Down c.p.ram) (g : Grows 255 c.p.ram) : Rest X q c :=
    ⟨.grown, k, h2, hn ▸ s.stopped (by rcases g.engine with e | e <;> rw [e] <;> decide), dn, xq, .inl ⟨by omega, by omega, by omega⟩, _, p.now⟩
  rcases x with ⟨e, s, dn, ⟨e8, z⟩ | g⟩ | f | f | ⟨_, s, dn, g⟩
  · obtain ⟨n', m1, m2, m3, m4⟩ := ph
    exact .inl ⟨⟨by omega, s.near.1, s.near.2, p.pole, p.up, e8, s.timer e8, z, ⟨n', by omega, by omega, m3, by omega⟩, by omega⟩, s, xq⟩
  · exact .inr (gr _ (by omega) s dn g)
  · exact .inr ⟨.dead, by show 163 ≤ q; omega, f.fallen p.up, .inr (by omega)⟩
  · exact .inr (sink_node (f.sinking p (by omega)) p.ticking.timer (by omega) (by omega))
  · exact .inr (gr _ rfl s dn g)

/-- **From boot to pixel 3155 with `X`**, or one of the other ways. -/
theorem small_way_with (A : CarriedOn X) (hT : T ≤ 1910) : Leg oneOne T (fun q c => q = 0 ∧ Boot.Start c) fun q c => ShortWith X q c ∨ Rest X q c :=
  Unit.onward (Unit.onward (Unit.onward (Unit.onward to_pipe1' to_room1') (to_side1' hT)) to_risen1') (to_short1' A hT)

/-! ## The bound -/

/-- **1943 from two legs**: from small Mario short of the pole, and from anyone else there, to charge 1910. -/
theorem bound_1943_of_legs (A : CarriedOn X) (L : Leg oneOne 1910 (ShortWith X) (Rest X)) (W : Leg oneOne 1910 (LateWide X) (Rest X)) : Plan.CpuCleanBound 1943 := by
  have P1 := Pipe.blank_checks
  have P2 := Pipe.cap_checks
  let N : Option Unit.Spot → Cls := fun i => i.elim (fun q c => q = 0 ∧ Boot.Start c) (wides X)
  have some {q : Nat} {c : Plan.Core} (h : Rest X q c) : ∃ j, N j q c := h.elim fun i h => ⟨.some i, h⟩
  refine (bound_oneOne 1943).1 (bound_of_graph oneOne 1910 N (fun c h => ⟨.none, rfl, h⟩) fun i => ?_)
  have go {i : Unit.Spot} (h : Leg oneOne 1910 (wides X i) (Rest X)) : Leg oneOne 1910 (N (.some i)) fun q c => ∃ j, N j q c := h.mono (fun _ _ h => h) fun _ _ _ h => some h
  match i with
  | .none => exact ((small_way_with A (Nat.le_refl _)).comp L).mono (fun _ _ h => h) fun _ _ _ h => some h
  | .some .hurt => exact go (hurt_spot P1 P2 walk_checks near_checks)
  | .some .page => exact go (page_spot P1 P2 walk_checks near_checks)
  | .some .page5 => exact go (page5_spot walk_checks near_checks)
  | .some .half => exact go (half_spot walk_checks near_checks)
  | .some .dead => exact go dead_spot
  | .some .over => exact go over_spot
  | .some .last => exact go (last_spot (Nat.le_refl _))
  | .some .grown => exact go (grown_spot A (Nat.le_refl _))
  | .some .sink => exact go sink_spot
  | .some .room => exact go (room_spot (Nat.le_refl _))
  | .some .fallout => exact go fallout_spot
  | .some .side => exact go side_spot
  | .some .risen => exact go (risen_spot A (Nat.le_refl _))
  | .some .late => exact go W

/-! ## From `Door` -/

/-- Where the ending is left: dead, or in the bonus pipe. -/
theorem close_exit {L q : Nat} {c : Plan.Core} (lo : 1246 ≤ q) (hL : 1254 ≤ q ∧ 9600 ≤ L ∨ 10000 ≤ L) (h : Perished c ∨ Sinking c ∧ Untouched c.p.ram ∧ L ≤ left c.p.ram + q) :
    Rest X q c := by
  rcases h with p | ⟨s, u, l⟩
  · exact ⟨.dead, by show 163 ≤ q; omega, ⟨p.entry, p.aligned, p.engine, p.up⟩, .inr (by omega)⟩
  · rcases hL with ⟨far, hL⟩ | hL
    · exact ⟨.sink, .inr ⟨far, by omega⟩, s, u.timer⟩
    · exact sink_node s u.timer (by omega) (by omega)

/-- **From `Walks` with 1770 charges and units** the level is not left before charge 1910, unless he dies. Neither the phase of `$77F` nor `$747` = 0 is needed. -/
theorem door_far : Leg oneOne 1910 (fun q c => 1254 ≤ q ∧ Unit.Walks c ∧ 1770 ≤ q + count c.p.ram ∧ 9600 ≤ left c.p.ram + q) (Rest X) := by
  refine Leg.of_inv (fun q c => 1254 ≤ q ∧ ClosingOf 9600 Ending q c) (fun q c ⟨hq, d, tm, l⟩ => ?_) (fun q c hq h => (ending_bides.next hq h.2.ending).1)
    fun q c n c' hq ⟨lo, h⟩ t lt => ?_
  · have b : Busy c.p.ram := .inl d.walks
    exact ⟨hq, d.entry, d.aligned, d.up, by rw [d.walks]; decide,
      ⟨Area.ending_entry last_fits d.entry d.untouched.timer.toTimed, fun h => absurd b h, tm, d.untouched.stage q⟩, fun x => absurd b x⟩
  · obtain rfl : n = 1 := ((ending_bides.next hq h.ending).2 n c' t).1
    rcases ((h.next (by decide) ending_bides (by decide) lt).2 1 c' t).2 with x | p | x
    · exact .inl ⟨by omega, x⟩
    · exact .inr (close_exit (L := 9600) (by omega) (.inl ⟨by omega, by decide⟩) (.inl p))
    · exact .inr (close_exit (L := 9600) (by omega) (.inl ⟨by omega, by decide⟩) (.inr x))

/-- `door_leg` with `Rest`. -/
theorem door_sharp : Leg oneOne 1910 (fun q c => 1246 ≤ q ∧ Door c ∧ ∃ n, n + 19 ≤ q ∧ c.p.ram 0x77F = phase n ∧ 1731 ≤ n + count c.p.ram) (Rest X) := by
  have B : Bides 1910 (Beating 1731) := beating_bides (beats 1731)
  refine Leg.of_inv (fun q c => 1246 ≤ q ∧ ClosingOf 10000 (Beating 1731) q c) (fun q c ⟨hq, d, n, h1, h2, h3⟩ => ?_)
    (fun q c hq h => (B.next hq h.2.ending).1) fun q c n c' hq ⟨lo, h⟩ t lt => ?_
  · have b : Busy c.p.ram := .inl d.walks
    exact ⟨hq, d.entry, d.aligned, d.up, by rw [d.walks]; decide, ⟨d.free, b, n, h1, h2, d.meter h3⟩, fun x => absurd b x⟩
  · obtain rfl : n = 1 := ((B.next hq h.ending).2 n c' t).1
    rcases ((h.next (by decide) B (by decide) lt).2 1 c' t).2 with x | p | x
    · exact .inl ⟨by omega, x⟩
    · exact .inr (close_exit (L := 10000) (by omega) (.inr (by decide)) (.inl p))
    · exact .inr (close_exit (L := 10000) (by omega) (.inr (by decide)) (.inr x))

/-! ## The two legs, small Mario's and the others', from the grab and the walk -/

/-- `last_stretch` with `Rest`: small Mario's 9 moves to behind the frame of the grab, and the 125 moves from there to `Door`. -/
theorem short_stretch {Onto : Cls}
    (G : ∀ N E M, Leg oneOne 1910 (fun q c => ShortWith X q c ∧ Tied N E M q c.p.ram) fun q c => Onto q c ∧ Gripped N E M q c.p.ram ∨ Rest X q c)
    (D : ∀ N E k, Leg oneOne 1910 (fun q c => Onto q c ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
      fun q c => Door c ∧ k ≤ count c.p.ram ∧ Phased (N + 125) E q c.p.ram ∨ Rest X q c) : Leg oneOne 1910 (ShortWith X) (Rest X) := by
  let Held (q : Nat) (c : Plan.Core) : Prop := 1246 ≤ q ∧ Onto q c ∧ ∃ n, n + 19 ≤ q ∧ c.p.ram 0x77F = phase n ∧ 1606 ≤ n + count c.p.ram
  refine Leg.comp (B := Held) ?_ ?_
  · rintro q₀ c₀ ⟨s, p⟩
    obtain ⟨n, n1, n2, n3, n4⟩ := s.2.2.2.2.2.2.2.2.1
    refine ((G n (q₀ - n) (left c₀.p.ram + n)).since (start := 1246)).mono (fun _ _ h => h) (fun q c _ ⟨lo, h⟩ => h.imp ?_ id) q₀ c₀
      ⟨s.1, ⟨s, p⟩, n, Nat.le_refl _, by omega, n3, Nat.le_refl _⟩
    rintro ⟨o, m, m1, m2, m3, m4⟩
    exact ⟨lo, o, m, by omega, m3, by omega⟩
  · refine Leg.comp (B := fun q c => 1246 ≤ q ∧ Door c ∧ ∃ n, n + 19 ≤ q ∧ c.p.ram 0x77F = phase n ∧ 1731 ≤ n + count c.p.ram) ?_ door_sharp
    rintro q₀ c₀ ⟨lo, o, n, n1, n2, n3⟩
    refine ((D n 19 (count c₀.p.ram)).since (start := 1246)).mono (fun _ _ h => h) (fun q c _ ⟨lo, h⟩ => h.imp ?_ id) q₀ c₀
      ⟨lo, o, Nat.le_refl _, n, Nat.le_refl _, n1, n2⟩
    rintro ⟨d, k, m, m1, m2, m3⟩
    exact ⟨lo, d, m, m2, m3, by omega⟩

/-- **The same for the others**: behind the frame of the grab the charge and the count make 1645 or more, and it is 125 frames from there to `Walks`. -/
theorem wide_stretch {Onto : Cls}
    (G : Leg oneOne 1910 (LateWide X) fun q c => Onto q c ∧ 1645 ≤ q + count c.p.ram ∧ 9576 ≤ 24 * count c.p.ram + q ∨ Rest X q c)
    (D : ∀ start k, Leg oneOne 1910 (fun q c => start ≤ q ∧ Onto q c ∧ k ≤ count c.p.ram)
      fun q c => start + 125 ≤ q ∧ Unit.Walks c ∧ k ≤ count c.p.ram ∨ Rest X q c) : Leg oneOne 1910 (LateWide X) (Rest X) := by
  refine Leg.comp (B := fun q c => 1254 ≤ q ∧ Onto q c ∧ 1645 ≤ q + count c.p.ram ∧ 9576 ≤ 24 * count c.p.ram + q)
    ((G.since (start := 1254)).mono (fun q c h => ⟨by have := h.late; omega, h⟩) fun q c _ h => h.2.imp (⟨h.1, ·⟩) id) ?_
  rintro q₀ c₀ ⟨lo, o, tm, l⟩
  refine Leg.comp (B := fun q c => 1254 ≤ q ∧ Unit.Walks c ∧ 1770 ≤ q + count c.p.ram ∧ 9600 ≤ left c.p.ram + q)
    ((D q₀ (count c₀.p.ram)).mono (A' := fun q c => q = q₀ ∧ c = c₀) (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨Nat.le_refl _, o, Nat.le_refl _⟩) fun q c _ h => h.imp ?_ id)
    door_far q₀ c₀ ⟨rfl, rfl⟩
  rintro ⟨h1, d, h2⟩
  simp only [Play.left]
  exact ⟨by omega, d, by omega, by omega⟩

/-! ## From invariants of the ending -/

/-- An invariant of the ending that lasts until `T` from small Mario's earliest place short of the pole, with his place and `X`. -/
def CloseShort (X : Cls) (T : Nat) : Prop := ∃ I, Bides T I ∧ ∀ q c, ShortWith X q c → I q c

/-- The same for everyone else. -/
def CloseWide (X : Cls) (T : Nat) : Prop := ∃ I, Bides T I ∧ ∀ q c, LateWide X q c → I q c

theorem close_unit (C : CloseUnit T) : CloseShort X T := by
  obtain ⟨I, B, enter⟩ := C
  exact ⟨I, B, fun q c ⟨⟨h1, h2, _, h4, _, h6, h7, h8, h9, h10⟩, _⟩ => enter q c h1 h2 h4 h6 h7 h8 h9 h10⟩

theorem short_closes (C : CloseShort X T) (hT : T ≤ 1910) : Leg oneOne T (ShortWith X) (Rest X) := by
  obtain ⟨I, B, enter⟩ := C
  refine ((closing_leg (L := 10000) (by decide) B hT).since (start := 1246)).mono (fun q c h => ?_) fun q c _ h => close_exit h.1 (.inr (Nat.le_refl _)) h.2
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, _, _, _, h10⟩, _⟩ := id h
  have dn : ¬ Down c.p.ram := by rintro (e | e) <;> rw [h6] at e <;> cases e
  exact ⟨h1, h2, h3, h4, h5, dn, enter q c h, h10⟩

theorem wide_closes (W : CloseWide X T) (hT : T ≤ 1910) : Leg oneOne T (LateWide X) (Rest X) := by
  obtain ⟨I, B, enter⟩ := W
  exact ((closing_leg (L := 9600) (by decide) B hT).since (start := 1254)).mono
    (fun q c h => ⟨by have := h.late; omega, h.entry, h.aligned, h.untouched, h.up, h.still, enter q c h, Nat.le_trans (by decide) h.clock⟩)
    fun q c _ h => close_exit (by omega) (.inl ⟨h.1, Nat.le_refl _⟩) h.2

/-- **1943 from two invariants of the ending**, with what is carried along (`X`). -/
theorem any_1943 (A : CarriedOn X) (C : CloseShort X 1910) (W : CloseWide X 1910) : Plan.CpuCleanBound 1943 :=
  bound_1943_of_legs A (short_closes C (Nat.le_refl _)) (wide_closes W (Nat.le_refl _))

/-- The same with nothing carried along. -/
theorem any_1943_of (C : CloseUnit 1910) (W : CloseWide (fun _ _ => True) 1910) : Plan.CpuCleanBound 1943 :=
  any_1943 kept_nothing (close_unit C) W

#print axioms bound_1943_of_legs
#print axioms short_stretch
#print axioms wide_stretch
#print axioms any_1943
#print axioms any_1943_of
end Smb.Level.Surface.Wide
