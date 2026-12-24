import Smb.Level.OneOneLattice
import Smb.Level.Surface.UnitWalk
import Smb.Level.Room.UnitRoom

/-!
# Small Mario's way to pixel 3155 with the last unit of the game timer

`Geared N E V`: `$77F` has moved `n ≥ N` times, at least `E` charges went by without a move, and `V ≤ left + 24 * n`. In play a move adds 23 or more to
`left + 24 * n`, and a paused run nothing. A load adds 24 for each move, takes one unit and sets `$787` to 24, so behind it `left + 24 * n` is a multiple of 24, and the
bound is rounded up:

| at | N | E | V | with equality at move N: `left`, count, `$787` |
|---|---:|---:|---:|---|
| the bonus pipe | 514 | 17 | 21592 | 9256, 385, 16 |
| the room | 604 | 18 | 23736 | 9240, 384, 24 |
| the side pipe | 715 | 18 | 26289 | 9129, 380, 9 |
| the exit pipe | 996 | 19 | 33024 | 9120, 379, 24 |
| pixel 3155 | 1227 | 19 | 38337 | 8889, 370, 9 |

The recorded run has 379 and 24 at the exit pipe, so nothing is lost there, and a later arrival is in the same bound. `small_way` is the leg from boot, for any deadline up to 1910. `Play.units` is what it is for: 8 moves or
more behind pixel 3155 the count and the moves together are at least 1235 + 370.
-/
namespace Smb.Level.Surface.Unit
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level Smb.Level.Surface
open Smb.Bound.Sweep (Aligned carried boot_seed)
open Smb.Level.Room (Sinking RoomStart Siding Risen Small)

/-! ## The nodes of small Mario's way -/

/-- He goes into the bonus pipe. -/
def Pipe1 (q : Nat) (c : Plan.Core) : Prop := First q c ∧ Geared 514 17 21592 q c.p.ram

/-- The first control in the bonus room. -/
def Room1 (q : Nat) (c : Plan.Core) : Prop :=
  622 ≤ q ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram ∧ 9787 + 67 ≤ left c.p.ram + q ∧ Small c.p.ram ∧
    c.p.ram 0x756 = 0 ∧ Geared 604 18 23736 q c.p.ram

/-- The side pipe. -/
def Side1 (q : Nat) (c : Plan.Core) : Prop :=
  733 ≤ q ∧ Siding c ∧ c.p.ram 0x756 = 0 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x787 ≤ 0x18 ∧ 9787 + 67 ≤ left c.p.ram + q ∧ Geared 715 18 26289 q c.p.ram

/-- Control on the exit pipe. -/
def Risen1 (q : Nat) (c : Plan.Core) : Prop :=
  1015 ≤ q ∧ 9787 + 325 ≤ left c.p.ram + q ∧ Risen c ∧ c.p.ram 0x756 = 0 ∧ Geared 996 19 33024 q c.p.ram

/-- **Short of the pole**, small and in normal control. -/
def Short1 (q : Nat) (c : Plan.Core) : Prop :=
  1246 ≤ q ∧ Entry near.Between c ∧ Aligned c ∧ Untouched c.p.ram ∧ c.p.ram 0x759 = 0 ∧ c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x756 = 0 ∧
    Geared 1227 19 38337 q c.p.ram ∧ 10000 ≤ left c.p.ram + q

/-- Where else he may be on that way: hurt or grown before the pipe, on the surface for 1261 frames, dead, in the bonus pipe again, out of the room by a fall, or
hurt or grown behind the exit pipe. They are nodes of `Lattice.spots`, and depend on `b` for the pipe only. -/
def Aside (b : Nat) (q : Nat) (c : Plan.Core) : Prop :=
  ∃ j ∈ [Lattice.Spot.hurt, .last, .dead, .sink, .fallout, .grown], Lattice.spots b 0 j q c

variable {b T : Nat}

/-! ## The legs -/

theorem to_pipe1 : Leg oneOne T (fun q c => q = 0 ∧ Boot.Start c) fun q c => Pipe1 q c ∨ Aside b q c :=
  (to_pipe_tied T).mono (fun q c h => by obtain ⟨rfl, h⟩ := h; exact boot_seed h) fun q c _ h => by
  rcases h with ⟨h1, h2, h3, h4, h5, k, h6, h7⟩ | ⟨_, k, h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩
  · exact .inl ⟨⟨h1, h2, h3, ⟨h5.1, h5.2.2⟩, h5.2.1, k, h6, h7⟩, h4.geared (by decide)⟩
  all_goals right
  · have hl := h3.ticking.left
    have hc := h3.count
    by_cases f : Fell k c
    · refine ⟨.dead, by simp, by show 163 ≤ q; omega, f.fallen h3.up, ?_⟩
      have := f.screen
      by_cases e : 577 ≤ q
      · exact .inr e
      · exact .inl ⟨h3.other, screen_page (by omega)⟩
    have s := h4.resolve_right f
    by_cases e : k = 1261
    · subst e
      exact ⟨.last, by simp, by show 1424 ≤ q; omega, s.2.near.1, s.2.near.2, h3.pole, h3.up, s.1, by omega, by omega⟩
    refine ⟨.hurt, by simp, k, h1, by omega, h3, s.1, s.2, ?_⟩
    by_cases l : k ≤ 367
    · have := (h5 l).resolve_right fun g => s.1 (.inl g.engine)
      exact .inl ⟨by omega, this.2⟩
    · exact .inr ⟨by omega, h6.resolve_left f⟩
  · have hl := h4.ticking.left
    have hc := h4.count
    exact ⟨.last, by simp, h1, h2.near.1, h2.near.2, h4.pole, h4.up, h3, by omega, by omega⟩

/-- Down the pipe: one unit is gone, and `$787` starts again. -/
theorem to_room1 : Leg oneOne T Pipe1 fun q c => Room1 q c ∨ Aside b q c := by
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

theorem to_side1 (hT : T ≤ 1910) : Leg oneOne T Room1 fun q c => Side1 q c ∨ Aside b q c := by
  rintro q₀ c₀ ⟨h1, h2, h3, h4, h5, h6, h7, n, n1, n2, n3, n4⟩
  refine (Room.room_leg_tied (9787 + 67) n 18 (left c₀.p.ram + n) T q₀ (by omega)).mono (fun _ _ h => h) (fun q c _ ⟨a1, a2, a⟩ => ?_)
    q₀ c₀ ⟨Nat.le_refl _, h2, h3, h4, h5, h6, h7, n, Nat.le_refl _, n2, n3, Nat.le_refl _⟩
  rcases a with ⟨b1, b2, b3, b4, n', m1, m2, m3, m4⟩ | ⟨b1, b2⟩
  · exact .inl ⟨by omega, b2, b3, b4, a1, a2, n', by omega, by omega, m3, by omega⟩
  · exact .inr ⟨.fallout, by simp, by show 622 ≤ q; omega, fallout_of b2⟩

/-- The side pipe, the load and the way up: one unit is gone, and `$787` starts again. -/
theorem to_risen1 : Leg oneOne T Side1 fun q c => Risen1 q c ∨ Aside b q c := by
  rintro q₀ c₀ ⟨a, s, w, z, k, l, n, n1, n2, n3, n4⟩
  have k' : (c₀.p.ram 0x787).toNat ≤ 24 := UInt8.le_iff_toNat_le.1 k
  refine (Room.rise_phased_as s.sizes.1 (w := 0) (by decide) T q₀ (count c₀.p.ram) n 18).mono
    (A' := fun q c => q₀ ≤ q ∧ Siding c ∧ Room.Sized (c₀.p.ram 0x754) 0 c ∧ count c.p.ram = count c₀.p.ram ∧ c.p.ram 0x747 = 0 ∧ Phased n 18 q c.p.ram) (fun _ _ h => h)
    (fun q c _ ⟨h1, h2, h3, h4, n', m1, m2, m3⟩ => .inl ?_) q₀ c₀ ⟨Nat.le_refl _, s, ⟨rfl, w⟩, rfl, z, n, Nat.le_refl _, n2, n3⟩
  have e : left c.p.ram = 24 * count c.p.ram + 24 := by unfold Play.left; rw [h2.timer.2.2]; rfl
  unfold Play.left at l n4
  exact ⟨by omega, by omega, h2, h3.2, n', by omega, by omega, m3, by omega⟩

theorem to_short1 (hT : T ≤ 1910) : Leg oneOne T Risen1 fun q c => Short1 q c ∨ Aside b q c := by
  refine Leg.before ?_
  rintro q₀ c₀ ⟨lt, a, l₀, s, w, n, n1, n2, n3, n4⟩
  refine (approach_tied (c₀.p.ram 0x762) T q₀ (9624 - left c₀.p.ram) n 19 (left c₀.p.ram + n) (by omega)).mono (A' := fun q c => q₀ ≤ q ∧ Risen c ∧ c.p.ram 0x756 = 0 ∧
      c.p.ram 0x762 = c₀.p.ram 0x762 ∧ left c₀.p.ram ≤ left c.p.ram ∧ Tied n 19 (left c₀.p.ram + n) q c.p.ram)
    (fun q c h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by have := h.2.2.2.2.1; omega, h.2.2.2.2.2⟩)
    (fun q c hq ⟨k, j, h0, h1, h2, p, ph, x⟩ => ?_) q₀ c₀ ⟨Nat.le_refl _, s, w, rfl, Nat.le_refl _, n, Nat.le_refl _, n2, n3, Nat.le_refl _⟩
  have l := p.ticking.left
  have gr (n : Nat) (hn : n = 1031 + k) (s : Stage Approach n c) (dn : ¬ Down c.p.ram) (g : Grows 255 c.p.ram) : Aside b q c :=
    ⟨.grown, by simp, n, 9624 - left c₀.p.ram + j, by omega, by omega, by omega, by omega,
      s.stopped (by rcases g.engine with e | e <;> rw [e] <;> decide), dn, _, p⟩
  rcases x with ⟨e, s, dn, ⟨e8, z⟩ | g⟩ | f | f | ⟨_, s, dn, g⟩
  · obtain ⟨n', m1, m2, m3, m4⟩ := ph
    exact .inl ⟨by omega, s.near.1, s.near.2, p.pole, p.up, e8, s.timer e8, z, ⟨n', by omega, by omega, m3, by omega⟩, by omega⟩
  · exact .inr (gr _ (by omega) s dn g)
  · exact .inr ⟨.dead, by simp, by show 163 ≤ q; omega, f.fallen p.up, .inr (by omega)⟩
  · exact .inr ⟨.sink, by simp, .inl ⟨by omega, by omega⟩, f.sinking p (by omega), p.ticking.timer⟩
  · exact .inr (gr _ rfl s dn g)

/-- A leg goes on from the first of its two exits. -/
theorem onward {A B C E : Cls} (h : Leg oneOne T A fun q c => B q c ∨ E q c) (h' : Leg oneOne T B fun q c => C q c ∨ E q c) :
    Leg oneOne T A fun q c => C q c ∨ E q c :=
  (h.mono (fun _ _ h => h) fun _ _ _ h => h.imp id .inr).comp h'

/-- **From boot to pixel 3155**, with the sharp bound on the timer, or one of the other ways. -/
theorem small_way (hT : T ≤ 1910) : Leg oneOne T (fun q c => q = 0 ∧ Boot.Start c) fun q c => Short1 q c ∨ Aside b q c :=
  onward (onward (onward (onward to_pipe1 to_room1) (to_side1 hT)) to_risen1) (to_short1 hT)

#print axioms small_way
end Smb.Level.Surface.Unit
