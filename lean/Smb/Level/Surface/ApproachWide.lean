import Smb.Level.Surface.UnitPlaced
import Smb.Level.Surface.ApproachSized
import Smb.Level.Play.InjuryFar

/-!
# From the exit pipe to the pole at any size, and what happens to him on the way

`approach_ways`: the first 231 frames from the exit pipe, for a Mario of any size, end in one of these.

* Nothing has happened to him: 231 frames, and he is where a run from rest can be (`Unjolted Outset 1262`, pixel 3155 or less).
* He has been hurt: 223 frames, one more than `approach_sized`, and he is at pixel 3152 or less (`Stage.short`). `S` holds of him, whatever holds behind the frame that
  hurts him and lasts (`Lasting S`); that he is small is meant, and is not proved here.
* He grows, takes a flower or dies: `k` frames, and `Stage Never (1031 + k)`: he is `k` frames from rest, with the 58 of the interruption still to come. `onward_never` goes on from there.

`X` is carried along (`CarriedOn X`), as in `UnitPlaced`, but through an interruption as well.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Room Smb.Exec.Launch Stride
open Smb.Bound.Sweep (Aligned)
open Smb.Bound.Opening33 (readX)
open Smb.Level.Surface.Unit (Carried Herded herd_carried)

/-- He has left, or holds the pole. -/
def Gone (r : Ram) : Prop := Leaves r ∨ r 0x0E = 4
theorem Gone.leaves {r : Ram} (h : ¬ Gone r) : ¬ Leaves r := fun l => h (.inl l)

/-- It holds when he comes out of the exit pipe, and a frame keeps it, interrupted or not, unless he goes into a pipe, falls or takes the pole. -/
structure CarriedOn (X : Cls) : Prop where
  start : ∀ {q : Nat} {c : Plan.Core}, 1015 ≤ q → Unit.Departs q c.p.ram → Risen c → X q c
  next : ∀ {q c c'}, X q c → ¬ Gone c.p.ram → Tick oneOne c 1 c' → X (q + 1) c'

theorem CarriedOn.carried {X : Cls} (h : CarriedOn X) : Carried X := ⟨h.start, fun x e t => h.next x (by unfold Gone Leaves; rw [e]; decide) t⟩
theorem CarriedOn.and {X Y : Cls} (h : CarriedOn X) (h' : CarriedOn Y) : CarriedOn fun q c => X q c ∧ Y q c :=
  ⟨fun a l b => ⟨h.start a l b, h'.start a l b⟩, fun x e t => ⟨h.next x.1 e t, h'.next x.2 e t⟩⟩
theorem kept_nothing : CarriedOn fun _ _ => True := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩
/-- The enemies. -/
theorem herd_kept : CarriedOn Herded := ⟨herd_carried.start, fun h e t => h.next (Gone.leaves e) t⟩

variable {X : Cls} {S : Plan.Core → Prop} {c : Plan.Core}

theorem Ride.near {P : Ram → Prop} {l : Nat} (h : Ride P l c) : Entry near.Between c ∧ Aligned c := by
  rcases h with ⟨g, _, _⟩ | g
  · exact ⟨g.entry.widen walk_near, g.aligned⟩
  · exact ⟨g.entry, g.aligned⟩

/-- `Stage Never n` in normal control. -/
theorem Stage.behind {n : Nat} (h : Stage Never n c) (e8 : c.p.ram 0x0E = 8) : pace c.p.ram + 37120 ≤ 40 * 256 + 640 * n := by
  have b : Before Never n c.p.ram := by
    rcases h with ⟨g, _, _⟩ | g
    · exact g.phase
    · exact g.phase
  rcases b with (b | b) | b | ⟨_, (b | b | b) | b | b⟩
  · rw [e8] at b; cases b
  · rw [e8] at b; cases b
  · rw [e8] at b; cases b.1
  · rw [e8] at b; cases b.1
  · rw [e8] at b; cases b.1
  · rw [e8] at b; cases b.1
  · exact b.2.pot
  · exact (b.2.run _ (.inl rfl)).elim

/-- The place that `Stage Never 1303` leaves him in normal control: pixel 3152. -/
theorem Stage.short (h : Stage Never 1303 c) (e8 : c.p.ram 0x0E = 8) : pace c.p.ram ≤ 3152 * 256 + 128 := by have := h.behind e8; omega

theorem Stage.up_to {n n' : Nat} (h : Stage Never n c) (hn : n ≤ n') : Stage Never n' c := by
  have go {s0 : Nat} {l : Nat} (hl : l ≤ 40 + 3 * n) : l ≤ 40 + 3 * n' := by omega
  have b {r : Ram} (b : Before Never n r) : Before Never n' r := Before.grow (n := n) (by
    rcases b with b | b | ⟨g, b | b | b⟩
    · exact .inl b
    · exact .inr (.inl b)
    · exact .inr (.inr ⟨g, .inl b⟩)
    · exact .inr (.inr ⟨g, .inr (.inl b)⟩)
    · exact (b.2.run _ (.inl rfl)).elim) hn
  rcases h with ⟨g, a, l⟩ | g
  · exact .first ⟨g.entry, g.aligned, b g.phase, g.low, by have := g.high; omega⟩ a l
  · exact .second ⟨g.entry, g.aligned, b g.phase, g.low, by have := g.high; omega⟩

/-! ## The phase, `k` frames after the pipe -/

/-- He has just been struck: 7 frames less than `Hurt` allows, but for the first 27 frames. -/
def Fresh (k : Nat) (r : Ram) : Prop := r 0x0E = 0xA ∧ r 0x747 = 0xFF ∧ (Hurting (1073 + k) r ∨ k ≤ 27 ∧ Hurting (1088 + k) r)

/-- He has been hurt. In turn: struck in the first 27 frames; hurt, perhaps again; back in normal control. -/
def Hurt223 (k : Nat) (r : Ram) : Prop :=
  (∃ m, Hurting m r ∧ 7 ≤ m ∧ m ≤ 1088 + k ∧ m + (r 0x747).toNat ≤ 1370) ∨ (∃ m, Hurting m r ∧ 7 ≤ m ∧ m ≤ 1080 + k) ∨ Unjolted Lagging (1080 + k) r

/-- He grows, takes a flower, dies or is down. -/
def HeldUp (k : Nat) (r : Ram) : Prop := Before Play.never (1031 + k) r

theorem hurting_of {n : Nat} {r : Ram} (g : Hale r) (e : r 0x0E = 0xA) (u : r 0x747 = 0xFF) (z : r 0x70B = 0) (p : pace r + 37120 ≤ 40 * 256 + 640 * n) : Hurting n r := by
  have u : (r 0x747).toNat = 255 := by rw [u]; rfl
  have c0 : hurtCost 255 = 37120 := by decide
  exact ⟨g, e, .inr (.inr ⟨e, by omega, by unfold Pot; rw [u, c0]; exact p, .inl z⟩)⟩

/-- He grows or takes a flower: he stands still, and from the first frame on this costs him 58. -/
theorem idle_of {n : Nat} {r : Ram} (g : Hale r) (e : r 0x0E = 9 ∨ r 0x0E = 0xC) (u : r 0x747 = 0xFF) (z : r 0x70B = 0) (p : pace r ≤ 40 * 256 + 640 * n) :
    Before Play.never n r := by
  have u : (r 0x747).toNat = 255 := by rw [u]; rfl
  rcases e with e | e
  · exact .inr (.inr ⟨g, .inl (.inl ⟨e, by omega, by unfold Pot; omega, .inl z⟩)⟩)
  · exact .inr (.inr ⟨g, .inl (.inr (.inl ⟨e, by omega, by unfold Pot; omega, z⟩))⟩)

theorem Fresh.hurt {k : Nat} {r : Ram} (h : Fresh k r) : Hurt223 k r := by
  obtain ⟨_, u, h | ⟨hk, h⟩⟩ := h
  · exact .inr (.inl ⟨_, h, by omega, by omega⟩)
  · have u : (r 0x747).toNat = 255 := by rw [u]; rfl
    exact .inl ⟨_, h, by omega, by omega, by omega⟩

theorem Jolted.first {j : Nat} {r : Ram} (h : Jolted Outset (1031 + j) r) (hj : 1 ≤ j) : Fresh j r ∨ HeldUp j r := by
  have L := Outset.lost (h.run _ (.inl rfl)) hj
  have idle (e : r 0x0E = 9 ∨ r 0x0E = 0xC) : Fresh j r ∨ HeldUp j r := .inr (idle_of h.hale e h.timer h.size (by omega))
  rcases h.engine with e | e | e
  · exact idle (.inl e)
  · rcases L with L | ⟨h27, L⟩
    · exact .inl ⟨e, h.timer, .inl (hurting_of h.hale e h.timer h.size (by omega))⟩
    · exact .inl ⟨e, h.timer, .inr ⟨h27, hurting_of h.hale e h.timer h.size (by omega)⟩⟩
  · exact idle (.inr e)

theorem Jolted.again {j : Nat} {r : Ram} (h : Jolted Lagging (1080 + j) r) : Hurt223 j r ∨ HeldUp j r := by
  have p : pace r + 37120 ≤ 40 * 256 + 640 * (1080 + j) := h.run _ (.inl rfl)
  rcases h.engine with e | e | e
  · exact .inr (idle_of h.hale (.inl e) h.timer h.size (by omega))
  · exact .inl (.inr (.inl ⟨1080 + j, hurting_of h.hale e h.timer h.size p, by omega, Nat.le_refl _⟩))
  · exact .inr (idle_of h.hale (.inr e) h.timer h.size (by omega))

theorem UnjoltedOr.hurt {n j : Nat} {r : Ram} (h : UnjoltedOr Lagging n r) (hn : n ≤ 1080 + j) : Hurt223 j r ∨ HeldUp j r := by
  have up (h : RunsBy Lagging n r) : RunsBy Lagging (1080 + j) r := fun v hv => by have := h v hv; unfold Lagging at *; omega
  rcases h with h | h | h | h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inl (.inr (.inr { h with run := up h.run }))
  · exact Jolted.again { h with run := up h.run }

private theorem ge_c9 {m : Nat} {r : Ram} (h : Hurting m r) : 0xC9 ≤ (r 0x747).toNat := by
  rcases h.stopped with S | S | S
  · have := S.1; rw [h.engine] at this; cases this
  · have := S.1; rw [h.engine] at this; cases this
  · exact S.2.1

/-- **A frame before anything has happened.** -/
theorem free_law {k : Nat} (hk : k < 231) : Law (Unjolted Outset (1031 + k)) (fun r => Unjolted Outset (1031 + (k + 1)) r ∨ Fresh (k + 1) r ∨ HeldUp (k + 1) r) (40 + 3 * (1031 + k)) := by
  intro A s0 top K C lane b c he h T hb
  obtain ⟨safe, x⟩ := C.loose (N := 1262) (by rw [lane]; exact setting_out) (by omega) he h T hb (by omega)
  refine ⟨safe, fun m c' t => ?_⟩
  obtain ⟨m1, e⟩ := x m c' t
  refine ⟨m1, { e with ram := ⟨e.ram.1, ⟨?_, e.ram.2.1.2⟩, e.ram.2.2⟩ }⟩
  rcases e.ram.2.1.1 with h | h | h | h
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inl h
  · exact .inr (Jolted.first (j := k + 1) h (by omega))

/-- **One of the first 223 frames, hurt.** -/
theorem hurt_law {k : Nat} (hk : k < 223) : Law (Hurt223 k) (fun r => Hurt223 (k + 1) r ∨ HeldUp (k + 1) r) (40 + 3 * (1031 + k)) := by
  intro A s0 top K C lane b c he h T hb
  obtain ⟨m, h, m7, mk, mu⟩ | ⟨m, h, m7, mk⟩ | h := h
  · have u9 := ge_c9 h
    obtain ⟨safe, x⟩ := C.injured_far (by rw [lane]; omega) (by omega) he h T hb (by omega)
    refine ⟨safe, fun m' c' t => ?_⟩
    obtain ⟨m1, e⟩ := x m' c' t
    refine ⟨m1, { e with ram := ⟨e.ram.1, ⟨?_, e.ram.2.1.2⟩, e.ram.2.2⟩ }⟩
    rcases e.ram.2.1.1 with ⟨h, u⟩ | ⟨h, u⟩ | h
    · exact .inl (.inl ⟨m, h, m7, by omega, by rw [u]; exact mu⟩)
    · refine .inl (.inl ⟨m + 1, h, by omega, by omega, ?_⟩)
      rw [u, UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by show 1 ≤ _; omega))]
      show m + 1 + (_ - 1) ≤ _
      omega
    · exact UnjoltedOr.hurt (h (m - 7) (by omega)) (by omega)
  · obtain ⟨safe, x⟩ := C.injured_far (by rw [lane]; omega) (by omega) he h T hb (by omega)
    refine ⟨safe, fun m' c' t => ?_⟩
    obtain ⟨m1, e⟩ := x m' c' t
    refine ⟨m1, { e with ram := ⟨e.ram.1, ⟨?_, e.ram.2.1.2⟩, e.ram.2.2⟩ }⟩
    rcases e.ram.2.1.1 with ⟨h, _⟩ | ⟨h, _⟩ | h
    · exact .inl (.inr (.inl ⟨m, h, m7, by omega⟩))
    · exact .inl (.inr (.inl ⟨m + 1, h, by omega, by omega⟩))
    · exact UnjoltedOr.hurt (h (m - 7) (by omega)) (by omega)
  · obtain ⟨safe, x⟩ := C.loose (N := 1303) (by rw [lane]; exact lagging (by decide)) (by omega) he h T hb (by omega)
    refine ⟨safe, fun m c' t => ?_⟩
    obtain ⟨m1, e⟩ := x m c' t
    exact ⟨m1, { e with ram := ⟨e.ram.1, ⟨UnjoltedOr.hurt e.ram.2.1.1 (by omega), e.ram.2.1.2⟩, e.ram.2.2⟩ }⟩

theorem _root_.Smb.Level.Play.Hurting.up_to {m n : Nat} {r : Ram} (h : Hurting m r) (hm : m ≤ n) : Before Never n r :=
  Before.grow (n := m) (.inr (.inr ⟨h.hale, .inl h.stopped⟩)) hm

theorem Hurt223.before {k : Nat} {r : Ram} (h : Hurt223 k r) (hk : 90 ≤ k) : Before Never (1080 + k) r := by
  rcases h with ⟨m, h, _, _, mu⟩ | ⟨m, h, _, mk⟩ | h
  · have := ge_c9 h
    exact h.up_to (by omega)
  · exact h.up_to mk
  · exact .inr (.inr ⟨h.hale, .inr (.inl ⟨h.engine, h.run _ (.inl rfl), h.timer, h.size⟩)⟩)

theorem Hurt223.engine {k : Nat} {r : Ram} (h : Hurt223 k r) : r 0x0E = 8 ∨ r 0x0E = 0xA := by
  rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩ | h
  · exact .inr h.engine
  · exact .inr h.engine
  · exact .inl h.engine

theorem stays_on {r : Ram} (h : r 0x0E = 8 ∨ r 0x0E = 0xA) : ¬ Gone r ∧ ¬ Play.Down r := by unfold Gone Leaves Play.Down; rcases h with h | h <;> rw [h] <;> decide

theorem _root_.Smb.Level.Play.Before.stays {F : Nat → Smb.Bound.Opening33.X → Nat → Prop} {n : Nat} {r : Ram} (h : Before F n r) (d : ¬ Down r) : ¬ Gone r := by
  have e : r 0x0E = 0xB ∨ r 0x0E = 9 ∨ r 0x0E = 0xC ∨ r 0x0E = 0xA ∨ r 0x0E = 8 := by
    rcases h with h | h | ⟨_, (h | h | h) | h | h⟩
    · exact absurd h d
    · exact .inl h.1
    · exact .inr (.inl h.1)
    · exact .inr (.inr (.inl h.1))
    · exact .inr (.inr (.inr (.inl h.1)))
    · exact .inr (.inr (.inr (.inr h.1)))
    · exact .inr (.inr (.inr (.inr h.1)))
  unfold Gone Leaves
  rcases e with e | e | e | e | e <;> rw [e] <;> decide

theorem Stage.stays {F : Nat → Smb.Bound.Opening33.X → Nat → Prop} {n : Nat} (h : Stage F n c) (d : ¬ Down c.p.ram) : ¬ Gone c.p.ram := by
  rcases h with ⟨g, _, _⟩ | g
  · exact g.phase.stays d
  · exact g.phase.stays d

/-! ## The legs -/

/-- `S` holds behind every frame that hurts him, and it lasts while he is hurt and in normal control after it. -/
structure Lasting (S : Plan.Core → Prop) : Prop where
  struck : ∀ {k c c'}, k < 231 → Ride (Unjolted Outset (1031 + k)) (40 + 3 * (1031 + k)) c → Tick oneOne c 1 c' → c'.p.ram 0x0E = 0xA → S c'
  next : ∀ {k c c'}, k < 223 → Ride (Hurt223 k) (40 + 3 * (1031 + k)) c → S c → Tick oneOne c 1 c' → c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA → S c'

theorem lasting_nothing : Lasting fun _ => True := ⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩

/-- He was hurt on the way and is `k` frames from the exit pipe. -/
structure Mended (S : Plan.Core → Prop) (k : Nat) (c : Plan.Core) : Prop where
  late : 223 ≤ k
  mark : S c
  stage : Stage Never 1303 c ∨ k = 231 ∧ Stage Never 1304 c ∧ c.p.ram 0x0E = 0xA ∧ c.p.ram 0x747 = 0xFF

/-- **From the exit pipe, at any size, whatever happens.** -/
theorem approach_ways (K1 : walk.Checks walkKit) (K2 : near.Checks nearKit) (A : CarriedOn X) (B : Lasting S) (o : UInt8) (T start k₀ : Nat) (h0 : 1055 ≤ start) (hk₀ : k₀ ≤ 6124) :
    Leg oneOne T (fun q c => start ≤ q ∧ Risen c ∧ c.p.ram 0x762 = o ∧ 9624 ≤ left c.p.ram + k₀) fun q c => ∃ k, start + k ≤ q ∧ k ≤ 231 ∧
      Clocked o (k₀ + k) c.p.ram ∧ (¬ Down c.p.ram ∧ X q c ∧ (k = 231 ∧ Ride (Unjolted Outset 1262) (40 + 3 * 1262) c ∨ Mended S k c ∨ Stage Never (1031 + k) c) ∨
        Fell (1031 + k) c ∨ Piped (1031 + k) c) := by
  let I (k : Nat) (c : Plan.Core) : Prop :=
    k < 231 ∧ Ride (Unjolted Outset (1031 + k)) (40 + 3 * (1031 + k)) c ∨ k < 223 ∧ Ride (Hurt223 k) (40 + 3 * (1031 + k)) c ∧ S c
  have mode {k : Nat} {c : Plan.Core} (h : I k c) : c.p.ram 0x0E = 8 ∨ c.p.ram 0x0E = 0xA := by
    rcases h with ⟨_, h⟩ | ⟨_, h, _⟩
    · exact .inl h.holds.engine
    · exact h.holds.engine
  refine Leg.of_inv (fun q c => ∃ k, start + k ≤ q ∧ I k c ∧ Clocked o (k₀ + k) c.p.ram ∧ X q c) (fun q c ⟨hq, h, e, t⟩ => ?_) (fun q c _ ⟨k, _, h, _⟩ => ?_)
    fun q c m c' _ ⟨k, hq, h, p, x0⟩ t _ => ?_
  · obtain ⟨r, d, p⟩ := h.ride t
    exact ⟨0, by omega, .inl ⟨by omega, r⟩, e ▸ p, A.start (by omega) ⟨by omega, .inl (by omega), .inl (by omega)⟩ h⟩
  · rcases h with ⟨hk, h⟩ | ⟨hk, h, _⟩
    · exact (h.next K1 K2 (free_law hk) (n := 1031 + (k + 1)) (by omega)).1
    · exact (h.next K1 K2 (hurt_law hk) (n := 1031 + (k + 1)) (by omega)).1
  · obtain ⟨lv, dn⟩ := stays_on (mode h)
    have halt {c' : Plan.Core} (d' : ¬ Down c'.p.ram) (x' : X (q + 1) c') (p' : Clocked o (k₀ + (k + 1)) c'.p.ram) (hk : k < 231)
        (r : Ride (HeldUp (k + 1)) (40 + 3 * (1031 + k) + 3) c') : ∃ k, start + k ≤ q + 1 ∧ k ≤ 231 ∧ Clocked o (k₀ + k) c'.p.ram ∧
        (¬ Down c'.p.ram ∧ X (q + 1) c' ∧ (k = 231 ∧ Ride (Unjolted Outset 1262) (40 + 3 * 1262) c' ∨ Mended S k c' ∨ Stage Never (1031 + k) c') ∨
          Fell (1031 + k) c' ∨ Piped (1031 + k) c') :=
      ⟨k + 1, by omega, by omega, p', .inl ⟨d', x', .inr (.inr ((r.mono Before.of_never (Nat.le_refl _)).stage (by omega)))⟩⟩
    rcases h with ⟨hk, h⟩ | ⟨hk, h, s⟩
    · obtain ⟨m1, x⟩ := (h.next K1 K2 (free_law hk) (n := 1031 + (k + 1)) (by omega)).2 m c' t
      subst m1
      have p' : Clocked o (k₀ + (k + 1)) c'.p.ram := h.clocked p (by omega) dn t x
      have x' := A.next x0 lv t
      rcases x with ⟨d', r⟩ | x
      · rcases r.holds with f | f | f
        · have r := r.mono (fun _ => f) (Nat.le_refl _)
          by_cases e : k + 1 = 231
          · obtain rfl : k = 230 := by omega
            exact .inr ⟨231, by omega, by omega, p', .inl ⟨d', x', .inl ⟨rfl, r⟩⟩⟩
          · exact .inl ⟨k + 1, by omega, .inl ⟨by omega, r.mono id (by omega)⟩, p', x'⟩
        · have s' := B.struck hk h t f.1
          by_cases lt : k + 1 < 223
          · exact .inl ⟨k + 1, by omega, .inr ⟨lt, r.mono (fun _ => f.hurt) (by omega), s'⟩, p', x'⟩
          · have H : Hurting (1073 + (k + 1)) c'.p.ram := f.2.2.resolve_right (by omega)
            refine .inr ⟨k + 1, by omega, by omega, p', .inl ⟨d', x', .inr (.inl ⟨by omega, s', ?_⟩)⟩⟩
            by_cases e : k + 1 = 231
            · exact .inr ⟨e, (r.mono (fun _ => H.up_to (by omega)) (Nat.le_refl _)).stage (by omega), f.1, f.2.1⟩
            · exact .inl ((r.mono (fun _ => H.up_to (by omega)) (Nat.le_refl _)).stage (by omega))
        · exact .inr (halt d' x' p' hk (r.mono (fun _ => f) (Nat.le_refl _)))
      · exact .inr ⟨k + 1, by omega, by omega, p', .inr x⟩
    · obtain ⟨m1, x⟩ := (h.next K1 K2 (hurt_law hk) (n := 1031 + (k + 1)) (by omega)).2 m c' t
      subst m1
      have p' : Clocked o (k₀ + (k + 1)) c'.p.ram := h.clocked p (by omega) dn t x
      have x' := A.next x0 lv t
      rcases x with ⟨d', r⟩ | x
      · rcases r.holds with f | f
        · have s' := B.next hk h s t f.engine
          by_cases e : k + 1 = 223
          · obtain rfl : k = 222 := by omega
            exact .inr ⟨223, by omega, by omega, p', .inl ⟨d', x', .inr (.inl ⟨by omega, s', .inl ((r.mono (fun _ => f.before (by omega)) (Nat.le_refl _)).stage (by omega))⟩)⟩⟩
          · exact .inl ⟨k + 1, by omega, .inr ⟨by omega, r.mono (fun _ => f) (by omega), s'⟩, p', x'⟩
        · exact .inr (halt d' x' p' (by omega) (r.mono (fun _ => f) (Nat.le_refl _)))
      · exact .inr ⟨k + 1, by omega, by omega, p', .inr x⟩

/-- `through_from` for a Mario who has been interrupted, with `X`. -/
theorem onward_never (K1 : walk.Checks walkKit) (K2 : near.Checks nearKit) (A : CarriedOn X) (o : UInt8) (T start n₀ k₀ : Nat) (h0 : n₀ < 1302) (hk₀ : k₀ ≤ 6124) :
    Leg oneOne T (fun q c => start ≤ q ∧ Stage Never n₀ c ∧ ¬ Down c.p.ram ∧ Clocked o k₀ c.p.ram ∧ X q c) fun q c => ∃ k, start + k ≤ q ∧ n₀ + k ≤ 1302 ∧
      Clocked o (k₀ + k) c.p.ram ∧ (n₀ + k = 1302 ∧ Stage Never 1302 c ∧ ¬ Down c.p.ram ∧ X q c ∨ Fell (n₀ + k) c ∨ Piped (n₀ + k) c) := by
  refine Leg.of_inv (fun q c => ∃ k, start + k ≤ q ∧ n₀ + k < 1302 ∧ Stage Never (n₀ + k) c ∧ ¬ Down c.p.ram ∧ Clocked o (k₀ + k) c.p.ram ∧ X q c)
    (fun q c ⟨h, s, d, p, j⟩ => ⟨0, by omega, by omega, s, d, p, j⟩)
    (fun q c _ ⟨n, _, hn, s, d, _⟩ => (s.next K1 K2 never (by decide) hn d).1) fun q c m c' _ ⟨k, hq, hn, s, d, p, j⟩ t _ => ?_
  obtain ⟨m1, x⟩ := (s.next K1 K2 never (by decide) hn d).2 m c' t
  have p' := s.clocked p (by omega) d t x
  subst m1
  rcases x with ⟨d', s'⟩ | x
  · have j' := A.next j (s.stays d) t
    by_cases e : n₀ + (k + 1) = 1302
    · exact .inr ⟨k + 1, by omega, by omega, p', .inl ⟨e, e ▸ s', d', j'⟩⟩
    · exact .inl ⟨k + 1, by omega, by omega, s', d', p', j'⟩
  · exact .inr ⟨k + 1, by omega, by omega, p', .inr x⟩

#print axioms approach_ways
#print axioms onward_never
end Smb.Level.Surface
