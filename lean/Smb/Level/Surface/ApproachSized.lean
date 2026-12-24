import Smb.Level.Surface.ApproachAny
import Smb.Level.Play.SizedFrame

/-!
# From the exit pipe towards the flagpole, at any size, from rest

* `approach_sized`: `approach_any` with 222 frames in place of 213, whatever happens to him.
* `approach_free`: 231 frames, as for small Mario, unless he is interrupted; if he is, he is still short of the lane 222 frames after the pipe.

He comes out at rest at pixel 2616, which counts as frame 1031 (`Outset`). Frame `1080 + k` is for a Mario who has been interrupted.
Growing or taking a flower costs 58 frames, so he has 9 to spare. An injury costs 58 frames before it moves him, and it may give back 7.2 of them. Struck late, he has already
lost 15 frames against 640 a frame (`FromRest`), and `1080 + k` holds at once. Struck in the first 27 frames he counts as frame `1088 + k` until it is over
(`Hurting`), and then he is 8 frames more behind than that (`Area.Checks.injured`).
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Room Smb.Exec.Launch Stride
open Smb.Bound.Sweep (Aligned)
open Smb.Bound.Opening33 (X readX)
open Smb.Bound.SpeedLink (HC hc)

/-! ## The two stages with any phase -/

structure Riding (A : Area) (P : Ram → Prop) (s0 l : Nat) (c : Plan.Core) : Prop where
  entry : Entry A.Between c
  aligned : Aligned c
  phase : P c.p.ram
  low : s0 ≤ Scroll.screen c.p.ram
  high : Scroll.screen c.p.ram ≤ l

/-- `Stage` with any phase `P`, and the screen at `l` or less. -/
inductive Ride (P : Ram → Prop) (l : Nat) (c : Plan.Core) : Prop
  | first (g : Riding walk P 0 l c) (load : Behind walk.listEnd 3066 c.p.ram) (lead : Lead 384 c.p.ram)
  | second (g : Riding near P 2683 l c)

/-- In every area whose lane is the flagpole's a frame leads from `P` to `Q`. -/
def Law (P Q : Ram → Prop) (l : Nat) : Prop :=
  ∀ {A : Area} {s0 top : Nat} {k : A.Kit s0 top}, A.Checks k → k.lane = 3155 → ∀ {b : Nat} {c : Plan.Core}, Entry A.Between c → P c.p.ram →
    Truck k.watch A.listEnd b s0 l c.p.ram → (k.watch → b + 3 ≤ top) →
    Safe A.spec c ∧ ∀ m c', Tick A.spec c m c' → m = 1 ∧ Entry (fun r => A.Between r ∧ (Q r ∧ Truck k.watch A.listEnd (b + 3) s0 (l + 3) r) ∧ Sinks r) c'

variable {P Q : Ram → Prop} {l n : Nat} {c : Plan.Core}

theorem Ride.holds (h : Ride P l c) : P c.p.ram := by
  rcases h with g | g
  · exact g.phase
  · exact g.phase

theorem Ride.mono {l' : Nat} (h : Ride P l c) (e : P c.p.ram → Q c.p.ram) (hl : l ≤ l') : Ride Q l' c := by
  rcases h with ⟨g, a, b⟩ | g
  · exact .first ⟨g.entry, g.aligned, e g.phase, g.low, Nat.le_trans g.high hl⟩ a b
  · exact .second ⟨g.entry, g.aligned, e g.phase, g.low, Nat.le_trans g.high hl⟩

theorem Ride.stage {F : Nat → X → Nat → Prop} (h : Ride (Before F n) l c) (hl : l ≤ 40 + 3 * n) : Stage F n c := by
  rcases h with ⟨g, a, b⟩ | g
  · exact .first ⟨g.entry, g.aligned, g.phase, g.low, Nat.le_trans g.high hl⟩ a b
  · exact .second ⟨g.entry, g.aligned, g.phase, g.low, Nat.le_trans g.high hl⟩

theorem Ride.next (K1 : walk.Checks walkKit) (K2 : near.Checks nearKit) (law : Law P Q l) (hn : l + 3 ≤ 40 + 3 * n) (h : Ride P l c) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ (¬ Down c'.p.ram ∧ Ride Q (l + 3) c' ∨ Fell n c' ∨ Piped n c') := by
  rcases h with ⟨g, ld, le⟩ | g
  · have x := law K1 rfl g.entry g.phase (b := 3066) ⟨fun _ => ld, fun _ => le, g.low, g.high⟩ (fun _ => by decide)
    rw [walk_spec] at x
    refine ⟨x.1, fun m c' t => ?_⟩
    obtain ⟨m1, e⟩ := x.2 m c' t
    have t' : Tick walk.spec c m c' := by rw [walk_spec]; exact t
    have s' : Safe walk.spec c := by rw [walk_spec]; exact x.1
    have T := e.ram.2.1.2
    have g' : Riding walk Q 0 (l + 3) c' := ⟨{ e with ram := e.ram.1 }, e.aligned s' t' (flags_a5 walk_flags e.ram.1.mem), e.ram.2.1.1, T.low, T.high⟩
    have ld' := T.load trivial
    have le' := T.lead trivial
    refine ⟨m1, ?_⟩
    by_cases d : Down c'.p.ram
    · rcases d with d | d
      · exact .inr (.inl ⟨g'.entry.widen walk_near, g'.aligned, d, Nat.le_trans g'.high hn⟩)
      · exact .inr (.inr ⟨.inl ⟨g'.entry, ld', le'⟩, g'.aligned, d, e.ram.2.2 d, Nat.le_trans g'.high hn⟩)
    · refine .inl ⟨d, ?_⟩
      by_cases h8 : ahead c'.p.ram ≤ 3066
      · exact .first g' ⟨ld'.1, h8⟩ le'
      · refine .second ⟨g'.entry.widen walk_near, g'.aligned, g'.phase, ?_, g'.high⟩
        unfold Lead at le'; omega
  · have x := law K2 rfl g.entry g.phase (b := 0) ⟨fun i => i.elim, fun i => i.elim, g.low, g.high⟩ (fun i => i.elim)
    rw [near_spec] at x
    refine ⟨x.1, fun m c' t => ?_⟩
    obtain ⟨m1, e⟩ := x.2 m c' t
    have t' : Tick near.spec c m c' := by rw [near_spec]; exact t
    have s' : Safe near.spec c := by rw [near_spec]; exact x.1
    have T := e.ram.2.1.2
    have g' : Riding near Q 2683 (l + 3) c' := ⟨{ e with ram := e.ram.1 }, e.aligned s' t' (flags_a5 near_flags e.ram.1.mem), e.ram.2.1.1, T.low, T.high⟩
    refine ⟨m1, ?_⟩
    by_cases d : Down c'.p.ram
    · rcases d with d | d
      · exact .inr (.inl ⟨g'.entry, g'.aligned, d, Nat.le_trans g'.high hn⟩)
      · exact .inr (.inr ⟨.inr g'.entry, g'.aligned, d, e.ram.2.2 d, Nat.le_trans g'.high hn⟩)
    · exact .inl ⟨d, .second g'⟩

theorem Ride.clocked {l' : Nat} (h : Ride P l c) {o : UInt8} {k : Nat} (p : Clocked o k c.p.ram) (hk : k ≤ 9000) (e6 : ¬ Down c.p.ram) {m : Nat} {c' : Plan.Core}
    (t : Tick oneOne c m c') (h' : ¬ Down c'.p.ram ∧ Ride Q l' c' ∨ Fell n c' ∨ Piped n c') : Clocked o (k + 1) c'.p.ram := by
  have play : c'.p.ram 0x772 = 3 := by
    rcases h' with ⟨_, g | g⟩ | g | g
    · exact g.entry.ram.mem.base.2.1
    · exact g.entry.ram.mem.base.2.1
    · exact g.entry.ram.mem.base.2.1
    · rcases g.entry with e | e
      · exact e.1.ram.mem.base.2.1
      · exact e.ram.mem.base.2.1
  rcases h with g | g
  · exact p.next walk_surface g.entry hk e6 t play
  · exact p.next near_surface g.entry hk e6 t play

theorem Fell.later {n' : Nat} (h : Fell n c) (hn : n ≤ n') : Fell n' c := { h with screen := by have := h.screen; omega }
theorem Piped.later {n' : Nat} (h : Piped n c) (hn : n ≤ n') : Piped n' c := { h with screen := by have := h.screen; omega }

/-! ## What he has lost -/

theorem _root_.Smb.Level.Play.Before.grow {F : Nat → X → Nat → Prop} {n n' : Nat} {r : Ram} (h : Before Play.never n r) (hn : n ≤ n') : Before F n' r := by
  have up {p : Nat} (h : Pot p n r) : Pot p n' r := by unfold Pot at *; omega
  rcases h with h | h | ⟨g, h | h | ⟨_, h⟩⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨g, .inl ?_⟩)
    rcases h with ⟨a, b, c, s⟩ | ⟨a, b, c, s⟩ | ⟨a, b, c, s⟩
    · exact .inl ⟨a, b, up c, s⟩
    · exact .inr (.inl ⟨a, b, up c, s⟩)
    · exact .inr (.inr ⟨a, b, up c, s⟩)
  · exact .inr (.inr ⟨g, .inr (.inl ⟨h.1, up h.2.pot, h.2.timer, h.2.size⟩)⟩)
  · exact (h.run _ (.inl rfl)).elim

/-- The gain of a first frame from rest is at most 384. -/
theorem first_gain : ((succAny start.x).all fun e => decide (e.2 ≤ 384)) = true := by native_decide

/-- `Approach`, and that from his first frame on he is at least 256 (one pixel) behind 640 a frame. -/
def Outset (n : Nat) (x : X) (p : Nat) : Prop := Approach n x p ∧ (1032 ≤ n → p + 256 ≤ 2616 * 256 + 640 * (n - 1031))

theorem setting_out : Runner 3155 1262 Outset where
  move {n x p x' p'} hn h f := by
    refine ⟨approaching.move hn h.1 f, fun _ => ?_⟩
    obtain ⟨d, hd, hp, hd'⟩ := f.succ
    by_cases e : 1032 ≤ n
    · have := h.2 e; omega
    · obtain ⟨⟨h1, _, h⟩, _⟩ := h
      obtain rfl : n = 1031 := by omega
      rcases h with ⟨_, g, hg, pg⟩ | h
      · rw [show 1031 - 1031 = 0 from rfl, (rest_parts launch366_ok).1] at hg
        have hg := List.mem_singleton.1 hg
        have e1 : ofX x = start.x := congrArg Prod.fst hg
        have e2 : g = 0 := congrArg Prod.snd hg
        rw [e1] at hd
        have : d ≤ 384 := of_decide_eq_true (List.all_eq_true.1 first_gain _ hd)
        omega
      · have e1 : frames366 = 27 := rfl
        have e2 : goal366 = 7295 := rfl
        omega
  short hn h := approaching.short hn h.1
  slow h := approaching.slow h.1

/-- `j` frames after the pipe he has lost a pixel; after 27 frames, 9985. -/
theorem Outset.lost {j p : Nat} {x : X} (h : Outset (1031 + j) x p) (hj : 1 ≤ j) :
    p + 9985 ≤ 2616 * 256 + 640 * j ∨ j ≤ 27 ∧ p + 256 ≤ 2616 * 256 + 640 * j := by
  have l := h.2 (by omega)
  obtain ⟨⟨_, _, ⟨a, _⟩ | h⟩, _⟩ := h
  · have a : 1031 + j - 1031 ≤ 27 := a
    exact .inr ⟨by omega, by omega⟩
  · have e1 : frames366 = 27 := rfl
    have e2 : goal366 = 7295 := rfl
    rw [e1, e2] at h
    exact .inl (by omega)

/-! ## The phase, `k` frames after the pipe -/

/-- He has been interrupted. -/
def Marred (k : Nat) (r : Ram) : Prop := (∃ m, Hurting m r ∧ 7 ≤ m ∧ m ≤ 1088 + k ∧ m + (r 0x747).toNat ≤ 1370) ∨ Before Play.never (1080 + k) r

def Fared (k : Nat) (r : Ram) : Prop := Unjolted Outset (1031 + k) r ∨ Marred k r

theorem Jolted.marred {j : Nat} {r : Ram} (h : Jolted Outset (1031 + j) r) (hj : 1 ≤ j) : Marred j r := by
  have L := Outset.lost (h.run _ (.inl rfl)) hj
  have u : (r 0x747).toNat = 255 := by rw [h.timer]; rfl
  have c0 : hurtCost 255 = 37120 := by decide
  rcases h.engine with e | e | e
  · exact .inr (.inr (.inr ⟨h.hale, .inl (.inl ⟨e, by omega, by unfold Pot; omega, .inl h.size⟩)⟩))
  · rcases L with L | ⟨h27, L⟩
    · exact .inr (.inr (.inr ⟨h.hale, .inl (.inr (.inr ⟨e, by omega, by unfold Pot; rw [u, c0]; omega, .inl h.size⟩))⟩))
    · exact .inl ⟨1088 + j, ⟨h.hale, e, .inr (.inr ⟨e, by omega, by unfold Pot; rw [u, c0]; omega, .inl h.size⟩)⟩, by omega, by omega, by omega⟩
  · exact .inr (.inr (.inr ⟨h.hale, .inl (.inr (.inl ⟨e, by omega, by unfold Pot; omega, h.size⟩))⟩))

/-- **A frame**: one of the first 231 from the pipe if nothing has happened to him, of the first 222 if something has. -/
theorem fared_law {k : Nat} : Law (fun r => ¬ Down r ∧ (Unjolted Outset (1031 + k) r ∧ k < 231 ∨ Marred k r ∧ k < 222)) (Fared (k + 1)) (40 + 3 * (1031 + k)) := by
  intro A s0 top K C lane b c he h T hb
  obtain ⟨dn, ⟨h, hk⟩ | ⟨⟨m, h, m7, mk, mu⟩ | h, hk⟩⟩ := h
  · obtain ⟨safe, x⟩ := C.loose (N := 1262) (by rw [lane]; exact setting_out) (by omega) he h T hb (by omega)
    refine ⟨safe, fun m c' t => ?_⟩
    obtain ⟨m1, e⟩ := x m c' t
    refine ⟨m1, { e with ram := ⟨e.ram.1, ⟨?_, e.ram.2.1.2⟩, e.ram.2.2⟩ }⟩
    rcases e.ram.2.1.1 with h | h | h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inl h
    · exact .inr (Jolted.marred (j := k + 1) h (by omega))
  · have u9 : 0xC9 ≤ (c.p.ram 0x747).toNat := by
      rcases h.stopped with S | S | S
      · have := S.1; rw [h.engine] at this; cases this
      · have := S.1; rw [h.engine] at this; cases this
      · exact S.2.1
    obtain ⟨safe, x⟩ := C.injured (N := 1302) (by rw [lane]; decide) (by omega) (by omega) he h T hb (by omega)
    refine ⟨safe, fun m' c' t => ?_⟩
    obtain ⟨m1, e⟩ := x m' c' t
    refine ⟨m1, { e with ram := ⟨e.ram.1, ⟨.inr ?_, e.ram.2.1.2⟩, e.ram.2.2⟩ }⟩
    rcases e.ram.2.1.1 with ⟨h, u⟩ | ⟨h, u⟩ | h
    · exact .inl ⟨m, h, m7, by omega, by rw [u]; exact mu⟩
    · refine .inl ⟨m + 1, h, by omega, by omega, ?_⟩
      rw [u, UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by show 1 ≤ _; omega))]
      show m + 1 + (_ - 1) ≤ _
      omega
    · exact .inr ((h (m - 7) (by omega)).grow (by omega))
  · obtain ⟨safe, x⟩ := C.frame (F := Play.never) (N := 1302) (by rw [lane]; exact never) (by rw [lane]; decide) (by omega) he h dn T hb (by omega)
    refine ⟨safe, fun m' c' t => ?_⟩
    obtain ⟨m1, e⟩ := x m' c' t
    exact ⟨m1, { e with ram := ⟨e.ram.1, ⟨.inr (.inr e.ram.2.1.1), e.ram.2.1.2⟩, e.ram.2.2⟩ }⟩

/-- Interrupted, from frame 222 on: `Stage` as `approach_any` has it. -/
theorem Marred.before {k : Nat} {r : Ram} (h : Marred k r) (hk : 90 ≤ k) : Before Never (1080 + k) r := by
  rcases h with ⟨m, h, _, _, mu⟩ | h
  · have u9 : 0xC9 ≤ (r 0x747).toNat := by
      rcases h.stopped with S | S | S
      · have := S.1; rw [h.engine] at this; cases this
      · have := S.1; rw [h.engine] at this; cases this
      · exact S.2.1
    exact Before.grow (n := m) (.inr (.inr ⟨h.hale, .inl h.stopped⟩)) (by omega)
  · exact h.of_never

/-- From frame 27 on nothing said of him from rest is lost by counting him as interrupted. -/
theorem fared_before {k : Nat} {r : Ram} (h : Fared k r) (hk : 90 ≤ k) : Before Never (1080 + k) r := by
  rcases h with h | h
  · refine .inr (.inr ⟨h.hale, .inr (.inl ⟨h.engine, ?_, h.timer, h.size⟩)⟩)
    have L := (Outset.lost (h.run _ (.inl rfl)) (by omega)).resolve_right (by omega)
    unfold Pot; omega
  · exact h.before hk

/-- He comes out of the pipe. -/
theorem _root_.Smb.Level.Room.Risen.ride (h : Risen c) {k : Nat} (time : 9624 ≤ left c.p.ram + k) :
    Ride (Unjolted Outset 1031) (40 + 3 * 1031) c ∧ ¬ Down c.p.ram ∧ Clocked (c.p.ram 0x762) k c.p.ram := by
  obtain ⟨s, dn, p⟩ := h.surface_any time
  have e8 : c.p.ram 0x0E = 8 := h.cells (by decide)
  have v0 : c.p.ram 0x57 = 0 := h.cells (by decide)
  have r := h.fits.exactly risen_rest
  have r1 : c.p.ram 0x703 = 0 := r.atByte _ _ (by decide)
  have r2 : c.p.ram 0x70B = 0 := r.atByte _ _ (by decide)
  have pc : pace c.p.ram = 2616 * 256 := by
    simp only [pace, q32, HC.D, HC.L, HC.P, hc, h.cells (a := 0x71A) (v := 0x0A) (by decide), h.cells (a := 0x71C) (v := 0) (by decide),
      h.cells (a := 0x6D) (v := 0x0A) (by decide), h.cells (a := 0x86) (v := 0x38) (by decide), h.cells (a := 0x400) (v := 0) (by decide)]
    decide
  have e (b : Before Never 1089 c.p.ram) : Unjolted Outset 1031 c.p.ram := by
    refine ⟨?_, e8, h.cells (by decide), r2, fun v hv => ⟨⟨Nat.le_refl _, .start launch366_ok ?_ (Nat.le_of_eq pc)⟩, fun h => absurd h (by decide)⟩⟩
    · rcases b with b | b | b
      · exact absurd b dn
      · have := b.1; rw [e8] at this; cases this
      · exact b.1
    · obtain rfl : v = 0 := by rcases hv with rfl | rfl; exact v0; rfl
      simp only [readX, h.cells (a := 0x700) (v := 0) (by decide), h.cells (a := 0x705) (v := 0) (by decide), h.cells (a := 0x33) (v := 1) (by decide),
        h.cells (a := 0x45) (v := 0) (by decide), r1]
  refine ⟨?_, dn, p⟩
  have hi : Scroll.screen c.p.ram ≤ 40 + 3 * 1031 := by rw [h.screen]; decide
  rcases s with ⟨g, a, b⟩ | g
  · exact .first ⟨g.entry, g.aligned, e g.phase, g.low, hi⟩ a b
  · exact .second ⟨g.entry, g.aligned, e g.phase, g.low, hi⟩

/-! ## The legs -/

/-- `k` frames after the pipe play goes on. -/
structure Faring (o : UInt8) (k₀ k : Nat) (c : Plan.Core) : Prop where
  ride : Ride (Fared k) (40 + 3 * (1031 + k)) c
  up : ¬ Down c.p.ram
  clock : Clocked o (k₀ + k) c.p.ram

theorem Faring.next (K1 : walk.Checks walkKit) (K2 : near.Checks nearKit) {o : UInt8} {k₀ k : Nat} (hk₀ : k₀ ≤ 7000) (h : Faring o k₀ k c)
    (hk : k < 222 ∨ k < 231 ∧ Unjolted Outset (1031 + k) c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Clocked o (k₀ + (k + 1)) c'.p.ram ∧
      (Faring o k₀ (k + 1) c' ∨ Fell (1031 + (k + 1)) c' ∨ Piped (1031 + (k + 1)) c') := by
  have r : Ride (fun r => ¬ Down r ∧ (Unjolted Outset (1031 + k) r ∧ k < 231 ∨ Marred k r ∧ k < 222)) (40 + 3 * (1031 + k)) c := by
    refine h.ride.mono (fun f => ⟨h.up, ?_⟩) (Nat.le_refl _)
    rcases hk with hk | hk
    · exact f.imp (⟨·, by omega⟩) (⟨·, hk⟩)
    · exact .inl ⟨hk.2, hk.1⟩
  have hk : k < 231 := by omega
  obtain ⟨safe, x⟩ := r.next K1 K2 fared_law (n := 1031 + (k + 1)) (by omega)
  refine ⟨safe, fun m c' t => ?_⟩
  obtain ⟨m1, y⟩ := x m c' t
  have p : Clocked o (k₀ + (k + 1)) c'.p.ram := r.clocked h.clock (by omega) h.up t y
  exact ⟨m1, p, y.imp (fun ⟨d, s⟩ => ⟨s.mono id (by omega), d, p⟩) id⟩

/-- **From the exit pipe, at any size, whatever happens**: 222 frames later he is still short of the lane. -/
theorem approach_sized (K1 : walk.Checks walkKit) (K2 : near.Checks nearKit) (o : UInt8) (T start k₀ : Nat) (hk₀ : k₀ ≤ 7000) :
    Leg oneOne T (fun q c => start ≤ q ∧ Risen c ∧ c.p.ram 0x762 = o ∧ 9624 ≤ left c.p.ram + k₀) fun q c => ∃ k, start + k ≤ q ∧ k ≤ 222 ∧
      Clocked o (k₀ + k) c.p.ram ∧ (k = 222 ∧ Stage Never 1302 c ∧ ¬ Down c.p.ram ∨ Fell (1031 + k) c ∨ Piped (1031 + k) c) := by
  refine Leg.of_inv (fun q c => ∃ k, start + k ≤ q ∧ k < 222 ∧ Faring o k₀ k c) (fun q c ⟨hq, h, e, t⟩ => ?_)
    (fun q c _ ⟨k, _, hk, f⟩ => (f.next K1 K2 hk₀ (.inl hk)).1) fun q c m c' _ ⟨k, hq, hk, f⟩ t _ => ?_
  · obtain ⟨r, d, p⟩ := h.ride t
    exact ⟨0, by omega, by omega, r.mono .inl (Nat.le_refl _), d, e ▸ p⟩
  · obtain ⟨m1, p, x⟩ := (f.next K1 K2 hk₀ (.inl hk)).2 m c' t
    rcases x with f' | x
    · by_cases e : k + 1 = 222
      · have r := f'.ride
        rw [e] at r
        exact .inr ⟨k + 1, by omega, by omega, p, .inl ⟨e, (r.mono (fun h => fared_before h (by decide)) (Nat.le_refl _)).stage (by decide), f'.up⟩⟩
      · exact .inl ⟨k + 1, by omega, by omega, f'⟩
    · exact .inr ⟨k + 1, by omega, by omega, p, .inr x⟩

/-- **From the exit pipe, at any size**: 231 frames later he is still short of the lane, or he has been interrupted, and he was still short of it after 222. -/
theorem approach_free (K1 : walk.Checks walkKit) (K2 : near.Checks nearKit) (o : UInt8) (T start k₀ : Nat) (hk₀ : k₀ ≤ 7000) :
    Leg oneOne T (fun q c => start ≤ q ∧ Risen c ∧ c.p.ram 0x762 = o ∧ 9624 ≤ left c.p.ram + k₀) fun q c => ∃ k, start + k ≤ q ∧ k ≤ 231 ∧
      Clocked o (k₀ + k) c.p.ram ∧ (¬ Down c.p.ram ∧ (k = 231 ∧ Ride (Unjolted Outset 1262) (40 + 3 * 1262) c ∨ 222 ≤ k ∧ Stage Never (1080 + k) c) ∨
        Fell (1031 + k) c ∨ Piped (1031 + k) c) := by
  let I (q : Nat) (c : Plan.Core) : Prop := ∃ k, start + k ≤ q ∧ (k < 222 ∨ k < 231 ∧ Unjolted Outset (1031 + k) c.p.ram) ∧ Faring o k₀ k c
  refine Leg.of_inv I (fun q c ⟨hq, h, e, t⟩ => ?_)
    (fun q c _ ⟨k, _, hk, f⟩ => (f.next K1 K2 hk₀ hk).1) fun q c m c' _ ⟨k, hq, hk, f⟩ t _ => ?_
  · obtain ⟨r, d, p⟩ := h.ride t
    exact ⟨0, by omega, .inl (by omega), r.mono .inl (Nat.le_refl _), d, e ▸ p⟩
  · obtain ⟨m1, p, x⟩ := (f.next K1 K2 hk₀ hk).2 m c' t
    have hk : k < 231 := by omega
    rcases x with f' | x
    · by_cases lt : k + 1 < 222
      · exact .inl ⟨k + 1, by omega, .inl lt, f'⟩
      rcases f'.ride.holds with u | u
      · by_cases e : k + 1 = 231
        · have r := f'.ride.mono (fun _ => u) (Nat.le_refl _)
          rw [e] at r
          exact .inr ⟨k + 1, by omega, by omega, p, .inl ⟨f'.up, .inl ⟨e, r⟩⟩⟩
        · exact .inl ⟨k + 1, by omega, .inr ⟨by omega, u⟩, f'⟩
      · exact .inr ⟨k + 1, by omega, by omega, p, .inl ⟨f'.up, .inr ⟨by omega, (f'.ride.mono (fun _ => u.before (by omega)) (Nat.le_refl _)).stage (by omega)⟩⟩⟩
    · exact .inr ⟨k + 1, by omega, by omega, p, .inr x⟩

#print axioms approach_sized
#print axioms approach_free
end Smb.Level.Surface
