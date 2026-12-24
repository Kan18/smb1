import Smb.Level.Surface.WalkKit
import Smb.Level.Surface.NearKit
import Smb.Level.Play.Frame
import Smb.Level.Play.Paced
import Smb.Level.Play.Switch
import Smb.Level.Aligned
import Smb.Level.Surface.Timer
import Smb.Level.Play.Ending

/-!
# Play on 1-1's surface, whatever happens to Mario, up to the flagpole

`surface`: from a start of play, for 1261 frames, every handler run goes well and stays in World 1-1, until Mario has died (`Fell`)
or gone into a pipe (`Piped`). After 1261 frames play goes on (`Stage Fast 1261`) and the flagpole has not been touched.

He has at most 640 a frame, and in the first 366 frames less (`Pace366`), so he is short of pixel 3155 for 1261 frames. There are
two stages:

* `walk`, while the level loader is at most 3066 pixels in: there is no flagpole.
* `near`, from there on. The loader is at most 384 pixels ahead of the screen, so the screen is 2683 pixels in or more.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride
open Smb.Bound.Sweep (Aligned)
open Smb.Bound.Opening33 (X readX)

/-! ## What is known of him in normal control -/

/-- From rest: `Pace366`, and then at most 640 a frame. -/
def Fast (n : Nat) (x : X) (p : Nat) : Prop := n ≤ 366 ∧ Pace366 n x p ∨ 366 ≤ n ∧ p < 916 * 256 + 640 * (n - 366)

theorem fast : Runner 3155 1261 Fast where
  move {n x p x' p'} hn h p := by
    obtain ⟨d, _, hp, hd⟩ := p.succ
    rcases h with ⟨a, h⟩ | ⟨a, h⟩
    · by_cases e : n = 366
      · have := h.short a
        exact .inr ⟨by omega, by omega⟩
      · exact .inl ⟨by omega, h.move p (by omega)⟩
    · exact .inr ⟨by omega, by omega⟩
  short _ h := by
    rcases h with ⟨a, h⟩ | ⟨a, h⟩
    · have := h.short a; omega
    · omega
  slow h := by
    rcases h with ⟨_, h⟩ | ⟨a, h⟩
    · exact h.1
    · omega

/-! ## The stages -/

def idleFlags (A : Area) : Bool := (gAt A.G 0x1FD).sub (.set [0xA5])
theorem flags_a5 {A : Area} (h : idleFlags A = true) {r : Ram} (m : A.Mem r) : r 0x1FD = 0xA5 := by
  simpa [VS.mem] using VS.sub_sound h (m.glob 0x1FD)
theorem walk_flags : idleFlags walk = true := by native_decide
theorem near_flags : idleFlags near = true := by native_decide
theorem near_surface : surfaceOk near = true := by native_decide
theorem walk_near : walk.widensTo near = true := by native_decide

/-- Frame `n` of play begins: what both stages know. -/
structure Going (A : Area) (F : Nat → X → Nat → Prop) (s0 n : Nat) (c : Plan.Core) : Prop where
  entry : Entry A.Between c
  aligned : Aligned c
  phase : Before F n c.p.ram
  low : s0 ≤ Scroll.screen c.p.ram
  high : Scroll.screen c.p.ram ≤ 40 + 3 * n

/-- Play goes on. -/
inductive Stage (F : Nat → X → Nat → Prop) (n : Nat) (c : Plan.Core) : Prop
  | first (g : Going walk F 0 n c) (load : Behind walk.listEnd 3066 c.p.ram) (lead : Lead 384 c.p.ram)
  | second (g : Going near F 2683 n c)

/-- What the game timer's checks follow, `n` frames after a start of play at which it shows 400: the timer, the time-up flag, the halfway
page of the player who is not on, and that the flagpole has not been touched. -/
structure Clocked (o : UInt8) (n : Nat) (r : Ram) : Prop where
  ticking : Ticking 9624 n r
  up : r 0x759 = 0
  other : r 0x762 = o
  pole : Untouched r

theorem Clocked.count {o : UInt8} {n : Nat} {r : Ram} (h : Clocked o n r) : 9600 ≤ 24 * Play.count r + n := by
  have := h.ticking.count; omega

theorem Clocked.next {A : Area} (hA : surfaceOk A = true) {o : UInt8} {n : Nat} {c : Plan.Core} (he : Entry A.Between c) (h : Clocked o n c.p.ram)
    (hn : n ≤ 9000) (e6 : ¬ Down c.p.ram) {m : Nat} {c' : Plan.Core} (t : Tick oneOne c m c') (play : c'.p.ram 0x772 = 3) : Clocked o (n + 1) c'.p.ram :=
  ⟨surface_ticking hA he h.ticking t play, surface_up hA he h.ticking.timer (by have := h.count; omega) h.up t play,
    (surface_other hA he h.ticking.timer t play).trans h.other,
    Area.untouched_next (surface_facts hA he.ram.mem).1 he h.pole (fun b => b.elim (surface_facts hA he.ram.mem).2.2 fun b => e6 (.inl b)) t play⟩

/-- Mario has died: the next handler run takes a life. -/
structure Fell (n : Nat) (c : Plan.Core) : Prop where
  entry : Entry near.Between c
  aligned : Aligned c
  engine : c.p.ram 0x0E = 6
  screen : Scroll.screen c.p.ram ≤ 40 + 3 * n

/-- Mario goes into a pipe. -/
structure Piped (n : Nat) (c : Plan.Core) : Prop where
  entry : Entry walk.Between c ∧ Behind walk.listEnd 3069 c.p.ram ∧ Lead 384 c.p.ram ∨ Entry near.Between c
  aligned : Aligned c
  engine : c.p.ram 0x0E = 3
  timer : c.p.ram 0x6DE = 0x30
  screen : Scroll.screen c.p.ram ≤ 40 + 3 * n

section
variable {F : Nat → X → Nat → Prop} {N n : Nat} {c : Plan.Core}

theorem Going.next {A : Area} {s0 top b : Nat} {k : A.Kit s0 top} (K : A.Checks k) (hf : idleFlags A = true) (R : Runner k.lane N F)
    (hN : 40 * 256 + 640 * N + 1024 ≤ 37120 + k.lane * 256) (hn : n < N) (g : Going A F s0 n c) (e6 : ¬ Down c.p.ram)
    (hl : 40 + 3 * n + 3 < 0xFF00) (load : k.watch → Behind A.listEnd b c.p.ram) (lead : k.watch → Lead 384 c.p.ram) (hb : k.watch → b + 3 ≤ top) :
    Safe A.spec c ∧ ∀ m c', Tick A.spec c m c' → m = 1 ∧ Going A F s0 (n + 1) c' ∧ Sinks c'.p.ram ∧ (k.watch → Behind A.listEnd (b + 3) c'.p.ram ∧ Lead 384 c'.p.ram) := by
  obtain ⟨safe, h⟩ := K.frame R hN hn g.entry g.phase e6 (b := b) (l := 40 + 3 * n) ⟨load, lead, g.low, g.high⟩ hb hl
  refine ⟨safe, fun m c' t => ?_⟩
  obtain ⟨m1, e⟩ := h m c' t
  have T := e.ram.2.1.2
  exact ⟨m1, ⟨{ e with ram := e.ram.1 }, e.aligned safe t (flags_a5 hf e.ram.1.mem), e.ram.2.1.1, T.low, by have := T.high; omega⟩, e.ram.2.2,
    fun i => ⟨T.load i, T.lead i⟩⟩

theorem Stage.next (K1 : walk.Checks walkKit) (K2 : near.Checks nearKit) (R : Runner 3155 N F) (hN : N ≤ 1302) (hn : n < N)
    (h : Stage F n c) (e6 : ¬ Down c.p.ram) : Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ (¬ Down c'.p.ram ∧ Stage F (n + 1) c' ∨ Fell (n + 1) c' ∨ Piped (n + 1) c') := by
  rcases h with ⟨g, ld, le⟩ | g
  · have x := g.next K1 walk_flags R (by show _ ≤ 37120 + 3155 * 256; omega) hn e6 (by omega) (fun _ => ld) (fun _ => le) (fun _ => by decide)
    rw [walk_spec] at x
    refine ⟨x.1, fun m c' t => ?_⟩
    obtain ⟨m1, g', sk, l'⟩ := x.2 m c' t
    obtain ⟨ld', le'⟩ := l' trivial
    refine ⟨m1, ?_⟩
    by_cases d : Down c'.p.ram
    · rcases d with d | d
      · exact .inr (.inl ⟨g'.entry.widen walk_near, g'.aligned, d, g'.high⟩)
      · exact .inr (.inr ⟨.inl ⟨g'.entry, ld', le'⟩, g'.aligned, d, sk d, g'.high⟩)
    · refine .inl ⟨d, ?_⟩
      by_cases h8 : ahead c'.p.ram ≤ 3066
      · exact .first g' ⟨ld'.1, h8⟩ le'
      · refine .second ⟨g'.entry.widen walk_near, g'.aligned, g'.phase, ?_, g'.high⟩
        unfold Lead at le'; omega
  · have x := g.next K2 near_flags R (by show _ ≤ 37120 + 3155 * 256; omega) hn e6 (by omega) (b := 0) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    rw [near_spec] at x
    refine ⟨x.1, fun m c' t => ?_⟩
    obtain ⟨m1, g', sk, _⟩ := x.2 m c' t
    refine ⟨m1, ?_⟩
    by_cases d : Down c'.p.ram
    · rcases d with d | d
      · exact .inr (.inl ⟨g'.entry, g'.aligned, d, g'.high⟩)
      · exact .inr (.inr ⟨.inr g'.entry, g'.aligned, d, sk d, g'.high⟩)
    · exact .inl ⟨d, .second g'⟩

/-- In all three cases play goes on, so the game timer has been followed; `k` counts from its start. -/
theorem Stage.clocked (h : Stage F n c) {o : UInt8} {k : Nat} (p : Clocked o k c.p.ram) (hk : k ≤ 9000) (e6 : ¬ Down c.p.ram) {m : Nat} {c' : Plan.Core} (t : Tick oneOne c m c')
    (h' : ¬ Down c'.p.ram ∧ Stage F (n + 1) c' ∨ Fell (n + 1) c' ∨ Piped (n + 1) c') : Clocked o (k + 1) c'.p.ram := by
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

/-- **Play on the surface**, from a start of play at charge `start` or later, for any deadline. A start further in counts as frame `n₀`
of the `N` frames, and as `k₀` frames since the timer showed 400. -/
theorem through_from (K1 : walk.Checks walkKit) (K2 : near.Checks nearKit) (o : UInt8) (T start n₀ k₀ : Nat) (R : Runner 3155 N F) (hN : N ≤ 1302) (h0 : n₀ < N)
    (hk₀ : k₀ ≤ 7000) :
    Leg oneOne T (fun q c => start ≤ q ∧ Stage F n₀ c ∧ ¬ Down c.p.ram ∧ Clocked o k₀ c.p.ram) fun q c => ∃ k, start + k ≤ q ∧ n₀ + k ≤ N ∧
      Clocked o (k₀ + k) c.p.ram ∧ (n₀ + k = N ∧ Stage F N c ∧ ¬ Down c.p.ram ∨ Fell (n₀ + k) c ∨ Piped (n₀ + k) c) := by
  refine Leg.of_inv (fun q c => ∃ k, start + k ≤ q ∧ n₀ + k < N ∧ Stage F (n₀ + k) c ∧ ¬ Down c.p.ram ∧ Clocked o (k₀ + k) c.p.ram)
    (fun q c ⟨h, s, d, p⟩ => ⟨0, by omega, by omega, s, d, p⟩)
    (fun q c _ ⟨n, _, hn, s, d, _⟩ => (s.next K1 K2 R hN hn d).1) fun q c m c' _ ⟨k, hq, hn, s, d, p⟩ t _ => ?_
  obtain ⟨m1, x⟩ := (s.next K1 K2 R hN hn d).2 m c' t
  have p' := s.clocked p (by omega) d t x
  subst m1
  rcases x with ⟨d', s'⟩ | x
  · by_cases e : n₀ + (k + 1) = N
    · exact .inr ⟨k + 1, by omega, by omega, p', .inl ⟨e, e ▸ s', d'⟩⟩
    · exact .inl ⟨k + 1, by omega, by omega, s', d', p'⟩
  · exact .inr ⟨k + 1, by omega, by omega, p', .inr x⟩

/-- The same from a start at which the timer shows 400. -/
theorem through (K1 : walk.Checks walkKit) (K2 : near.Checks nearKit) (o : UInt8) (T start n₀ : Nat) (R : Runner 3155 N F) (hN : N ≤ 1302) (h0 : n₀ < N) :
    Leg oneOne T (fun q c => start ≤ q ∧ Stage F n₀ c ∧ ¬ Down c.p.ram ∧ Clocked o 0 c.p.ram) fun q c => ∃ k, start + k ≤ q ∧ n₀ + k ≤ N ∧
      Clocked o k c.p.ram ∧ (n₀ + k = N ∧ Stage F N c ∧ ¬ Down c.p.ram ∨ Fell (n₀ + k) c ∨ Piped (n₀ + k) c) := by
  simpa only [Nat.zero_add] using through_from K1 K2 o T start n₀ 0 R hN h0 (Nat.zero_le _)
end

#print axioms fast
#print axioms through
end Smb.Level.Surface
