import Smb.Level.Pipe.GrownFrame
import Smb.Level.Surface.Later
import Smb.Level.Pipe.WideLaunch
import Smb.Level.Pipe.WideStart
import Smb.Level.Pipe.SizeFrame
import Smb.Level.Pipe.SizeWalkHead
import Smb.Level.Pipe.SizeWalkTail
import Smb.Level.Pipe.SizeNearHead
import Smb.Level.Pipe.SizeNearTail
import Smb.Level.Pipe.Earliest
import Smb.Level.Play.ClockPhased
import Smb.Level.Surface.Begin
import Smb.Level.Surface.Pipe
import Smb.Level.Surface.Checked
import Smb.Level.Pipe.Checked
import Smb.Level.Title.Again

/-!
# The phase of `$77F` from the first control to the bonus pipe

`to_pipe`: from the first control of a new game Mario goes into the bonus pipe after 368 or more runs that move `$77F`, whatever is pressed and
however often the game is paused. The bounds on his place (`Far`) are those of `Pipe.Earliest`, but their index counts the runs that are not
paused. A paused run leaves the index and `$77F` as they are. The leg also ends when he is no longer in normal control: hurt, growing or dead.
-/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride
open Smb.Bound.Sweep (Aligned FreshStart Arrived Seed initialLayer PageStart)
open Smb.Bound.Opening33 (X readX)
open Smb.Level.Room (Sinking)

theorem up_one {u v : UInt8} (h : v = u) (h' : v = u + 1) : False := by subst h; revert h'; bv_decide

/-! ## The bounds of the pipe's areas -/

section
variable {F : Nat → X → Nat → Prop} {N n : Nat} {c c' : Plan.Core}

theorem Going.paused {A : Area} {s0 top b : Nat} {k : A.Kit s0 top} (K : A.Checks k) (hf : idleFlags A = true) (_ : k.watch) (R : Runner k.lane N F)
    (hN : 40 * 256 + 640 * N + 1024 ≤ 37120 + k.lane * 256) (hn : n < N) (g : Going A F s0 n c) (e8 : c.p.ram 0x0E = 8) (hl : 40 + 3 * n + 3 < 0xFF00)
    (ld : ahead c.p.ram ≤ b) (hb : b + 3 ≤ top) {m : Nat} (t : Tick A.spec c m c') (nine : c'.p.ram 0x09 = c.p.ram 0x09) :
    Going A F s0 n c' ∧ c'.p.ram 0x0E = 8 ∧ ahead c'.p.ram = ahead c.p.ram := by
  have B := g.phase.inPlay e8
  obtain ⟨safe, h⟩ := K.counted R hN hn g.entry B (b := b) (l := 40 + 3 * n) ⟨fun _ => ⟨g.load.1, ld⟩, fun _ => g.lead, g.low, g.high⟩ (fun _ => hb) hl
  obtain ⟨_, e⟩ := h m c' t
  rcases e.ram.2.1 with s | ⟨⟨up, _⟩, _⟩
  · have q := waiting_quiet s
    have B' := B.still s
    have sc := screen_congr q.load
    exact ⟨⟨{ e with ram := e.ram.1 }, e.aligned safe t (flags_a5 hf e.ram.1.mem), B'.before, g.load.congr q.load, g.lead.congr q.load, by rw [sc]; exact g.low,
      by rw [sc]; exact g.high⟩, B'.engine, ahead_congr q.load⟩
  · exact (up_one nine up).elim

/-- **A paused run leaves the stage as it is.** -/
theorem Stage.paused (K1 : blank.Checks blankKit) (K2 : cap.Checks capKit) (R : Runner 916 N F) (hN : N ≤ 370) (hn : n < N) (h : Stage F n c)
    (e8 : c.p.ram 0x0E = 8) {m : Nat} (t : Tick pipeSpec c m c') (nine : c'.p.ram 0x09 = c.p.ram 0x09) : Stage F n c' := by
  rcases h.2 with ⟨g, ld⟩ | g
  · rw [← blank_spec] at t
    obtain ⟨g', e', a⟩ := g.paused K1 blank_flags trivial R (by show _ ≤ 37120 + 916 * 256; omega) hn e8 (by omega) ld (by decide) t nine
    exact ⟨by rw [e']; decide, .inl ⟨g', by rw [a]; exact ld⟩⟩
  · rw [← cap_spec] at t
    obtain ⟨g', e', _⟩ := g.paused K2 cap_flags trivial R (by show _ ≤ 37120 + 916 * 256; omega) hn e8 (by omega) g.load.2 (by omega) t nine
    exact ⟨by rw [e']; decide, .inr g'⟩
end

/-- What `Before` says of him out of normal control does not depend on `F`, and it holds for every later index. -/
theorem _root_.Smb.Level.Play.Before.halted {F : Nat → X → Nat → Prop} {n k : Nat} {r : Ram} (h : Before F n r) (e8 : r 0x0E ≠ 8) (hk : n ≤ k) : Before never k r := by
  have h : Before never n r := by
    rcases h with h | h | ⟨g, h | h | h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨g, .inl h⟩)
    · exact absurd h.1 e8
    · exact absurd h.1 e8
  have R : Runner 0 k never := ⟨fun _ h _ => h.elim, fun _ h => h.elim, fun h => h.elim⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have go : ∀ i, i ≤ d → Before never (n + i) r := by
    intro i
    induction i with
    | zero => exact fun _ => h
    | succ i ih => exact fun hi => (ih (by omega)).later R (show n + i < n + d by omega)
  exact go d (Nat.le_refl _)

theorem Stage.halted {F : Nat → X → Nat → Prop} {n k : Nat} {c : Plan.Core} (h : Stage F n c) (e8 : c.p.ram 0x0E ≠ 8) (hk : n ≤ k) : Stage never k c := by
  have go {A : Area} {s0 : Nat} (g : Going A F s0 n c) : Going A never s0 k c :=
    ⟨g.entry, g.aligned, g.phase.halted e8 hk, g.load.mono (by omega), g.lead, g.low, Nat.le_trans g.high (by omega)⟩
  exact ⟨h.1, h.2.imp (fun x => ⟨go x.1, x.2⟩) go⟩

/-! ## Sixteen frames behind

`Free` lets him be nowhere near 640 a frame from the start: he is at least 16 frames behind that. So when he is stopped, his index can go back by 16. -/

def Slack (n : Nat) (_ : X) (p : Nat) : Prop := p ≤ 40 * 256 + 640 * n ∧ p + 640 * (351 - n) < 916 * 256

theorem runner351 : Runner 916 351 Slack where
  move hn h p := by
    obtain ⟨d, _, hp, hd⟩ := p.succ
    unfold Slack at *; omega
  short _ h := by unfold Slack at h; omega
  slow h := h.1

theorem _root_.Smb.Level.Play.Calm.slack {n : Nat} {r : Ram} (h : Play.Calm Free n r) (lo : 31 ≤ n) (hi : n < 367) (z : r 0x756 = 0) : Before Slack (n - 16) r := by
  refine .inr (.inr ⟨h.hale, .inr (.inr ⟨h.engine, fun v hv => ?_, h.timer, h.run.elim (·.size) (·.size), z⟩)⟩)
  rcases h.run with b | o
  · have p := b.pot
    unfold Pot at p; unfold Slack; omega
  · have p := o.run v hv
    unfold Free at p; unfold Slack; omega

theorem Stage.slack {n : Nat} {c : Plan.Core} (h : Stage Free n c) (lo : 31 ≤ n) (hi : n < 367) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x756 = 0) :
    Stage Slack (n - 16) c := by
  have go {A : Area} {s0 : Nat} (g : Going A Free s0 n c) : Going A Slack s0 (n - 16) c := by
    have B := (g.phase.inPlay e8).slack lo hi z
    obtain ⟨hale, p⟩ := B.pace_le runner351 (by rintro (e | e) <;> rw [e8] at e <;> cases e) (by rintro ⟨e, _⟩; rw [e8] at e; cases e)
    have w : (Smb.Bound.SpeedLink.hc c.p.ram).L < 0xFF00 :=
      UInt16.lt_iff_toNat_lt.2 (by rw [← screen_L]; have := g.high; exact Nat.lt_of_le_of_lt this (by show 40 + 3 * n < 65280; omega))
    have s := screen_place hale.firm.shown w
    have l := g.lead
    have hs : Scroll.screen c.p.ram ≤ 40 + 3 * (n - 16) := by omega
    exact ⟨g.entry, g.aligned, B, ⟨g.load.1, by unfold Lead at l; omega⟩, l, g.low, hs⟩
  exact ⟨h.1, h.2.imp (fun x => ⟨go x.1, x.2⟩) go⟩

theorem wide_spec : Wide.launchA.spec = pipeSpec := (with_spec Pipe.launchA _).trans launchA_spec

/-- Where he can be after `n` runs that count: too far from the pipe for 367 of them. -/
def Far (n : Nat) (c : Plan.Core) : Prop :=
  (n < 31 ∧ Entry Wide.launchA.Between c ∧ ∃ a, Sky n a c.p.ram) ∨ (31 ≤ n ∧ n < 367 ∧ Stage Free n c) ∨ 367 ≤ n

theorem Stage.far {n : Nat} {c : Plan.Core} (h : Stage Free n c) (hn : 31 ≤ n) : Far n c := by
  by_cases e : n < 367
  · exact .inr (.inl ⟨hn, e, h⟩)
  · exact .inr (.inr (by omega))

/-- **One run.** -/
theorem Far.next (P1 : blank.Checks blankKit) (P2 : cap.Checks capKit) {n m : Nat} {c c' : Plan.Core} (h : Far n c) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x756 = 0) (t : Tick pipeSpec c m c') :
    (c'.p.ram 0x09 = c.p.ram 0x09 → Far n c') ∧ (c'.p.ram 0x09 = c.p.ram 0x09 + 1 → c'.p.ram 0x0E = 8 → Far (n + 1) c') ∧ (c'.p.ram 0x0E = 3 → 367 ≤ n) ∧
      (c'.p.ram 0x0E ≠ 8 → c'.p.ram 0x0E ≠ 6 → n < 367 → 31 ≤ n ∧ Stage never (n - 15) c') := by
  rcases h with ⟨hn, e, a, s⟩ | ⟨lo, hi, s⟩ | h
  · rw [← wide_spec] at t
    obtain ⟨safe, x⟩ := Wide.launch_run e s hn
    obtain ⟨_, e', x⟩ := x m c' t
    refine ⟨fun h9 => ?_, fun h9 _ => ?_, fun h3 => ?_, fun h8 => ?_⟩
    · rcases x with ⟨_, s'⟩ | ⟨h, _⟩
      · exact .inl ⟨hn, e', a, s'⟩
      · exact (up_one h9 h).elim
    · rcases x with ⟨h, _⟩ | ⟨_, a', s'⟩
      · exact (up_one h h9).elim
      · by_cases l : n + 1 < 31
        · exact .inl ⟨l, e', a', s'⟩
        · obtain rfl : n = 30 := by omega
          have o := Wide.launch_out e' s'
          exact (o.stage (o.entry.aligned safe t (flags_a5 blank_flags o.entry.ram.mem))).far (Nat.le_refl _)
    · rcases x with ⟨_, s'⟩ | ⟨_, a', s'⟩ <;> (have := s'.engine; rw [h3] at this; cases this)
    · rcases x with ⟨_, s'⟩ | ⟨_, a', s'⟩ <;> exact absurd s'.engine h8
  · have x := (s.next P1 P2 runner367 (by decide) hi).2 m c' t
    refine ⟨fun h9 => .inr (.inl ⟨lo, hi, s.paused P1 P2 runner367 (by decide) hi e8 t h9⟩), fun _ h8 => ?_, fun h3 => ?_, fun h8 h6 _ => ⟨lo, ?_⟩⟩
    · rcases x.2 with s' | f
      · exact s'.far (by omega)
      · have := f.engine; rw [h8] at this; cases this
    · rcases x.2 with ⟨_, ⟨g, _⟩ | g⟩ | f
      · exact absurd (.inr h3) (up blank_up g.entry.ram.mem (by rw [h3]; decide))
      · exact absurd (.inr h3) (up cap_up g.entry.ram.mem (by rw [h3]; decide))
      · have := f.engine; rw [h3] at this; cases this
    · have y := ((s.slack lo hi e8 z).next P1 P2 runner351 (by decide) (by omega)).2 m c' t
      exact (y.2.resolve_right fun f => h6 f.engine).halted h8 (by omega)
  · exact ⟨fun _ => .inr (.inr h), fun _ _ => .inr (.inr (by omega)), fun _ => h, fun _ _ h' => absurd h (by omega)⟩

end Smb.Level.Pipe

namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride
open Smb.Bound.Sweep (Aligned FreshStart Arrived Seed initialLayer PageStart)
open Smb.Bound.Opening33 (X readX)
open Smb.Level.Room (Sinking)

section
variable {F : Nat → X → Nat → Prop} {N n : Nat} {c c' : Plan.Core}

/-- A run on the surface is paused, and he stays in normal control, or `$09` goes up; and `$747` is 0 if he goes into a pipe. -/
theorem Going.turn {A : Area} {s0 top b : Nat} {k : A.Kit s0 top} (K : A.Checks k) (R : Runner k.lane N F)
    (hN : 40 * 256 + 640 * N + 1024 ≤ 37120 + k.lane * 256) (hn : n < N) (g : Going A F s0 n c) (e8 : c.p.ram 0x0E = 8)
    (hl : 40 + 3 * n + 3 < 0xFF00) (load : k.watch → Behind A.listEnd b c.p.ram) (lead : k.watch → Lead 384 c.p.ram) (hb : k.watch → b + 3 ≤ top)
    {m : Nat} (t : Tick A.spec c m c') :
    c'.p.ram 0x09 = c.p.ram 0x09 ∧ c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x09 = c.p.ram 0x09 + 1 ∧ (c'.p.ram 0x747 = 0 ∨ c'.p.ram 0x0E ≠ 3) := by
  have B := g.phase.inPlay e8
  obtain ⟨_, e⟩ := (K.counted R hN hn g.entry B (b := b) (l := 40 + 3 * n) ⟨load, lead, g.low, g.high⟩ hb hl).2 m c' t
  rcases e.ram.2.1 with s | ⟨h, _⟩
  · exact .inl ⟨(waiting_quiet s).keep _ (by decide), (B.still s).engine⟩
  · exact .inr h

theorem Stage.turn (K1 : walk.Checks walkKit) (K2 : Surface.near.Checks nearKit) (R : Runner 3155 N F) (hN : N ≤ 1302) (hn : n < N) (h : Stage F n c)
    (e8 : c.p.ram 0x0E = 8) {m : Nat} (t : Tick oneOne c m c') :
    c'.p.ram 0x09 = c.p.ram 0x09 ∧ c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x09 = c.p.ram 0x09 + 1 ∧ (c'.p.ram 0x747 = 0 ∨ c'.p.ram 0x0E ≠ 3) := by
  rcases h with ⟨g, ld, le⟩ | g
  · rw [← walk_spec] at t
    exact g.turn K1 R (by show _ ≤ 37120 + 3155 * 256; omega) hn e8 (by omega) (fun _ => ld) (fun _ => le) (fun _ => by decide) t
  · rw [← near_spec] at t
    exact g.turn K2 R (by show _ ≤ 37120 + 3155 * 256; omega) hn e8 (by omega) (b := 0) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) t

theorem Stage.timer (h : Stage F n c) (e8 : c.p.ram 0x0E = 8) : c.p.ram 0x747 = 0 := by
  rcases h with ⟨g, _, _⟩ | g <;> exact (g.phase.inPlay e8).timer
end

section
variable {F : Nat → X → Nat → Prop} {N n : Nat} {c c' : Plan.Core}

/-- **A run in normal control keeps his size and the player's number**, and `$756` is 0 as long as he does not grow or die. -/
theorem Stage.size (S1 : walk.SizeChecks walkKit) (S2 : Surface.near.SizeChecks nearKit) (K1 : walk.Checks walkKit) (K2 : Surface.near.Checks nearKit)
    (R : Runner 3155 N F) (hN : N ≤ 1302) (hn : n < N) (h : Stage F n c) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x756 = 0) {m : Nat} (t : Tick oneOne c m c') :
    c'.p.ram 0x753 = c.p.ram 0x753 ∧ c'.p.ram 0x754 = c.p.ram 0x754 ∧ (c'.p.ram 0x756 = 0 ∨ c'.p.ram 0x0E ∈ [6, 9, 0xB]) := by
  rcases h with ⟨g, ld, le⟩ | g
  · rw [← walk_spec] at t
    exact S1.frame K1 R (by show _ ≤ 37120 + 3155 * 256; omega) hn g.entry (g.phase.inPlay e8) z (b := 3066) (l := 40 + 3 * n)
      ⟨fun _ => ld, fun _ => le, g.low, g.high⟩ (fun _ => by decide) (by omega) t
  · rw [← near_spec] at t
    exact S2.frame K2 R (by show _ ≤ 37120 + 3155 * 256; omega) hn g.entry (g.phase.inPlay e8) z (b := 0) (l := 40 + 3 * n)
      ⟨fun i => i.elim, fun i => i.elim, g.low, g.high⟩ (fun i => i.elim) (by omega) t

/-- What stops him in normal control with `$756` = 0. -/
theorem Stage.begun (K1 : walk.Checks walkKit) (K2 : Surface.near.Checks nearKit) (R : Runner 3155 N F) (hN : N ≤ 1302) (hn : n < N) (h : Stage F n c)
    (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x756 = 0) {m : Nat} (t : Tick oneOne c m c') : Begun c'.p.ram := by
  rcases h with ⟨g, ld, le⟩ | g
  · rw [← walk_spec] at t
    exact K1.grows R (by show _ ≤ 37120 + 3155 * 256; omega) hn g.entry (g.phase.inPlay e8) z (b := 3066) (l := 40 + 3 * n)
      ⟨fun _ => ld, fun _ => le, g.low, g.high⟩ (fun _ => by decide) (by omega) t
  · rw [← near_spec] at t
    exact K2.grows R (by show _ ≤ 37120 + 3155 * 256; omega) hn g.entry (g.phase.inPlay e8) z (b := 0) (l := 40 + 3 * n)
      ⟨fun i => i.elim, fun i => i.elim, g.low, g.high⟩ (fun i => i.elim) (by omega) t

theorem Stage.before (h : Stage F n c) : Before F n c.p.ram := by rcases h with ⟨g, _, _⟩ | g <;> exact g.phase
end

/-- What a run from a stage leads to (`Stage.next`). -/
def GoesOn (n : Nat) (c : Plan.Core) : Prop := ¬ Down c.p.ram ∧ Stage Fast n c ∨ Fell n c ∨ Piped n c

theorem GoesOn.play {n : Nat} {c : Plan.Core} (h : GoesOn n c) : c.p.ram 0x772 = 3 := by
  rcases h with ⟨_, ⟨g, _, _⟩ | g⟩ | g | g
  · exact g.entry.ram.mem.base.2.1
  · exact g.entry.ram.mem.base.2.1
  · exact g.entry.ram.mem.base.2.1
  · rcases g.entry with e | e
    · exact e.1.ram.mem.base.2.1
    · exact e.ram.mem.base.2.1

/-- **What a run in normal control does to `$77F`.** -/
theorem Stage.phase {n k q : Nat} {o : UInt8} {c c' : Plan.Core} (h : Stage Fast n c) (e8 : c.p.ram 0x0E = 8) (p : Clocked o k c.p.ram) {N E : Nat}
    (ph : Phased N E q c.p.ram) {m : Nat} (t : Tick oneOne c m c') (play : c'.p.ram 0x772 = 3) :
    Phased (N + 1) E (q + 1) c'.p.ram ∨ c'.p.ram 0x09 = c.p.ram 0x09 ∧ Phased N E (q + 1) c'.p.ram := by
  have he : Entry Surface.near.Between c := by
    rcases h with ⟨g, _, _⟩ | g
    · exact g.entry.widen walk_near
    · exact g.entry
  have f := surface_facts near_surface he.ram.mem
  rcases (Area.clock_phase f.1 he p.ticking.timer.toTimed f.2.1 f.2.2 ph.small (tick_of main_spec t) play).2 with a | ⟨a, b⟩ | ⟨_, _, two⟩
  · exact .inl (ph.moved a 0)
  · exact .inr ⟨b, (ph.stayed a 1).mono (Nat.le_refl _) (by omega)⟩
  · rw [h.timer e8] at two; exact absurd two (by decide)

theorem tick_pipe {c c' : Plan.Core} {n : Nat} (t : Tick oneOne c n c') : Tick Pipe.pipeSpec c n c' := by
  obtain ⟨δ, i, t, k, e, done, clean, rest⟩ := t
  exact ⟨δ, i, t, k, e, done, Title.clean_weaken (fun _ h => h) clean, rest⟩

private theorem no_half : (gAt Pipe.blank.G 0x762).sub (.set [0]) = true := by native_decide

theorem fresh_page {c : Plan.Core} (h : FreshStart c) : PageStart 0 c := by
  have m := (Pipe.Restart.going h.start.restart).1.entry.ram.mem
  exact .of_zero h.start.restart h.start.layout (by simpa [VS.mem] using VS.sub_sound no_half (m.glob 0x762))

private theorem wide_sizes : ((gAt Pipe.Wide.launchA.G 0x753).sub (.set [0]) && (gAt Pipe.Wide.launchA.G 0x754).sub (.set [1]) &&
    (gAt Pipe.Wide.launchA.G 0x756).sub (.set [0])) = true := by native_decide

/-- He is small and the first player is on. -/
def Little (r : Ram) : Prop := r 0x754 = 1 ∧ r 0x756 = 0 ∧ r 0x753 = 0

theorem little_start {c : Plan.Core} (e : Entry Pipe.Wide.launchA.Between c) : Little c.p.ram := by
  have h := wide_sizes
  simp only [Bool.and_eq_true] at h
  have m := e.ram.mem
  exact ⟨by simpa [VS.mem] using VS.sub_sound h.1.2 (m.glob 0x754), by simpa [VS.mem] using VS.sub_sound h.2 (m.glob 0x756),
    by simpa [VS.mem] using VS.sub_sound h.1.1 (m.glob 0x753)⟩

/-- He is in the pipe, small, after at least 368 runs from the first control that moved `$77F`. -/
def Entered (q : Nat) (c : Plan.Core) : Prop :=
  531 ≤ q ∧ Sinking c ∧ c.p.ram 0x747 = 0 ∧ Phased 514 17 q c.p.ram ∧ Little c.p.ram ∧ ∃ k, 163 + k ≤ q ∧ Clocked 0 k c.p.ram

/-- He is hurt, grows or is dead, `k` frames after the first control: the state in which `through_from` can go on. For the first 367 frames he is
also in a stage of the pipe's legs, with an index 16 behind, so `Pipe.through` can go on. If he is not dead, he has just begun to grow or to die. -/
def Interrupted (q : Nat) (c : Plan.Core) : Prop :=
  c.p.ram 0x0E ≠ 8 ∧ ∃ k, 163 + k ≤ q ∧ k ≤ 1261 ∧ Clocked 0 k c.p.ram ∧ (¬ Down c.p.ram ∧ Stage Fast k c ∨ Fell k c) ∧
    (k ≤ 367 → 31 < k ∧ Pipe.Stage never (k - 16) c ∨ Fell k c) ∧ (Fell k c ∨ Grows 255 c.p.ram)

/-- 1261 frames are over and he is on the surface. -/
def Lasted (q : Nat) (c : Plan.Core) : Prop := 1424 ≤ q ∧ Stage Fast 1261 c ∧ ¬ Down c.p.ram ∧ Clocked 0 1261 c.p.ram

theorem to_pipe_of (P1 : Pipe.blank.Checks Pipe.blankKit) (P2 : Pipe.cap.Checks Pipe.capKit) (K1 : walk.Checks walkKit) (K2 : Surface.near.Checks nearKit)
    (S1 : walk.SizeChecks walkKit) (S2 : Surface.near.SizeChecks nearKit) (T : Nat) :
    Leg oneOne T (Arrived 163 fun c => FreshStart c ∧ Pipe.Wide.Landed c) fun q c => Entered q c ∨ Interrupted q c ∨ Lasted q c := by
  refine Leg.of_inv (fun q c => ∃ k n, 163 + k ≤ q ∧ k < 1261 ∧ Stage Fast k c ∧ c.p.ram 0x0E = 8 ∧ Clocked 0 k c.p.ram ∧ Pipe.Far n c ∧ Phased (146 + n) 17 q c.p.ram ∧
      n ≤ k ∧ Little c.p.ram)
    (fun q c ⟨lo, f, e, one⟩ => ?_) (fun q c _ ⟨k, n, _, hk, s, e8, _⟩ => ?_) fun q c m c' _ ⟨k, n, hq, hk, s, e8, p, far, ph, nk, li⟩ t _ => ?_
  · obtain ⟨s, _, p⟩ := (fresh_page f).surface (.inl rfl)
    exact ⟨0, 0, lo, by decide, s, f.landing.controls.2.2, p, .inl ⟨by decide, e, 0, f.sky e⟩, Title.phased_one lo one, Nat.le_refl _, little_start e⟩
  · exact (s.next K1 K2 fast (by decide) hk (by rintro (e | e) <;> rw [e8] at e <;> cases e)).1
  have d : ¬ Down c.p.ram := by rintro (e | e) <;> rw [e8] at e <;> cases e
  obtain ⟨rfl, x⟩ := (s.next K1 K2 fast (by decide) hk d).2 m c' t
  have p' := s.clocked p (by omega) d t x
  have turn := s.turn K1 K2 fast (by decide) hk e8 t
  obtain ⟨f1, f2, f3, f4⟩ := far.next P1 P2 e8 li.2.1 (tick_pipe t)
  have ph' := s.phase e8 p ph t (GoesOn.play x)
  obtain ⟨z3, z4, z6⟩ := s.size S1 S2 K1 K2 fast (by decide) hk e8 li.2.1 t
  have li' (h : c'.p.ram 0x0E ∉ [6, 9, 0xB]) : Little c'.p.ram := ⟨z4.trans li.1, z6.resolve_right h, z3.trans li.2.2⟩
  by_cases e3 : c'.p.ram 0x0E = 3
  · -- into the pipe
    rcases turn with ⟨_, h⟩ | ⟨h9, z⟩
    · rw [e3] at h; cases h
    have l := f3 e3
    have ph' : Phased 514 17 (q + 1) c'.p.ram := by
      rcases ph' with h | ⟨h, _⟩
      · exact h.mono (by omega) (Nat.le_refl _)
      · exact (Pipe.up_one h h9).elim
    refine .inr (.inl ⟨?_, ?_, z.resolve_right (fun h => h e3), ph', li' (by rw [e3]; decide), k + 1, by omega, p'⟩)
    · obtain ⟨i, h1, h2, _⟩ := ph'; omega
    · rcases x with ⟨h, _⟩ | h | h
      · exact absurd (.inr e3) h
      · have := h.engine; rw [e3] at this; cases this
      · exact h.sinking p' (by omega)
  have y : ¬ Down c'.p.ram ∧ Stage Fast (k + 1) c' ∨ Fell (k + 1) c' := by
    rcases x with h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd h.engine e3
  by_cases e8' : c'.p.ram 0x0E = 8
  · have s' : ¬ Down c'.p.ram ∧ Stage Fast (k + 1) c' := y.resolve_right fun f => by have := f.engine; rw [e8'] at this; cases this
    by_cases last : k + 1 = 1261
    · exact .inr (.inr (.inr ⟨by omega, last ▸ s'.2, s'.1, last ▸ p'⟩))
    refine .inl ?_
    rcases turn with ⟨h9, _⟩ | ⟨h9, _⟩
    · exact ⟨k + 1, n, by omega, by omega, s'.2, e8', p', f1 h9, ph'.elim (fun h => h.mono (by omega) (Nat.le_refl _)) (·.2), by omega, li' (by rw [e8']; decide)⟩
    · exact ⟨k + 1, n + 1, by omega, by omega, s'.2, e8', p', f2 h9 e8', ph'.resolve_right fun h => Pipe.up_one h.1 h9, by omega, li' (by rw [e8']; decide)⟩
  · refine .inr (.inr (.inl ⟨e8', k + 1, by omega, by omega, p', y, fun h => ?_,
      y.symm.imp id fun h => (s.begun K1 K2 fast (by decide) hk e8 li.2.1 t).grows h.2.before h.1 e8'⟩))
    by_cases e6 : c'.p.ram 0x0E = 6
    · exact .inr (y.resolve_left fun h => h.1 (.inl e6))
    · have ⟨lo, h⟩ := f4 e8' e6 (by omega)
      exact .inl ⟨by omega, h.halted e8' (by omega)⟩

theorem walk_sizes : walk.SizeChecks walkKit := ⟨walk_sizeStart, walk_sizeGate, walk_sizeKeeps, walk_sizeHead, walk_sizeTail⟩
theorem near_sizes : Surface.near.SizeChecks nearKit := ⟨near_sizeStart, near_sizeGate, near_sizeKeeps, near_sizeHead, near_sizeTail⟩

/-- **From the seeds of a new game to the bonus pipe, with the phase.** -/
theorem to_pipe (T : Nat) : Leg oneOne T (Seed initialLayer) fun q c => Entered q c ∨ Interrupted q c ∨ Lasted q c :=
  ((Pipe.Wide.first_control T).mono (fun _ _ h => h) fun _ _ _ h => .inl h).comp
    (to_pipe_of Pipe.blank_checks Pipe.cap_checks walk_checks near_checks walk_sizes near_sizes T)

#print axioms to_pipe_of
#print axioms to_pipe
end Smb.Level.Surface
