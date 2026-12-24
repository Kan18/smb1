import Smb.Level.Pipe.BlankKit
import Smb.Level.Pipe.CapKit
import Smb.Level.Pipe.Spec
import Smb.Level.Play.Frame
import Smb.Level.Play.Switch
import Smb.Level.Aligned

/-!
# Play at the start of 1-1 up to a death, whatever happens to Mario

`through`: from a state `Stage F 0`, for `N` frames, every handler run goes well and no pipe is entered, until Mario has died
(`Fell`: `PlayerLoseLife` runs next). Growing, the fire flower and injuries are all inside. `F` is what is known of him while
he has been in normal control from the start; it has to keep him short of pixel 916 (`Runner`).

There are two stages, one after the other. In neither does a frame get to `$DEFA`, where the entry into a pipe starts: it is
no stop of either area, so the checks of their frames fail if one did.

* `blank`, while the level loader is at most 812 pixels in: it has not drawn the pipe's top, column 51, and there is no
  `$10` or `$11` in the block buffer, so there is nothing to stand on.
* `cap`, from there on: `$10` can be in `$649` only and `$11` in `$64A` only. The loader is at most 384 pixels ahead of the
  screen, so the screen is 429 pixels in or more, and with Mario short of pixel 916 his right foot is not on `$64A`.
-/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride
open Smb.Bound.Sweep (Aligned)
open Smb.Bound.Opening33 (X readX)

theorem spec_pipe {A : Area} (hw : A.world = 0) (hl : A.level = 0) (he : A.ev = [3]) : A.spec = pipeSpec := by
  cases A
  simp only at hw hl he
  subst hw hl he
  unfold Area.spec pipeSpec
  congr 1
  funext r
  have e : ([3] : List UInt8).contains (r 0x0E) = (r 0x0E == 3) := by simp only [List.contains_cons, List.contains_nil, Bool.or_false]
  simp only [Area.evOut, leftRam, pipeRam, e]

theorem blank_spec : blank.spec = pipeSpec := spec_pipe (by native_decide) (by native_decide) (by native_decide)
theorem cap_spec : cap.spec = pipeSpec := spec_pipe (by native_decide) (by native_decide) (by native_decide)

theorem blank_cap : blank.widensTo cap = true := by native_decide
theorem blank_end : blank.listEnd = 0x62 := by native_decide
theorem cap_end : cap.listEnd = 0x62 := by native_decide

/-- The area knows the flags of the idle loop. -/
def idleFlags (A : Area) : Bool := (gAt A.G 0x1FD).sub (.set [0xA5])
theorem flags_a5 {A : Area} (h : idleFlags A = true) {r : Ram} (m : A.Mem r) : r 0x1FD = 0xA5 := by
  simpa [VS.mem] using VS.sub_sound h (m.glob 0x1FD)
theorem blank_flags : idleFlags blank = true := by native_decide
theorem cap_flags : idleFlags cap = true := by native_decide

/-- `$0E` is not 3: he is in no pipe. -/
def stays (A : Area) : Bool := !(gAt A.G 0x0E).mem 3
theorem up {A : Area} (h : stays A = true) {r : Ram} (m : A.Mem r) (e6 : r 0x0E ≠ 6) : ¬ Down r := by
  rintro (e | e)
  · exact e6 e
  · have g := m.glob 0x0E
    rw [e] at g
    simp [stays, g] at h
theorem blank_up : stays blank = true := by native_decide
theorem cap_up : stays cap = true := by native_decide

/-- Frame `n` of play begins, in the area `A` and with the screen `s0` pixels in or more. -/
structure Going (A : Area) (F : Nat → X → Nat → Prop) (s0 n : Nat) (c : Plan.Core) : Prop where
  entry : Entry A.Between c
  aligned : Aligned c
  phase : Before F n c.p.ram
  load : Behind A.listEnd (424 + 3 * n) c.p.ram
  lead : Lead 384 c.p.ram
  low : s0 ≤ Scroll.screen c.p.ram
  high : Scroll.screen c.p.ram ≤ 40 + 3 * n

section
variable {A : Area} {s0 top : Nat} {k : A.Kit s0 top} {F : Nat → X → Nat → Prop} {N n b : Nat} {c : Plan.Core}

theorem Going.next (K : A.Checks k) (hf : idleFlags A = true) (kw : k.watch) (R : Runner k.lane N F) (hN : 40 * 256 + 640 * N + 1024 ≤ 37120 + k.lane * 256) (hn : n < N) (g : Going A F s0 n c)
    (e6 : ¬ Down c.p.ram) (hl : 40 + 3 * n + 3 < 0xFF00) (ld : ahead c.p.ram ≤ b) (hb : b + 3 ≤ top) :
    Safe A.spec c ∧ ∀ m c', Tick A.spec c m c' → m = 1 ∧ Going A F s0 (n + 1) c' ∧ ahead c'.p.ram ≤ b + 3 := by
  obtain ⟨safe, h⟩ := K.frame R hN hn g.entry g.phase e6 (b := b) (l := 40 + 3 * n) ⟨fun _ => ⟨g.load.1, ld⟩, fun _ => g.lead, g.low, g.high⟩ (fun _ => hb) hl
  refine ⟨safe, fun m c' t => ?_⟩
  obtain ⟨m1, e⟩ := h m c' t
  have T := e.ram.2.1.2
  refine ⟨m1, ⟨{ e with ram := e.ram.1 }, e.aligned safe t (flags_a5 hf e.ram.1.mem), e.ram.2.1.1, ⟨(T.load kw).1, ?_⟩, T.lead kw, T.low, ?_⟩, (T.load kw).2⟩
  · have := T.lead kw; have := T.high; unfold Lead at *; omega
  · have := T.high; omega
end

/-- Play goes on: the first stage, or the second. -/
def Stage (F : Nat → X → Nat → Prop) : Cls := fun n c =>
  c.p.ram 0x0E ≠ 6 ∧ ((Going blank F 0 n c ∧ ahead c.p.ram ≤ 812) ∨ Going cap F 429 n c)

/-- Mario has died: the next handler run takes a life. -/
structure Fell (n : Nat) (c : Plan.Core) : Prop where
  entry : Entry cap.Between c
  aligned : Aligned c
  engine : c.p.ram 0x0E = 6
  screen : Scroll.screen c.p.ram ≤ 40 + 3 * n

variable {F : Nat → X → Nat → Prop} {N : Nat}

theorem Stage.next (K1 : blank.Checks blankKit) (K2 : cap.Checks capKit) (R : Runner 916 N F) (hN : N ≤ 370) {n : Nat} (hn : n < N) {c : Plan.Core}
    (h : Stage F n c) : Safe pipeSpec c ∧ ∀ m c', Tick pipeSpec c m c' → m = 1 ∧ (Stage F (n + 1) c' ∨ Fell (n + 1) c') := by
  obtain ⟨e6, ⟨g, ld⟩ | g⟩ := h
  · have x := g.next K1 blank_flags trivial R (by show _ ≤ 37120 + 916 * 256; omega) hn (up blank_up g.entry.ram.mem e6) (by omega) ld (by decide)
    rw [blank_spec] at x
    refine ⟨x.1, fun m c' t => ?_⟩
    obtain ⟨m1, g', ld'⟩ := x.2 m c' t
    refine ⟨m1, ?_⟩
    by_cases h6 : c'.p.ram 0x0E = 6
    · exact .inr ⟨g'.entry.widen blank_cap, g'.aligned, h6, g'.high⟩
    by_cases h8 : ahead c'.p.ram ≤ 812
    · exact .inl ⟨h6, .inl ⟨g', h8⟩⟩
    · refine .inl ⟨h6, .inr ⟨g'.entry.widen blank_cap, g'.aligned, g'.phase, by rw [cap_end, ← blank_end]; exact g'.load, g'.lead, ?_, g'.high⟩⟩
      have := g'.lead; unfold Lead at this; omega
  · have x := g.next K2 cap_flags trivial R (by show _ ≤ 37120 + 916 * 256; omega) hn (up cap_up g.entry.ram.mem e6) (by omega) g.load.2 (by omega)
    rw [cap_spec] at x
    refine ⟨x.1, fun m c' t => ?_⟩
    obtain ⟨m1, g', _⟩ := x.2 m c' t
    refine ⟨m1, ?_⟩
    by_cases h6 : c'.p.ram 0x0E = 6
    · exact .inr ⟨g'.entry, g'.aligned, h6, g'.high⟩
    · exact .inl ⟨h6, .inr g'⟩

/-- **`N` frames of play, until he dies.** -/
theorem through (K1 : blank.Checks blankKit) (K2 : cap.Checks capKit) (R : Runner 916 N F) (hN : N ≤ 370) : Leg pipeSpec N (Stage F) Fell :=
  Leg.of_inv (Stage F) (fun _ _ h => h) (fun _ _ hq h => (h.next K1 K2 R hN hq).1) fun q c n c' hq h t _ => by
    obtain ⟨rfl, x⟩ := (h.next K1 K2 R hN hq).2 n c' t
    exact x

/-! ## What is known of him in normal control -/

/-- From rest: 366 frames. -/
theorem runner366 : Runner 916 366 Pace366 := ⟨fun hn h p => h.move p hn, fun hn h => h.short hn, fun h => h.1⟩

/-- At most 640 a frame, and slow enough at the start: 367 frames. -/
def Free (n : Nat) (_ : X) (p : Nat) : Prop := p ≤ 40 * 256 + 640 * n ∧ p + 640 * (367 - n) < 916 * 256

theorem runner367 : Runner 916 367 Free where
  move hn h p := by
    obtain ⟨d, _, hp, hd⟩ := p.succ
    unfold Free at *; omega
  short _ h := by unfold Free at h; omega
  slow h := h.1

#print axioms through
end Smb.Level.Pipe
