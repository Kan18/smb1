import Smb.Level.Surface.Begin
import Smb.Level.Surface.Pipe
import Smb.Level.Surface.Fell
import Smb.Level.Surface.Over
import Smb.Level.Surface.LastLeg
import Smb.Level.Pipe.Earliest
import Smb.Level.Title.Again

/-!
# Every way through 1-1 before the flagpole goes through the bonus pipe

`surface_route`: from boot, before charge 1910, the level is not left unless Mario has gone into the bonus pipe, at charge 531 or later.

The nodes are the starts of play at the start of the level (`page`) and at the halfway page (`half`), a death (`dead`), the end of a
game (`over`) and play that has lasted so long that the ending cannot come in time (`last`). A second start may be at the halfway page,
and only a death at charge 577 or later leads to one, so its play starts at charge 732 or later.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level
open Smb.Bound.Sweep (Aligned PageStart HalfRestart Landing Fresh)
open Smb.Level.Room (Sinking descent)

/-- Play that has lasted too long: the ending takes more than the frames that are left. -/
structure Late (q : Nat) (c : Plan.Core) : Prop where
  entry : Entry near.Between c
  aligned : Aligned c
  pole : Untouched c.p.ram
  up : c.p.ram 0x759 = 0
  still : ¬ Down c.p.ram
  time : 1770 ≤ q + count c.p.ram
  /-- The timer does not run out before charge 1910. -/
  clock : 9600 ≤ left c.p.ram + q

inductive Node
  | boot | page | page5 | half | dead | over | last

def nodes : Node → Cls
  | .boot => fun q c => q = 0 ∧ Boot.Start c
  | .page => fun q c => 163 ≤ q ∧ PageStart 0 c
  | .page5 => fun q c => 732 ≤ q ∧ PageStart 5 c
  | .half => fun q c => 732 ≤ q ∧ HalfRestart c
  | .dead => fun q c => 163 ≤ q ∧ Fallen c ∧ (c.p.ram 0x762 = 0 ∧ c.p.ram 0x71A < 5 ∨ 577 ≤ q)
  | .over => fun q c => 163 ≤ q ∧ ∃ v p, (v = 0 ∨ v = 5 ∧ 577 ≤ q) ∧ (p = 0 ∨ p = 1) ∧ Finished v p c
  | .last => fun q c => 1424 ≤ q ∧ Late q c

/-- He is on his way down the bonus pipe. -/
def Bonus : Cls := fun q c => 531 ≤ q ∧ Sinking c

/-- The same with what is left on the game timer: at least 9787 less the charge, or it is late. -/
structure Sunk (q : Nat) (c : Plan.Core) : Prop where
  bonus : Bonus q c
  timer : Timer c.p.ram
  clock : 9787 ≤ left c.p.ram + q ∨ 1228 ≤ q ∧ 9600 ≤ left c.p.ram + q

def Onward (q : Nat) (c : Plan.Core) : Prop := (∃ i, nodes i q c) ∨ Sunk q c

/-- Play that has lasted too long goes on to the end, or Mario dies or goes into a pipe. -/
theorem from_late : Leg oneOne 1910 Late fun q c => Fallen c ∨ Sinking c ∧ Untouched c.p.ram ∧ 9600 ≤ left c.p.ram + q :=
  last_leg.mono (fun _ _ h => ⟨h.entry, h.aligned, h.pole, h.up, h.still, h.time, h.clock⟩) fun _ _ _ h => h.imp (fun p => ⟨p.entry, p.aligned, p.engine, p.up⟩) id

/-! ## The end of play on the surface -/

/-- Mario dies `n` frames after the start of a stage that began at charge `start`: page 5 is far. -/
theorem Fell.fallen {n : Nat} {c : Plan.Core} (h : Fell n c) (up : c.p.ram 0x759 = 0) : Fallen c := ⟨h.entry.widen near_last_area, h.aligned, h.engine, up⟩

theorem Stage.near {F} {n : Nat} {c : Plan.Core} (h : Stage F n c) : Entry near.Between c ∧ Aligned c := by
  rcases h with ⟨g, _, _⟩ | g
  · exact ⟨g.entry.widen walk_near, g.aligned⟩
  · exact ⟨g.entry, g.aligned⟩

theorem descent_level : descent.world = 0 ∧ descent.level = 0 := by native_decide
theorem descent_engine : (gAt descent.G 0x0E).sub (.set [3]) = true := by native_decide
theorem sinking_engine {c : Plan.Core} (h : Sinking c) : c.p.ram 0x0E = 3 := by
  simpa [VS.mem] using VS.sub_sound descent_engine (h.entry.ram.mem.glob 0x0E)

theorem screen_page {r : Ram} (h : Scroll.screen r < 1280) : r 0x71A < 5 := by
  unfold Scroll.screen at h
  rw [UInt8.lt_iff_toNat_lt]
  show (r 0x71A).toNat < 5
  omega

/-! ## The legs -/

/-- A leg whose start asks for a path from boot may give it at its end too. -/
theorem _root_.Smb.Level.Leg.with_boot {S : Spec} {T : Nat} {A E : Cls} (h : Leg S T (fun q c => A q c ∧ FromBoot S q c) E) :
    Leg S T (fun q c => A q c ∧ FromBoot S q c) fun q c => E q c ∧ FromBoot S q c :=
  h.booted.mono (fun _ _ h => ⟨h, h.2⟩) fun _ _ _ h => h

section
variable (P1 : Pipe.blank.Checks Pipe.blankKit) (P2 : Pipe.cap.Checks Pipe.capKit)
include P1 P2

/-- He goes into the pipe: on a path from boot that is at charge 531 or later. -/
theorem bonus {q : Nat} {c : Plan.Core} (h : Sinking c) (b : FromBoot oneOne q c) : Bonus q c := by
  obtain ⟨b1, b2, b3, b4⟩ := h.entry.ram.mem.base
  exact ⟨Pipe.entry_late P1 P2 b ⟨b1, b2, b3.trans descent_level.1, b4.trans descent_level.2⟩ (sinking_engine h), h⟩

variable (K1 : walk.Checks walkKit) (K2 : near.Checks nearKit)
include K1 K2

/-- Play from a start of the level. At frame 414 the screen can be at page 5. -/
theorem from_page {o : UInt8} {start : Nat} (h : o = 0 ∧ 163 ≤ start ∨ 732 ≤ start) (ho : o = 0 ∨ o = 5) :
    Leg oneOne 1910 (fun q c => (start ≤ q ∧ PageStart o c) ∧ FromBoot oneOne q c) fun q c => Onward q c := by
  refine ((through K1 K2 o 1910 start 0 fast (by decide) (by decide)).booted.mono (fun q c h => ⟨⟨h.1.1, h.1.2.surface ho⟩, h.2⟩) ?_)
  rintro q c _ ⟨⟨k, hq, hk, p, x⟩, b⟩
  have hc := p.count
  rcases x with ⟨e, s, d⟩ | f | f
  · exact .inl ⟨.last, by omega, s.near.1, s.near.2, p.pole, p.up, d, by omega, by have := p.ticking.left; omega⟩
  · refine .inl ⟨.dead, by omega, f.fallen p.up, ?_⟩
    have := f.screen
    by_cases e : 577 ≤ q
    · exact .inr e
    · exact .inl ⟨p.other.trans (h.resolve_right (by omega)).1, screen_page (by omega)⟩
  · exact .inr ⟨bonus P1 P2 (f.sinking p (by omega)) b, p.ticking.timer, .inl (by have := p.ticking.left; omega)⟩

theorem from_half : Leg oneOne 1910 (fun q c => (732 ≤ q ∧ HalfRestart c) ∧ FromBoot oneOne q c) fun q c => Onward q c := by
  intro q₀ c₀ a
  refine ((through K1 K2 (c₀.p.ram 0x762) 1910 732 513 halfway (by decide) (by decide)).booted.mono
    (A' := fun q c => (732 ≤ q ∧ HalfRestart c ∧ c.p.ram 0x762 = c₀.p.ram 0x762) ∧ FromBoot oneOne q c)
    (fun q c h => ⟨⟨h.1.1, by have := h.1.2.1.surface; rwa [h.1.2.2] at this⟩, h.2⟩) ?_) q₀ c₀ ⟨⟨a.1.1, a.1.2, rfl⟩, a.2⟩
  rintro q c _ ⟨⟨k, hq, hk, p, x⟩, b⟩
  have hc := p.count
  rcases x with ⟨e, s, d⟩ | f | f
  · exact .inl ⟨.last, by omega, s.near.1, s.near.2, p.pole, p.up, d, by omega, by have := p.ticking.left; omega⟩
  · exact .inl ⟨.dead, by omega, f.fallen p.up, .inr (by omega)⟩
  · exact .inr ⟨bonus P1 P2 (f.sinking p (by omega)) b, p.ticking.timer, .inl (by have := p.ticking.left; omega)⟩
end

/-! ## Boot, a death, the end of a game -/

private theorem blank_half : (gAt Pipe.blank.G 0x762).sub (.set [0]) = true := by native_decide

theorem start_page {c : Plan.Core} (h : Title.Start c) : PageStart 0 c := by
  have m := (Pipe.Restart.going h.restart).1.entry.ram.mem
  exact .of_zero h.restart h.layout (by simpa [VS.mem] using VS.sub_sound blank_half (m.glob 0x762))

theorem from_boot : Leg oneOne 1910 (nodes .boot) fun q c => ∃ i, nodes i q c :=
  (Title.before_start_level 1910).mono (fun q c h => by obtain ⟨rfl, h⟩ := h; exact Smb.Bound.Sweep.boot_seed h)
    fun q c _ h => ⟨.page, h.1, start_page h.2.start⟩

theorem from_dead : Leg oneOne 1910 (nodes .dead) fun q c => ∃ i, nodes i q c := by
  rintro q₀ c₀ ⟨hq, f, h | h⟩
  · refine (fell_leg_early 1910 163).mono (A' := fun q c => 163 ≤ q ∧ Fallen c ∧ c.p.ram 0x762 = 0 ∧ c.p.ram 0x71A < 5) (fun _ _ h => h)
      (fun q c _ h => ?_) q₀ c₀ ⟨hq, f, h⟩
    rcases h with ⟨h, s⟩ | ⟨h, p, hp, s⟩
    · exact ⟨.page, by omega, s⟩
    · exact ⟨.over, by omega, 0, p, .inl rfl, hp, s⟩
  · refine (fell_leg 1910 577).mono (A' := fun q c => 577 ≤ q ∧ Fallen c) (fun _ _ h => h) (fun q c _ h => ?_) q₀ c₀ ⟨h, f⟩
    rcases h with ⟨h, s | s | s⟩ | ⟨h, v, p, hv, hp, s⟩
    · exact ⟨.page, by omega, s⟩
    · exact ⟨.page5, by omega, s⟩
    · exact ⟨.half, by omega, s⟩
    · exact ⟨.over, by omega, v, p, hv.imp id fun e => ⟨e, by omega⟩, hp, s⟩

theorem from_over : Leg oneOne 1910 (nodes .over) fun q c => ∃ i, nodes i q c := by
  rintro q₀ c₀ ⟨hq, v, p, hv, hp, s⟩
  rcases hv with rfl | ⟨rfl, h⟩
  · exact (over_zero hp 163).mono (A' := fun q c => 163 ≤ q ∧ Finished 0 p c) (fun _ _ h => h) (fun q c _ h => ⟨.page, h⟩) q₀ c₀ ⟨hq, s⟩
  · refine (over_leg hp 577).mono (A' := fun q c => 577 ≤ q ∧ Finished 5 p c) (fun _ _ h => h) (fun q c _ h => ?_) q₀ c₀ ⟨h, s⟩
    rcases h with ⟨h, s | s | s⟩
    · exact ⟨.page, by omega, s⟩
    · exact ⟨.page5, by omega, s⟩
    · exact ⟨.half, by omega, s⟩

/-! ## The route -/

/-- The charge only grows along a leg. -/
theorem _root_.Smb.Level.Leg.since {S : Spec} {T start : Nat} {A E : Cls} (h : Leg S T A E) :
    Leg S T (fun q c => start ≤ q ∧ A q c) fun q c => start ≤ q ∧ E q c := by
  intro q₀ c₀ ⟨a, b⟩ q c path hq hn
  have lift : ∀ {q c}, Until S (fun q c => start ≤ q ∧ E q c) q₀ c₀ q c → Until S E q₀ c₀ q c := by
    intro q c path
    induction path with
    | start => exact .start
    | tick p ne t ih => exact .tick ih (ne.imp id fun ne e => ne ⟨Nat.le_trans a p.le, e⟩) t
  exact h q₀ c₀ b q c (lift path) hq (hn.imp id fun ne e => ne ⟨Nat.le_trans a path.le, e⟩)

/-- **Before charge 1910 the level is left only through the bonus pipe**: from boot, every handler run is safe and stays in 1-1 until
Mario goes into the pipe, at charge 531 or later. -/
theorem surface_route (P1 : Pipe.blank.Checks Pipe.blankKit) (P2 : Pipe.cap.Checks Pipe.capKit) (K1 : walk.Checks walkKit)
    (K2 : near.Checks nearKit) : Leg oneOne 1910 (fun q c => q = 0 ∧ Boot.Start c) fun q c => Bonus q c ∧ FromBoot oneOne q c := by
  have g : Leg oneOne 1910 (fun q c => ∃ i, nodes i q c ∧ FromBoot oneOne q c) fun q c => Bonus q c ∧ FromBoot oneOne q c := by
    refine leg_of_graph fun i => ?_
    have out {q : Nat} {c : Plan.Core} (h : Onward q c ∧ FromBoot oneOne q c) :
        (∃ j, nodes j q c ∧ FromBoot oneOne q c) ∨ Bonus q c ∧ FromBoot oneOne q c :=
      h.1.imp (fun ⟨j, hj⟩ => ⟨j, hj, h.2⟩) fun e => ⟨e.bonus, h.2⟩
    cases i with
    | boot => exact from_boot.booted.mono (fun _ _ h => h) fun _ _ _ h => out ⟨.inl h.1, h.2⟩
    | dead => exact from_dead.booted.mono (fun _ _ h => h) fun _ _ _ h => out ⟨.inl h.1, h.2⟩
    | over => exact from_over.booted.mono (fun _ _ h => h) fun _ _ _ h => out ⟨.inl h.1, h.2⟩
    | page => exact (from_page P1 P2 K1 K2 (.inl ⟨rfl, Nat.le_refl _⟩) (.inl rfl)).with_boot.mono (fun _ _ h => h) fun _ _ _ => out
    | page5 => exact (from_page P1 P2 K1 K2 (.inr (Nat.le_refl _)) (.inr rfl)).with_boot.mono (fun _ _ h => h) fun _ _ _ => out
    | half => exact (from_half P1 P2 K1 K2).with_boot.mono (fun _ _ h => h) fun _ _ _ => out
    | last =>
      refine (from_late.since (start := 1424)).booted.mono (fun _ _ h => h) fun q c _ h => out ⟨?_, h.2⟩
      rcases h.1.2 with f | f
      · exact .inl ⟨.dead, by have := h.1.1; omega, f, .inr (by have := h.1.1; omega)⟩
      · exact .inr ⟨bonus P1 P2 f.1 h.2, f.2.1.timer, .inr ⟨by have := h.1.1; omega, f.2.2⟩⟩
  exact g.mono (fun q c h => ⟨.boot, h, by obtain ⟨rfl, h⟩ := h; exact .start h⟩) fun _ _ _ h => h

#print axioms surface_route
end Smb.Level.Surface
