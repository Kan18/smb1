import Smb.Level.Surface.CommonStruck
import Smb.Level.Surface.CommonClass
import Smb.Level.Surface.PerchState
import Smb.Level.Surface.PrizeLate

/-!
# `Sick`: who has been hit, for `Common.Missing`

`Sick Hts B n q c` is one of the three modes of a hurt Mario (`CommonHurt.lean`, `CommonStruck.lean`). `Sick.does` is `Missing.sick`; `Sick.goes_on` and `Sick.heals` are `Missing.heals`.

What is asked for by name:

* `Heights Hts B Ok`: his heights while he is hurt, and `Ok`, what it asks of the map, from `Set`.
* `Waking`: from the heights in front of the last frame to the ones of `Path` behind it. **It has a second way out**, `Primed`: a jump that he started on the floor while the picture shrank can be waiting still when control is
  back, with `$1D` = 1 on the floor (`Waits`). `Steer.Rove`, and so `Path`, is false there (`Leapt.not_path`). That is a mode of its own, `Leapt`: the `Leap` of `Missing`.
* `Unprized`: no power-up touches him in the last frame (`unprized`: from `Deep` and `NoUp`, `PrizeLate.lean`).

Proved, not asked for: no enemy hits him in the last frame, as `$79E` is still 8; the stomps' count, the screen, `$57` against the wall, `$723`, and that he is left of the pole.
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Level.Surface.Soon
open Smb.Bound.Opening33 (readX)

variable {n q m B : Nat} {c c' : Plan.Core} {Hts : Nat → Ram → Prop} {Set : Smb.Level.Cls} {Ok : Ram → Prop}

/-- **He has been hit**, and control is not back. -/
def Sick (Hts : Nat → Ram → Prop) (B n q : Nat) (c : Plan.Core) : Prop := Struck Hts B n q c ∨ Ached Hts B n q c ∨ Healing Hts B n q c

/-- `Missing.sick`. -/
theorem Sick.does (h : Sick Hts B n q c) : c.p.ram 0x0E = 0xA := by rcases h with h | h | h <;> exact h.task

/-- The heights behind the last frame, as `Path` asks for them. `Aloft` is proved (`Steer.wake_sound`), and `High` is a part of `Arc`. -/
structure Woken (n : Nat) (r : Ram) : Prop where
  rove : Steer.Rove r
  arc : Arcs.Arc n r
  pulled : Steer.Pulled r
  coming : 770432 ≤ placeR r → Steer.Jumped r → Steer.Coming r
  drift : Steer.Fresh r → Arcs.Drifting n r

/-- **A jump waits.** He is on the screen, left of pixel 3040. -/
structure Waits (r : Ram) : Prop where
  primed : Primed r
  one : r 0xB5 = 1
  /-- His speed cells are those of play. -/
  sane : Round.Sane (readX r)
  left : placeR r < 778240

/-- **Asked for by name**: his heights behind the last frame (`raised_waking`). -/
def Waking (Hts : Nat → Ram → Prop) (B : Nat) (Set : Smb.Level.Cls) : Prop :=
  ∀ {n q : Nat} {c c' : Plan.Core}, q < 1416 → Set q c → Healing Hts B n q c → Tick oneOne c 1 c' → Bare (n + 1) (q + 1) c' → Drift c.p.ram c'.p.ram → Steer.Tossed c.p.ram c'.p.ram → Falling.Sound c'.p.ram →
    (∀ i ∈ Wake.leapC, c'.p.ram i = c.p.ram i) → placeR c'.p.ram ≤ B → Woken (n + 1) c'.p.ram ∨ Waits c'.p.ram

/-- **Asked for by name**: no power-up in the last frame (`opened_no_up`). -/
def Unprized (Hts : Nat → Ram → Prop) (B : Nat) (Set : Smb.Level.Cls) : Prop :=
  ∀ {n q : Nat} {c c' : Plan.Core}, q < 1416 → Set q c → Healing Hts B n q c → Tick oneOne c 1 c' → c'.p.ram 0x0E ≠ 9 ∧ c'.p.ram 0x0E ≠ 0xC

/-- It holds if no power-up is there already; the lower row of the floor has none (`Deep`, from `Opened`). -/
theorem unprized (D : ∀ {r}, Opened r → Deep r) (K : ∀ {q c}, Set q c → Play.Prize.NoUp c.p.ram) : Unprized Hts B Set := fun {n q c c'} hq s h t => by
  have x := (opened_no_up last_fits h.entry h.untouched.timer.toTimed h.untouched.task (h.hundred (by omega)) (.inr (.inr (.inl h.task))) h.laid.opened (D h.laid.opened) (K s) 1 c' t).2 (.inr h.task)
  constructor <;> intro e <;> rcases x (by simp [Hits.Out, Hits.outV, VS.mem, e]) with k | k <;> rw [e] at k <;> exact absurd k (by decide)

/-- **Control is back, and a jump from the floor is waiting**: all of `Path` but the heights. -/
structure Leapt (n q : Nat) (c : Plan.Core) : Prop extends Bare n q c where
  sound : Falling.Sound c.p.ram
  jump : Waits c.p.ram
  shoved : Steer.Shoved c.p.ram
  lock : c.p.ram 0x723 = 0

/-- **A tick while he is hurt.** `B` is left of pixel 3130, which is enough for whoever is hit left of pixel 3032. -/
theorem Sick.goes_on (G : Heights Hts B Ok) (O : ∀ {q c}, Set q c → Ok c.p.ram) (W : Waking Hts B Set) (P : Unprized Hts B Set) (hB : B < 801280) (hq : q < 1416) (s : Set q c) (h : Sick Hts B n q c) (t : Tick oneOne c 1 c') :
    Dying c' ∨ Path (n + 1) (q + 1) c' ∨ Sick Hts B (n + 1) (q + 1) c' ∨ Leapt (n + 1) (q + 1) c' := by
  rcases h with h | h | h
  · cases ((h.tick G (by omega)).2 1 c' t).2 with
    | on h => exact .inr (.inr (.inl (.inl h)))
    | runs h => exact .inr (.inr (.inl (.inr (.inl h))))
    | dying h => exact .inl h
  · cases ((h.tick G (by omega) (by show _ < 806912 + 640; omega) (O s)).2 1 c' t).2 with
    | on h => exact .inr (.inr (.inl (.inr (.inl h))))
    | last h => exact .inr (.inr (.inl (.inr (.inr h))))
    | dying h => exact .inl h
  · cases ((h.tick G (by omega)).2 1 c' t).2 with
    | paused h => exact .inr (.inr (.inl (.inr (.inr h))))
    | dying h => exact .inl h
    | grows _ d => exact absurd d (by have := P hq s h t; exact fun k => k.elim this.1 this.2)
    | free b S T lock K D leap =>
      have near : placeR c'.p.ram ≤ B := by
        have a := b.placed.1
        have p := D.pace
        have := h.reach
        omega
      have left : placeR c'.p.ram < 801280 := by omega
      rcases W hq s h t b D T S leap near with w | w
      · exact .inr (.inl ⟨⟨b.him S.aloft w.rove w.arc.high, S.play, S.quiet⟩, w.arc, w.pulled, w.coming, w.drift, ahead_far (Int.lt_trans left (by decide)), K.shoved h.shoved, by omega, lock⟩)
      · exact .inr (.inr (.inr ⟨b, S, w, K.shoved h.shoved, lock⟩))

/-- **`Missing.heals`.** -/
theorem Sick.heals (G : Heights Hts B Ok) (O : ∀ {q c}, Set q c → Ok c.p.ram) (W : Waking Hts B Set) (P : Unprized Hts B Set) (hB : B < 801280) :
    ∀ {n q c c'}, q < 1416 → Set q c → Sick Hts B n q c → Tick oneOne c 1 c' → Dying c' ∨ ∃ n', Path n' (q + 1) c' ∨ Sick Hts B n' (q + 1) c' ∨ Leapt n' (q + 1) c' := by
  intro n q c c' hq s h t
  rcases h.goes_on G O W P hB hq s t with x | x | x | x
  · exact .inl x
  · exact .inr ⟨_, .inl x⟩
  · exact .inr ⟨_, .inr (.inl x)⟩
  · exact .inr ⟨_, .inr (.inr x)⟩

/-- **`Missing.waits`.** -/
theorem Leapt.waits (h : Leapt n q c) : c.p.ram 0x0E = 8 ∧ placeR c.p.ram < 801280 := ⟨h.sound.play.mode, Int.lt_trans h.jump.left (by decide)⟩

/-- `Path` is false in `Leapt`, whatever its counts. -/
theorem Leapt.not_path {n' q' : Nat} (h : Leapt n q c) : ¬ Path n' q' c := fun p => by
  have g := (p.rove.grounded h.jump.one).air (by rw [h.jump.primed.up]; decide)
  rw [h.jump.primed.word] at g
  exact absurd g (by decide)

#print axioms Sick.does
#print axioms unprized
#print axioms Leapt.not_path
#print axioms Sick.goes_on
#print axioms Sick.heals
end Smb.Level.Surface.Common
