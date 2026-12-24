import Smb.Level.Surface.WideStrides
import Smb.Level.Play.IdleTicks

/-!
# One tick by the pole, from normal control or an interruption

`Roams L U q`: the area `last` and the clock, with the bounds `L` and `U` on what is left of the timer, `$0E` in 8 to `$C`, and `$747` = 0 where `$0E` is 8. Any place and any size.
`Roams.next`: a tick is safe and gives all of it back but the bound on `$0E`, and if he has started down a pipe he is `Sinking`. Besides, from `IdleTicks`:

* `Roams.small`: small Mario in normal control is stopped only by growing or dying, and then `$747` is `$FF`;
* `Roams.still_small`: if he is in normal control again behind the tick, he is still small;
* `Roams.stays`: while he grows or takes a flower, `$747` at `$C9` or more, `$0E` stays and `$747` goes down by at most 1;
* `Roams.dies`: dying he goes on dying, or is down;
* `Roams.idle_ends`: from 9, `$B` or `$C` he does not take hold of the pole. This is not said from `$A`, where it is false: a hurt Mario moves while `$747` is below `$F0`.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface
open Smb.Bound.Sweep (Aligned)
open Smb.Level.Room (Sinking)

variable {L U q n : Nat} {c c' : Plan.Core}

/-- What is known between two ticks, whatever he does. -/
structure Roaming (L U q : Nat) (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  up : c.p.ram 0x759 = 0
  untouched : Untouched c.p.ram
  /-- Normal control comes with `$747` = 0. -/
  free : c.p.ram 0x0E = 8 → c.p.ram 0x747 = 0
  clock : L ≤ left c.p.ram + q
  units : U ≤ left c.p.ram + 24 * q

/-- **Normal control or an interruption.** -/
structure Roams (L U q : Nat) (c : Plan.Core) : Prop extends Roaming L U q c where
  engine : c.p.ram 0x0E ∈ ([8, 9, 0xA, 0xB, 0xC] : List UInt8)

theorem Nearing.roams (h : Nearing q c) : Roams 10000 38793 q c :=
  ⟨⟨h.entry, h.aligned, h.up, h.untouched, fun _ => h.calm.timer, h.clock, h.units⟩, by rw [h.calm.engine]; decide⟩
theorem Roaming.timely (h : Roaming 10000 38793 q c) : Timely q c := ⟨h.entry, h.aligned, h.up, h.untouched, h.clock, h.units⟩

theorem Roaming.hundred (h : Roaming L U q c) (hL : 9600 ≤ L) (hq : q ≤ 1910) : 100 ≤ count c.p.ram := by
  have := clock24' h.untouched
  have := h.clock
  unfold Play.left at this; omega

/-- **One tick, wherever he is.** -/
theorem Roams.next (h : Roams L U q c) (hL : 9600 ≤ L) (hq : q < 1910) : Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Roaming L U (q + 1) c' ∧
    (c'.p.ram 0x0E ∈ ([4, 5, 6, 8, 9, 0xA, 0xB, 0xC] : List UInt8) ∨ c'.p.ram 0x0E = 3 ∧ Sinking c') := by
  have un := h.untouched
  have h100 := h.toRoaming.hundred hL (by omega)
  have en := h.engine
  have e5 : c.p.ram 0x0E ≠ 5 := fun e => by rw [e] at en; exact absurd en (by decide)
  have nb : ¬ Busy c.p.ram := by rintro (e | e) <;> rw [e] at en <;> exact absurd en (by decide)
  have x := roam_frame h.entry (.cons (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at en
    rcases en with e | e | e | e | e <;> simp [VS.mem, e]) (.cons (by simp [VS.mem, un.task]) .nil))
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  obtain ⟨b, sk⟩ := e.ram
  have play := b.mem.base.2.1
  have e' : Entry last.Between c' := { e with ram := b }
  have al' : Aligned c' := e.aligned x.1 t (by simpa [VS.mem] using VS.sub_sound last_flags (b.mem.glob 0x1FD))
  have un' := Area.untouched_next last_fits h.entry un nb t play
  have runs := (Area.clock_runs last_fits h.entry un.timer un.task e5 (tick_of main_spec t) play).2.2.2
  have up' := Area.clock_up last_fits h.entry un.timer un.task e5 (by omega) h.up (tick_of main_spec t) play
  have fr' := Area.wakes last_fits h.entry un.timer.toTimed un.task t play h100 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at en
    rcases en with e | e | e | e | e
    · exact .inl ⟨e, h.free e⟩
    all_goals exact .inr (by rw [e]; decide))
  have a := h.clock
  have b' := h.units
  have T : Roaming L U (q + 1) c' := ⟨e', al', up', un', fr', by unfold Play.left at a ⊢; omega, by unfold Play.left at b' ⊢; omega⟩
  refine ⟨n1, T, ?_⟩
  by_cases e3 : c'.p.ram 0x0E = 3
  · exact .inr ⟨e3, sinking e' sk e3 un' up' (T.hundred hL (by omega))⟩
  · left
    have k := List.all_eq_true.1 last_engine _ (Play.mem_allBytes (c'.p.ram 0x0E))
    simp only [show (gAt last.G 0x0E).mem (c'.p.ram 0x0E) = true from b.mem.glob 0x0E, show (c'.p.ram 0x0E == 3) = false from by simpa using e3, Bool.not_true, Bool.false_or, Bool.or_eq_true,
      beq_iff_eq] at k
    rcases k with (k | k) | k
    · rw [k]; decide
    · rw [k]; decide
    · have k : c'.p.ram 0x0E ∈ ([4, 8, 9, 0xA, 0xB, 0xC] : List UInt8) := by simpa [VS.mem] using k
      exact (by decide : ([4, 8, 9, 0xA, 0xB, 0xC] : List UInt8) ⊆ [4, 5, 6, 8, 9, 0xA, 0xB, 0xC]) k

section
variable (h : Roams L U q c) (hL : 9600 ≤ L) (hq : q < 1910) (t : Tick oneOne c n c')
include h hL hq t

theorem Roams.play : c'.p.ram 0x772 = 3 := ((h.next hL hq).2 n c' t).2.1.entry.ram.mem.base.2.1

/-- **Small Mario** is not stopped, or he grows or dies, and `$747` is `$FF`. -/
theorem Roams.small (e : c.p.ram 0x0E = 8) (s : c.p.ram 0x756 = 0) :
    (c'.p.ram 0x0E ∉ hits ∧ c'.p.ram 0x747 = 0) ∨ ((c'.p.ram 0x0E = 9 ∨ c'.p.ram 0x0E = 0xB) ∧ c'.p.ram 0x747 = 0xFF) :=
  Area.small_hit last_fits h.entry h.untouched.timer.toTimed h.untouched.task t (h.play hL hq t) (h.toRoaming.hundred hL (by omega)) e (h.free e) s
    |>.imp (fun k => ⟨k.1, k.2.1⟩) id

/-- **Small Mario who goes on in normal control is still small.** -/
theorem Roams.still_small (e : c.p.ram 0x0E = 8) (s : c.p.ram 0x756 = 0) (e' : c'.p.ram 0x0E = 8) : c'.p.ram 0x756 = 0 := by
  rcases Area.small_hit last_fits h.entry h.untouched.timer.toTimed h.untouched.task t (h.play hL hq t) (h.toRoaming.hundred hL (by omega)) e (h.free e) s with k | k
  · exact k.2.2
  · rw [e'] at k; exact absurd k.1 (by decide)

/-- **While he grows or takes a flower.** -/
theorem Roams.stays (e : c.p.ram 0x0E = 9 ∨ c.p.ram 0x0E = 0xC) (h7 : 0xC9 ≤ c.p.ram 0x747) :
    c'.p.ram 0x0E = c.p.ram 0x0E ∧ (c.p.ram 0x747).toNat ≤ (c'.p.ram 0x747).toNat + 1 :=
  Area.stays last_fits h.entry h.untouched.timer.toTimed h.untouched.task t (h.play hL hq t) (h.toRoaming.hundred hL (by omega)) e h7

/-- **While he dies.** -/
theorem Roams.dies (e : c.p.ram 0x0E = 0xB) : c'.p.ram 0x0E = 0xB ∨ c'.p.ram 0x0E = 6 :=
  Area.dying last_fits h.entry h.untouched.timer.toTimed h.untouched.task t (h.play hL hq t) e

/-- **An interrupted Mario does not take hold of the pole**, but for a hurt one. -/
theorem Roams.idle_ends (e : c.p.ram 0x0E = 9 ∨ c.p.ram 0x0E = 0xB ∨ c.p.ram 0x0E = 0xC) : c'.p.ram 0x0E ≠ 4 ∧ c'.p.ram 0x0E ≠ 5 := by
  have grown (e : c.p.ram 0x0E = 9 ∨ c.p.ram 0x0E = 0xC) : c'.p.ram 0x0E ≠ 4 ∧ c'.p.ram 0x0E ≠ 5 := by
    have k := (Area.grown last_fits h.entry h.untouched.timer.toTimed h.untouched.task t (h.play hL hq t) e).2
    constructor <;> (intro x; rw [x] at k; exact absurd k (by decide))
  rcases e with e | e | e
  · exact grown (.inl e)
  · rcases h.dies hL hq t e with x | x <;> rw [x] <;> decide
  · exact grown (.inr e)
end

#print axioms Roams.next
#print axioms Roams.small
#print axioms Roams.still_small
#print axioms Roams.stays
#print axioms Roams.dies
#print axioms Roams.idle_ends
end Smb.Level.Surface.Wide
