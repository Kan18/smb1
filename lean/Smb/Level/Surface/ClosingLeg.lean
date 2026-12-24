import Smb.Level.Surface.LastLeg

/-!
# `last_leg` for any invariant of the ending

`closing_leg`: from late play to a death or into the bonus pipe, up to a deadline `T`, if the invariant `I` lasts until `T` (`Bides`). `Ending` is one with 1910;
one that knows the phase of `$77F` can have a later deadline from the same start.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play
open Smb.Bound.Sweep (Aligned)
open Smb.Level.Room (Sinking Entered startCells coinSet)

/-- Play at the end of the level, `q` frames in. -/
structure ClosingOf (L : Nat) (I : Nat → Plan.Core → Prop) (q : Nat) (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  up : c.p.ram 0x759 = 0
  still : c.p.ram 0x0E ≠ 3 ∧ c.p.ram 0x0E ≠ 6
  ending : I q c
  /-- Known until he has arrived at the foot of the pole. -/
  clock : ¬ Busy c.p.ram → Untouched c.p.ram ∧ L ≤ Play.left c.p.ram + q

/-- What `ClosingOf` needs of the invariant: a run keeps it or leaves the level, up to the deadline. -/
structure Bides (T : Nat) (I : Nat → Plan.Core → Prop) : Prop where
  entry : ∀ {q c}, I q c → Entry passing.Between c
  task : ∀ {q c}, I q c → c.p.ram 0x746 ∈ ([0, 1, 2, 3, 4] : List UInt8)
  next : ∀ {q c}, q < T → I q c → Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ ((q + 1 < T → I (q + 1) c') ∧ Entry passing.Between c' ∨ Entry passing.Off c')

theorem ClosingOf.next {T q L : Nat} (hL : 9600 ≤ L) {I : Nat → Plan.Core → Prop} (B : Bides T I) (hT : T ≤ 1910) {c : Plan.Core} (hq : q + 1 < T) (h : ClosingOf L I q c) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ (ClosingOf L I (q + 1) c' ∨ Perished c' ∨ Sinking c' ∧ Untouched c'.p.ram ∧ L ≤ Play.left c'.p.ram + (q + 1)) := by
  obtain ⟨he, al, up, ⟨ne3, ne6⟩, E, clk⟩ := h
  have ends {c' : Plan.Core} {n : Nat} (t : Tick oneOne c n c') (play : c'.p.ram 0x772 = 3) : I (q + 1) c' := by
    obtain ⟨_, ⟨k, _⟩ | o⟩ := (B.next (by omega) E).2 n c' t
    · exact k hq
    · exact (o.ram.task_ne play).elim
  have a5 {r : Ram} (m : last.Mem r) : r 0x1FD = 0xA5 := by simpa [VS.mem] using VS.sub_sound last_flags (m.glob 0x1FD)
  by_cases e5 : c.p.ram 0x0E = 5
  · have coins : Fit slotCells c.p.ram := fun d hd => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
      exact slotBound_mem.2 ((clock_mem (passing_mem.1 (B.entry E).ram.mem)).slots a ha)
    have x := walk_frame he (.cons (by simp [VS.mem, e5]) (.append coins (.cons (by simpa [VS.mem] using B.task E) .nil)))
    refine ⟨x.1, fun n c' t => ?_⟩
    obtain ⟨n1, e⟩ := x.2 n c' t
    obtain ⟨b, busy, u⟩ := e.ram
    have e' : Entry last.Between c' := { e with ram := b }
    have al' : Aligned c' := e.aligned x.1 t (a5 b.mem)
    refine ⟨n1, ?_⟩
    by_cases e6 : c'.p.ram 0x0E = 6
    · exact .inr (.inl ⟨e', al', e6, u.trans up⟩)
    · have e5' : c'.p.ram 0x0E = 5 := busy.resolve_right e6
      exact .inl ⟨e', al', u.trans up, ⟨by rw [e5']; decide, e6⟩, ends t b.mem.base.2.1, fun n => absurd busy n⟩
  · have nb : ¬ Busy c.p.ram := fun b => b.elim e5 ne6
    obtain ⟨un, lf⟩ := clk nb
    have g : (VS.set [4, 8, 9, 0xA, 0xB, 0xC]).mem (c.p.ram 0x0E) = true := by
      simpa [he.ram.mem.glob 0x0E, ne3, e5, ne6] using List.all_eq_true.1 last_engine _ (Play.mem_allBytes (c.p.ram 0x0E))
    have x := roam_frame he (.cons g (.cons (by simp [VS.mem, un.task]) .nil))
    refine ⟨x.1, fun n c' t => ?_⟩
    obtain ⟨n1, e⟩ := x.2 n c' t
    obtain ⟨b, sk⟩ := e.ram
    have play := b.mem.base.2.1
    have e' : Entry last.Between c' := { e with ram := b }
    have al' : Aligned c' := e.aligned x.1 t (a5 b.mem)
    have small {r : Ram} (h : r 0x787 ≤ 0x18) : (r 0x787).toNat ≤ 24 := UInt8.le_iff_toNat_le.1 h
    have un' := Area.untouched_next last_fits he un nb t play
    have runs := (Area.clock_runs last_fits he un.timer un.task e5 (tick_of main_spec t) play).2.2.2
    have up' := Area.clock_up last_fits he un.timer un.task e5 (by have := small un.timer.clock; unfold Play.left at lf; omega) up (tick_of main_spec t) play
    have lf' : L ≤ Play.left c'.p.ram + (q + 1) := by unfold Play.left at lf ⊢; omega
    refine ⟨n1, ?_⟩
    by_cases e6 : c'.p.ram 0x0E = 6
    · exact .inr (.inl ⟨e', al', e6, up'⟩)
    by_cases e3 : c'.p.ram 0x0E = 3
    · exact .inr (.inr ⟨sinking e' sk e3 un' up' (by have := small un'.timer.clock; unfold Play.left at lf'; omega), un', lf'⟩)
    · exact .inl ⟨e', al', up', ⟨e3, e6⟩, ends t play, fun _ => ⟨un', lf'⟩⟩

/-- **`last_leg` for another invariant of the ending.** -/
theorem closing_leg {T L : Nat} (hL : 9600 ≤ L) {I : Nat → Plan.Core → Prop} (B : Bides T I) (hT : T ≤ 1910) :
    Leg oneOne T (fun q c => Entry near.Between c ∧ Aligned c ∧ Untouched c.p.ram ∧ c.p.ram 0x759 = 0 ∧ ¬ Down c.p.ram ∧ I q c ∧
      L ≤ Play.left c.p.ram + q) (fun q c => Perished c ∨ Sinking c ∧ Untouched c.p.ram ∧ L ≤ Play.left c.p.ram + q) := by
  refine Leg.of_inv (ClosingOf L I) (fun q c ⟨he, al, un, up, st, i, ck⟩ => ?_) (fun q c hq h => (B.next hq h.ending).1) fun q c n c' hq h t hT' => ?_
  · exact ⟨he.widen near_last_area, al, up, ⟨fun e => st (.inr e), fun e => st (.inl e)⟩, i, fun _ => ⟨un, ck⟩⟩
  · obtain rfl : n = 1 := ((B.next hq h.ending).2 n c' t).1
    exact ((h.next hL B hT hT').2 1 c' t).2

/-- `last_leg`'s own invariant is one. -/
theorem ending_bides : Bides 1910 Ending where
  entry h := h.entry
  task h := stage_task h.stage
  next hq h := ⟨(ending_checked.next hq h).1, fun n c' t => by
    obtain ⟨a, x⟩ := (ending_checked.next hq h).2 n c' t
    exact ⟨a, x⟩⟩

#print axioms closing_leg
end Smb.Level.Surface
