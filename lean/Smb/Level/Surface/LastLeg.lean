import Smb.Level.Surface.LastFrame
import Smb.Level.Surface.Timer
import Smb.Level.Room.Descent
import Smb.Level.Room.DescentStart
import Smb.Level.Play.Ending

/-!
# Play that lasts to the end of the level, or a death, or the bonus pipe

`Late q c`'s facts are those of `Surface/Route.lean`: play on the surface, `q` frames in, with too much on the game timer for the level
to end before frame 1910. **`last_leg`**: from there the level is not left before frame 1910, and play goes on until Mario has died
(`Perished`) or has started down the bonus pipe (`Sinking`). He may touch the flagpole and walk to the castle on the way, so the
state of the death fits `last`, not always `near`; with `$746` = 0 and `$1D` at most 2 it fits `near` (`Perished.near`).
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play
open Smb.Bound.Sweep (Aligned)
open Smb.Level.Room (Sinking Entered startCells coinSet)

/-- Play at the end of the level in which the next handler run takes a life, and the time is not up. -/
structure Perished (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  engine : c.p.ram 0x0E = 6
  up : c.p.ram 0x759 = 0

/-! ## From `last` back to `near` -/

/-- `last` says as much as `near`, but for `$0E`, `$1D` and `$746`. -/
def lastNear : Bool :=
  near.world == last.world && near.level == last.level && decide (near.G.size ≤ 0x800) &&
    (List.range 0x800).all (fun n => n == 0x0E || n == 0x1D || n == 0x746 || (gAt last.G n.toUInt16).sub (gAt near.G n.toUInt16)) &&
    (gAt near.G 0x1D == .set [0, 1, 2]) && (gAt near.G 0x746 == .set [0]) &&
    (List.range near.rels.size).all fun n => (List.range last.rels.size).any fun m => tieSub last.rels[m]! near.rels[n]!
theorem last_near : lastNear = true := by native_decide

theorem near_but {r : Ram} (m : last.Mem r) (h1 : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2) (h2 : r 0x746 = 0) :
    near.Base r ∧ (∀ a, a ≠ 0x0E → (gAt near.G a).mem (r a) = true) ∧ ∀ n, n < near.rels.size → RelOk near.rels[n]! r := by
  have h := last_near
  simp only [lastNear, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hw, hl⟩, hs⟩, hg⟩, g1⟩, g2⟩, hr⟩ := h
  have g1 := vs_eq _ _ g1
  have g2 := vs_eq _ _ g2
  refine ⟨?_, fun a ne => ?_, fun n hn => ?_⟩
  · obtain ⟨b1, b2, b3, b4⟩ := m.base
    exact ⟨b1, b2, b3.trans hw.symm, b4.trans hl.symm⟩
  · by_cases ha : a < 0x800
    · have k := hg a.toNat (UInt16.lt_iff_toNat_lt.1 ha)
      rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at k
      rcases k with ((k | k) | k) | k
      · exact absurd (UInt16.toNat_inj.1 k) ne
      · obtain rfl : a = 0x1D := UInt16.toNat_inj.1 k
        rw [g1]; simpa [VS.mem] using h1
      · obtain rfl : a = 0x746 := UInt16.toNat_inj.1 k
        rw [g2]; simpa [VS.mem] using h2
      · exact VS.sub_sound k (m.glob a)
    · rw [gAt_out hs ha]; rfl
  · obtain ⟨k, hk, ht⟩ := hr n hn
    exact relOk_widen ht (m.rel k hk)

theorem near_dead : (gAt near.G 0x0E).mem 6 = true := by native_decide

/-- A death before the flagpole is touched. -/
theorem Perished.near {c : Plan.Core} (h : Perished c) (h1 : c.p.ram 0x1D = 0 ∨ c.p.ram 0x1D = 1 ∨ c.p.ram 0x1D = 2) (h2 : c.p.ram 0x746 = 0) :
    Entry near.Between c := by
  obtain ⟨b, g, l⟩ := near_but h.entry.ram.mem h1 h2
  refine { h.entry with ram := ⟨⟨b, fun a => ?_, l⟩, h.entry.ram.two, h.entry.ram.decimal⟩ }
  by_cases e : a = 0x0E
  · rw [e, h.engine]; exact near_dead
  · exact g a e

/-! ## Down the pipe -/

theorem last_pointer : ([(0x750, VS.set [0xC2]), (0x751, .set [0]), (0x760, .set [0])] : Cells).all (fun d => (gAt last.G d.1).sub d.2) = true := by
  native_decide

theorem coin_low {u : UInt8} (h : u < 0x30) : coinSet.mem u = true := slotBound_mem.2 h

theorem sinking {c : Plan.Core} (e : Entry last.Between c) (s : Sunken c.p.ram) (e3 : c.p.ram 0x0E = 3) (u : Untouched c.p.ram)
    (up : c.p.ram 0x759 = 0) (hc : 100 ≤ count c.p.ram) : Sinking c := by
  obtain ⟨s1, s2⟩ := s e3
  obtain ⟨b, g, l⟩ := near_but e.ram.mem s2 u.task
  have p := List.all_eq_true.1 last_pointer
  have at_ {a : UInt16} {v : VS} (h : (a, v) ∈ ([(0x750, VS.set [0xC2]), (0x751, .set [0]), (0x760, .set [0])] : Cells)) : v.mem (c.p.ram a) = true :=
    VS.sub_sound (p _ h) (e.ram.mem.glob a)
  have d := u.timer.digits
  have hund : (VS.set [1, 2, 3, 4, 5, 6, 7, 8, 9]).mem (c.p.ram 0x7F8) = true := by
    have h1 := d.hundreds
    have h0 : c.p.ram 0x7F8 ≠ 0 := by
      intro z
      have h2 := UInt8.le_iff_toNat_le.1 d.tens
      have h3 := UInt8.le_iff_toNat_le.1 d.ones
      simp only [count, z, show (0 : UInt8).toNat = 0 from rfl, show (9 : UInt8).toNat = 9 from rfl] at hc h2 h3
      omega
    have k : (allBytes.all fun u => !decide (u ≤ 9) || u == 0 || (VS.set [1, 2, 3, 4, 5, 6, 7, 8, 9]).mem u) = true := by native_decide
    simpa [h1, h0] using List.all_eq_true.1 k _ (Play.mem_allBytes (c.p.ram 0x7F8))
  have low (a : UInt16) (ha : a ∈ slots) : coinSet.mem (c.p.ram a) = true := coin_low (u.timer.slots a ha)
  refine ⟨{ e with ram := Entered.between Room.near_starts ⟨b, e3, g, l, e.ram.two, e.ram.decimal⟩ s1 fun d hd => ?_ }, s1⟩
  simp only [startCells, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact at_ (by simp)
  · exact at_ (by simp)
  · simp [VS.mem, up]
  · exact at_ (by simp)
  · exact hund
  · exact low _ (by simp [slots])
  · exact low _ (by simp [slots])
  · exact low _ (by simp [slots])

/-! ## The leg -/

theorem last_fits : last.fitsClock = true := by native_decide
theorem last_flags : (gAt last.G 0x1FD).sub (.set [0xA5]) = true := by native_decide
theorem last_engine : (allBytes.all fun u => !(gAt last.G 0x0E).mem u || u == 3 || u == 5 || u == 6 || (VS.set [4, 8, 9, 0xA, 0xB, 0xC]).mem u) = true := by
  native_decide

theorem stage_task {q : Nat} {r : Ram} (s : Play.Stage q r) : r 0x746 ∈ ([0, 1, 2, 3, 4] : List UInt8) := by
  have w {C : Cells} {S : List UInt8} (h : Fit (C ++ [(0x746, .set S)]) r) (hS : ∀ u ∈ S, u ∈ ([0, 1, 2, 3, 4] : List UInt8)) :
      r 0x746 ∈ ([0, 1, 2, 3, 4] : List UInt8) := hS _ (by simpa [VS.mem] using h.right _ (List.mem_singleton.2 rfl))
  have b {k : Slot} {d : EndKind} {S : List UInt8} (h : Fit (before k d S) r) (hS : ∀ u ∈ S, u ∈ ([0, 1, 2, 3, 4] : List UInt8)) :
      r 0x746 ∈ ([0, 1, 2, 3, 4] : List UInt8) := hS _ (tail_of_before h).2.2.2.2.1
  rcases s with h | h | h | ⟨k, h, _⟩ | ⟨k, h, _⟩ | ⟨k, h, _, _⟩ | ⟨k, h, _, _, _⟩ | ⟨k, h, _, _⟩
  · exact w h.left (by decide)
  · exact w h.left (by decide)
  · exact w h.left (by decide)
  all_goals exact b h (by decide)

/-- Play at the end of the level, `q` frames in. -/
structure Closing (q : Nat) (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  up : c.p.ram 0x759 = 0
  still : c.p.ram 0x0E ≠ 3 ∧ c.p.ram 0x0E ≠ 6
  ending : Ending q c
  /-- Known until he has arrived at the foot of the pole. -/
  clock : ¬ Busy c.p.ram → Untouched c.p.ram ∧ 9600 ≤ Play.left c.p.ram + q

theorem Closing.next {q : Nat} {c : Plan.Core} (hq : q + 1 < 1910) (h : Closing q c) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ (Closing (q + 1) c' ∨ Perished c' ∨ Sinking c' ∧ Untouched c'.p.ram ∧ 9600 ≤ Play.left c'.p.ram + (q + 1)) := by
  obtain ⟨he, al, up, ⟨ne3, ne6⟩, E, clk⟩ := h
  have ends {c' : Plan.Core} {n : Nat} (t : Tick oneOne c n c') (play : c'.p.ram 0x772 = 3) : Ending (q + 1) c' := by
    obtain ⟨_, ⟨k, _⟩ | o⟩ := (ending_checked.next (by omega) E).2 n c' t
    · exact k hq
    · exact (o.ram.task_ne play).elim
  have a5 {r : Ram} (m : last.Mem r) : r 0x1FD = 0xA5 := by simpa [VS.mem] using VS.sub_sound last_flags (m.glob 0x1FD)
  by_cases e5 : c.p.ram 0x0E = 5
  · have coins : Fit slotCells c.p.ram := fun d hd => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
      exact slotBound_mem.2 ((clock_mem (passing_mem.1 E.entry.ram.mem)).slots a ha)
    have x := walk_frame he (.cons (by simp [VS.mem, e5]) (.append coins (.cons (by simpa [VS.mem] using stage_task E.stage) .nil)))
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
    have lf' : 9600 ≤ Play.left c'.p.ram + (q + 1) := by unfold Play.left at lf ⊢; omega
    refine ⟨n1, ?_⟩
    by_cases e6 : c'.p.ram 0x0E = 6
    · exact .inr (.inl ⟨e', al', e6, up'⟩)
    by_cases e3 : c'.p.ram 0x0E = 3
    · exact .inr (.inr ⟨sinking e' sk e3 un' up' (by have := small un'.timer.clock; unfold Play.left at lf'; omega), un', lf'⟩)
    · exact .inl ⟨e', al', up', ⟨e3, e6⟩, ends t play, fun _ => ⟨un', lf'⟩⟩

/-- **From late play to a death or into the bonus pipe.** The start is `Late` of `Surface/Route.lean`, field by field. -/
theorem last_leg : Leg oneOne 1910 (fun q c => Entry near.Between c ∧ Aligned c ∧ Untouched c.p.ram ∧ c.p.ram 0x759 = 0 ∧ ¬ Down c.p.ram ∧
    1770 ≤ q + count c.p.ram ∧ 9600 ≤ Play.left c.p.ram + q) (fun q c => Perished c ∨ Sinking c ∧ Untouched c.p.ram ∧ 9600 ≤ Play.left c.p.ram + q) := by
  refine Leg.of_inv Closing (fun q c ⟨he, al, un, up, st, tm, ck⟩ => ?_) (fun q c hq h => ?_) fun q c n c' hq h t hT => ?_
  · exact ⟨he.widen near_last_area, al, up, ⟨fun e => st (.inr e), fun e => st (.inl e)⟩,
      ⟨Area.ending_entry near_fits he un.timer.toTimed, fun _ => un.timer.clock, tm, un.stage q⟩, fun _ => ⟨un, ck⟩⟩
  · exact (ending_checked.next hq h.ending).1
  · obtain rfl : n = 1 := ((ending_checked.next hq h.ending).2 n c' t).1
    exact ((h.next hT).2 1 c' t).2

#print axioms last_leg
end Smb.Level.Surface
