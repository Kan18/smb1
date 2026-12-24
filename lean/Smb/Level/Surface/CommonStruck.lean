import Smb.Level.Surface.CommonHurt
import Smb.Level.Play.AcheLies
import Smb.Level.Surface.PerchBegin

/-!
# The common class from the hit on

`Struck`: he is hurt and lies where he was hit, `$747` from `$FF` (just hit) to `$F1`. `Struck.tick`: a tick ends in `Struck`, in `Ached` (`$747` = `$F0`), or he is dying, as the time is up. He and the screen keep their
cells (`Idle.Stood`), so his heights come for free. `Struck.start`: from the tick that hurts him.
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Level.Surface.Soon

variable {n q m B : Nat} {c c' : Plan.Core} {Hts : Nat → Ram → Prop} {Ok : Ram → Prop}

/-- **He lies where he was hit.** -/
structure Struck (Hts : Nat → Ram → Prop) (B n q : Nat) (c : Plan.Core) : Prop extends Sore Hts B n q c where
  count : Play.within 0xF1 0xFF (c.p.ram 0x747) = true

/-- **From the hit**: `$747` is `$FF`, `$79E` is 8, `$70B` and the stomps' count are 0 then, and all 39 frames in which he moves are ahead. -/
theorem Struck.start (h : Bare n q c) (eA : c.p.ram 0x0E = 0xA) (e7 : c.p.ram 0x747 = 0xFF) (z : c.p.ram 0x70B = 0) (hts : Hts n c.p.ram) (left : Stride.pace c.p.ram + 24960 ≤ B)
    (shoved : Steer.Shoved c.p.ram) (lock : c.p.ram 0x723 = 0) (blink : c.p.ram 0x79E = 8) (stomps : c.p.ram 0x791 = 0) : Struck Hts B n q c :=
  ⟨⟨h, eA, .inl z, hts, by rw [steps_all (by rw [e7]; decide)]; exact left, shoved, lock, blink, stomps⟩, by rw [e7]; decide⟩

/-- **How a tick from `Struck` ends.** -/
inductive StruckEnds (Hts : Nat → Ram → Prop) (B n q : Nat) (c c' : Plan.Core) : Prop
  | on (h : Struck Hts B (n + 1) (q + 1) c') (kept : Wake.Kept 3162 c.p.ram c'.p.ram) (stood : Idle.Stood c.p.ram c'.p.ram)
  | runs (h : Ached Hts B (n + 1) (q + 1) c') (count : c'.p.ram 0x747 = 0xF0) (kept : Wake.Kept 3162 c.p.ram c'.p.ram) (stood : Idle.Stood c.p.ram c'.p.ram)
  /-- The time is up. -/
  | dying (h : Dying c')

/-- **One tick while he lies**, wherever he is. -/
theorem Struck.tick (G : Heights Hts B Ok) (h : Struck Hts B n q c) (hq : q < 1910) : Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ StruckEnds Hts B n q c c' := by
  have lo : 241 ≤ (c.p.ram 0x747).toNat := (within_iff.1 h.count).1
  have hi := (c.p.ram 0x747).toNat_lt
  have z : c.p.ram 0x70B = 0 := h.size.resolve_right fun k => by have := k.2.1; omega
  have f : Idle.Frozen c.p.ram := .inr (.inr ⟨h.task, UInt8.le_iff_toNat_le.2 lo⟩)
  have x := h.laid.lies (lying_of (.inl f))
  refine ⟨x.1, fun m c' t => ?_⟩
  obtain ⟨rfl, _, _, k⟩ := x.2 m c' t
  refine ⟨rfl, ?_⟩
  obtain ⟨R, M, T, S⟩ := h.goes hq (by omega) t
  rcases k with ⟨e, _⟩ | ⟨L, D, _⟩
  · exact .dying ⟨e, M.entry, M.untouched⟩
  have st := Steer.late_frozen h.roamed.entry h.untouched.timer.toTimed h.untouched.task t R.entry.ram.mem.base.2.1 (h.hundred hq) f
  have e := st.task.trans h.task
  have K : Wake.Kept 3162 c.p.ram c'.p.ram := by
    refine Wake.kept_drift h.wide D (st.cells _ (by decide)) (st.cells _ (by decide)) ?_ (by decide)
    rcases ((Area.lies_seen last_fits h.entry h.untouched.timer.toTimed h.untouched.task (h.hundred hq) h.task z (UInt8.le_iff_toNat_le.2 lo)).2 1 c' t).2.ram.2 with p | ⟨_, s⟩
    · exact .inr ⟨p _ (by decide), .inr (p _ (by decide))⟩
    · exact s.imp id fun k => ⟨k.1, .inl k.2⟩
  have seven : (c'.p.ram 0x747).toNat = (c.p.ram 0x747).toNat ∨ (c'.p.ram 0x747).toNat + 1 = (c.p.ram 0x747).toNat := by
    refine st.count.imp (congrArg _) fun k => ?_
    rw [k, UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (show 1 ≤ _ by omega))]
    show _ - 1 + 1 = _; omega
  have lie : Resting c.p.ram c'.p.ram := ⟨st, .inr ⟨UInt8.le_iff_toNat_le.2 lo, st.count,
    Area.lies_late last_fits h.entry h.untouched.timer.toTimed h.untouched.task (h.hundred hq) h.task z (UInt8.le_iff_toNat_le.2 lo) 1 c' t st.count⟩⟩
  have reach' : Stride.pace c'.p.ram + gain * steps c'.p.ram ≤ B := by
    rw [steps_all (show 240 ≤ _ by omega), D.pace, ← steps_all (r := c.p.ram) (show 240 ≤ _ by omega)]; exact h.reach
  have blink := (Area.aching_timers last_fits h.entry h.untouched.timer.toTimed h.untouched.task t (h.hundred hq) h.task (UInt8.le_iff_toNat_le.2 (show 202 ≤ _ by omega))).1
  have B' : Sore Hts B (n + 1) (q + 1) c' := ⟨⟨R, L, K.whole, M.untouched, T⟩, e, S e, G.same lie h.hts, reach', K.shoved h.shoved, (st.cells _ (by decide)).trans h.lock, blink.trans h.blink, (st.cells _ (by decide)).trans h.stomps⟩
  have hi' := (c'.p.ram 0x747).toNat_lt
  by_cases first : (c'.p.ram 0x747).toNat = 0xF0
  · exact .runs ⟨B', within_iff.2 ⟨by show 202 ≤ _; omega, by show _ ≤ 240; omega⟩⟩ (UInt8.toNat_inj.1 first) K st
  · exact .on ⟨B', within_iff.2 ⟨by show 241 ≤ _; omega, by show _ ≤ 255; omega⟩⟩ K st

#print axioms Struck.tick
end Smb.Level.Surface.Common
