import Smb.Level.Surface.PerchClass
import Smb.Level.Surface.CommonHurt
import Smb.Level.Surface.VoidMap

/-!
# A tick keeps a hurt Mario's heights: `Heights.next` for `Raised`
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Surface.Perched

variable {n q B : Nat} {c c' : Plan.Core}

open Smb.Level.Play.Ache in
/-- **`Heights.next`**: a tick with his routine that leaves him hurt. -/
theorem Raised.next (h : Ached Raised B n q c) (hq : q < 1416) (hn : n ≤ 401) (V : Void.Bare c.p.ram) (t : Tick oneOne c 1 c') (eA : c'.p.ram 0x0E = 0xA) (nine : c'.p.ram 9 = c.p.ram 9 + 1) :
    Raised (n + 1) c'.p.ram := by
  have P := h.hts.poise
  have lo : 0xCA ≤ c.p.ram 0x747 := by
    have := h.count; unfold Play.within at this; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
  have near := h.hts.near hn (UInt8.le_trans (by decide) lo)
  have x := (poise_map last_fits h.entry h.untouched.timer.toTimed h.untouched.task (h.hundred (by omega)) ⟨h.task, h.small, h.count, h.laid.hale.firm.falls⟩ (by decide) h.wide h.land P h.laid.map
    (Void.hills_of h.laid.opened V) (by omega) h.hts.edged fun _ => near).2 1 c' t
  obtain ⟨E, l, d, _, Q, u, k⟩ := x.2.2 eA
  obtain ⟨l, S⟩ := l h.hts.late
  obtain ⟨S, T⟩ := S h.hts.short
  -- a wall may have pushed him, but not far
  have Q : Poise 0 (n + 1) c'.p.ram := by
    rcases k with k | ⟨one, _⟩
    · rw [k] at Q; exact Q
    · refine Q.near ?_
      have few := h.roamed.clock
      have lo := UInt8.le_iff_toNat_le.1 lo
      rw [show (0xCA : UInt8).toNat = 202 from rfl] at lo
      have hi := (c.p.ram 0x747).toNat_lt
      have t := T one
      have := edge_place c'.p.ram
      have big := (within_iff.1 h.count).2
      rw [show (0xF0 : UInt8).toNat = 240 from rfl] at big
      omega
  have dr (f : Steer.Fresh c'.p.ram) : Arcs.Drifting (n + 1) c'.p.ram := by
    have R := rolls_map last_fits h.entry h.untouched.timer.toTimed h.untouched.task (h.hundred (by omega)) ⟨h.task, h.small, h.count, h.laid.hale.firm.falls⟩ (by decide) h.wide h.laid.map (by omega)
    have side := R.1
    have R := (R.2.2 1 c' t).2.ram.2
    have few := h.roamed.clock
    have lo := UInt8.le_iff_toNat_le.1 lo
    rw [show (0xCA : UInt8).toNat = 202 from rfl] at lo
    have big := (within_iff.1 h.count).2
    rw [show (0xF0 : UInt8).toNat = 240 from rfl] at big
    have lo' : 201 ≤ (c'.p.ram 0x747).toNat := by
      cases R with
      | paused same => rw [same 0x747 (by decide)]; omega
      | runs p d s f m sd map left reads => have := count_down f m sd left; omega
    have n1 : n + 1 ≤ 401 := by clear lo' lo big; omega
    have near' := S.wall n1 (UInt8.le_iff_toNat_le.2 (by rw [show (0xC9 : UInt8).toNat = 201 from rfl]; exact lo'))
    exact R.drifts eA h.task (by decide) h.wide P Q h.hts.edged (Void.hills_of h.laid.opened V) side near near' S T ⟨lo, big⟩ lo' h.hts.drift f
  refine ⟨Q, E, l, S, .inr (u.resolve_right fun k => ?_), dr⟩
  have := (k 9 (by decide)).symm.trans nine
  revert this; generalize c.p.ram 9 = v; intro k; bv_decide

#print axioms Raised.next
end Smb.Level.Surface.Common
